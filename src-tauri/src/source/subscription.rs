//! Subscription list parser (Base58 / Base64 / JSON) and generic MacCMS v10 QuickJS adapter.
//!
//! Pure-shell boundary: contains zero hardcoded site domains, API keys, or site-specific rules.
//! Every imported endpoint is validated through `network_policy::parse_target`, restricted to
//! HTTPS origins, and runs inside the standard QuickJS sandbox with origin-scoped `host.fetch`.

use super::manifest::{
    is_safe_id, validate_package, CatalogCapabilities, CatalogChannel, DetailCapabilities,
    PlaybackCapabilities, SourceCapabilities, SourceCatalogConfig, SourceManifest, SourceNetwork,
    SourcePackage, SourceRuntime, CURRENT_SCHEMA_VERSION, MAX_IMPORT_PAYLOAD_BYTES, MAX_ORIGINS,
    SUPPORTED_API_VERSION,
};
use super::runtime::host_http_request;
use base64::engine::general_purpose::{STANDARD as B64_STD, URL_SAFE_NO_PAD as B64_URL};
use base64::Engine;
use flate2::write::GzEncoder;
use flate2::Compression;
use serde::{Deserialize, Serialize};
use std::io::Write as _;
use serde_json::Value;
use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::time::Instant;
use url::Url;

pub const MAX_SUBSCRIPTION_ITEMS: usize = 200;
const MAX_PROBED_CHANNELS: usize = 24;
const MAX_PROBE_BYTES: usize = 256 * 1024;
const MAX_BASE58_DECODED_BYTES: usize = 512 * 1024;
const MAX_BASE58_INPUT_BYTES: usize = 768 * 1024;
const MAX_BASE64_INPUT_BYTES: usize = MAX_IMPORT_PAYLOAD_BYTES.div_ceil(3) * 4;
const BASE58_ALPHABET: &[u8; 58] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const BASE58_DECODE_TABLE: [u8; 128] = {
    let mut table = [255u8; 128];
    let mut i = 0;
    while i < BASE58_ALPHABET.len() {
        table[BASE58_ALPHABET[i] as usize] = i as u8;
        i += 1;
    }
    table
};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct SubscriptionSitePreview {
    pub id: String,
    pub key: String,
    pub name: String,
    pub api: String,
    pub origin: String,
    #[serde(default)]
    pub kind: String,
    pub installed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct SubscriptionPreview {
    pub format: String,
    pub total_count: usize,
    pub skipped_http_count: usize,
    pub skipped_unsupported_count: usize,
    pub items: Vec<SubscriptionSitePreview>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct SubscriptionSiteInput {
    pub id: Option<String>,
    pub name: String,
    pub api: String,
    #[serde(default)]
    pub kind: Option<String>,
    /// Live playlists only: probe every channel URL before import and keep
    /// only reachable lines (channels with no reachable line are dropped).
    #[serde(default)]
    pub probe_live: bool,
    /// Live playlists only: merge all flagged live items into one aggregated
    /// source (groups prefixed by source name) instead of one source each.
    #[serde(default)]
    pub aggregate_live: bool,
}

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct SubscriptionProbeResult {
    pub id: String,
    pub ok: bool,
    pub ms: u64,
    pub playable: bool,
    pub reason: Option<String>,
}

fn sha256_short_hex(text: &str) -> String {
    let digest = ring::digest::digest(&ring::digest::SHA256, text.as_bytes());
    let mut out = String::with_capacity(8);
    for b in &digest.as_ref()[..4] {
        use std::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

static EMBEDDED_PLAYLISTS: std::sync::OnceLock<std::sync::Mutex<HashMap<String,String>>> = std::sync::OnceLock::new();
fn embedded_playlists() -> &'static std::sync::Mutex<HashMap<String,String>> { EMBEDDED_PLAYLISTS.get_or_init(|| std::sync::Mutex::new(HashMap::new())) }
pub(crate) fn is_live_playlist_text(raw:&str)->bool{
 let t=raw.trim_start_matches('\u{feff}').trim_start();
 if t.starts_with("#EXTM3U") && (t.contains("#EXTINF") || t.contains("#EXTGRP")) { return true; }
 if t.contains("#genre#") { return true; }
 let mut hits=0;
 for line in t.lines().take(80) {
   let l=line.trim();
   if let Some((_,rest))=l.split_once(',') { if rest.trim_start().starts_with("http://")||rest.trim_start().starts_with("https://") { hits+=1; } }
 }
 hits>=3
}
fn trim_limbs(limbs: &[u64]) -> &[u64] {
    let mut len = limbs.len();
    while len > 0 && limbs[len - 1] == 0 {
        len -= 1;
    }
    &limbs[..len]
}

fn trim_limbs_vec(limbs: &mut Vec<u64>) {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
}

fn limbs_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let len = a.len().max(b.len());
    let mut out = Vec::with_capacity(len + 1);
    let mut carry = 0u128;
    for i in 0..len {
        let sum = (*a.get(i).unwrap_or(&0) as u128) + (*b.get(i).unwrap_or(&0) as u128) + carry;
        out.push(sum as u64);
        carry = sum >> 64;
    }
    if carry > 0 {
        out.push(carry as u64);
    }
    out
}

fn limbs_add_at(dst: &mut Vec<u64>, src: &[u64], offset: usize) {
    if src.is_empty() {
        return;
    }
    if dst.len() < offset + src.len() {
        dst.resize(offset + src.len(), 0);
    }
    let mut carry = 0u128;
    for (i, &val) in src.iter().enumerate() {
        let sum = (dst[offset + i] as u128) + (val as u128) + carry;
        dst[offset + i] = sum as u64;
        carry = sum >> 64;
    }
    let mut idx = offset + src.len();
    while carry > 0 {
        if idx == dst.len() {
            dst.push(carry as u64);
            break;
        }
        let sum = (dst[idx] as u128) + carry;
        dst[idx] = sum as u64;
        carry = sum >> 64;
        idx += 1;
    }
}

fn limbs_sub_assign(dst: &mut Vec<u64>, src: &[u64]) {
    let mut borrow = 0u128;
    for (i, &val) in src.iter().enumerate() {
        let cur = dst[i] as u128;
        let sub = (val as u128) + borrow;
        if cur >= sub {
            dst[i] = (cur - sub) as u64;
            borrow = 0;
        } else {
            dst[i] = ((1u128 << 64) + cur - sub) as u64;
            borrow = 1;
        }
    }
    let mut idx = src.len();
    while borrow > 0 && idx < dst.len() {
        if dst[idx] > 0 {
            dst[idx] -= 1;
            borrow = 0;
        } else {
            dst[idx] = u64::MAX;
            idx += 1;
        }
    }
    trim_limbs_vec(dst);
}

fn limbs_mul_schoolbook(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &av) in a.iter().enumerate() {
        if av == 0 {
            continue;
        }
        let mut carry = 0u128;
        for (j, &bv) in b.iter().enumerate() {
            let acc = (out[i + j] as u128) + (av as u128) * (bv as u128) + carry;
            out[i + j] = acc as u64;
            carry = acc >> 64;
        }
        out[i + b.len()] = carry as u64;
    }
    trim_limbs_vec(&mut out);
    out
}

fn limbs_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let a = trim_limbs(a);
    let b = trim_limbs(b);
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    if a.len().min(b.len()) <= 32 {
        return limbs_mul_schoolbook(a, b);
    }
    let m = a.len().max(b.len()) / 2;
    let (a_lo, a_hi) = if a.len() > m {
        (trim_limbs(&a[..m]), trim_limbs(&a[m..]))
    } else {
        (a, &[][..])
    };
    let (b_lo, b_hi) = if b.len() > m {
        (trim_limbs(&b[..m]), trim_limbs(&b[m..]))
    } else {
        (b, &[][..])
    };
    let mut out = vec![0u64; a.len() + b.len()];
    if a_hi.is_empty() {
        let lo = limbs_mul(a_lo, b_lo);
        let hi = limbs_mul(a_lo, b_hi);
        limbs_add_at(&mut out, &lo, 0);
        limbs_add_at(&mut out, &hi, m);
    } else if b_hi.is_empty() {
        let lo = limbs_mul(a_lo, b_lo);
        let hi = limbs_mul(a_hi, b_lo);
        limbs_add_at(&mut out, &lo, 0);
        limbs_add_at(&mut out, &hi, m);
    } else {
        let z0 = limbs_mul(a_lo, b_lo);
        let z2 = limbs_mul(a_hi, b_hi);
        let a_sum = limbs_add(a_lo, a_hi);
        let b_sum = limbs_add(b_lo, b_hi);
        let mut z1 = limbs_mul(&a_sum, &b_sum);
        limbs_sub_assign(&mut z1, &z0);
        limbs_sub_assign(&mut z1, &z2);
        limbs_add_at(&mut out, &z0, 0);
        limbs_add_at(&mut out, &z1, m);
        limbs_add_at(&mut out, &z2, m * 2);
    }
    trim_limbs_vec(&mut out);
    out
}

fn base58_horner_limbs(digits: &[u8]) -> Vec<u64> {
    const CHUNK_DIGITS: usize = 10;
    let mut limbs: Vec<u64> = Vec::with_capacity(digits.len() / 10 + 1);
    for chunk in digits.chunks(CHUNK_DIGITS) {
        let mut val = 0u128;
        let mut mult = 1u128;
        for &d in chunk {
            val = val * 58 + d as u128;
            mult *= 58;
        }
        let mut carry = val;
        for limb in limbs.iter_mut() {
            let acc = (*limb as u128) * mult + carry;
            *limb = acc as u64;
            carry = acc >> 64;
        }
        if carry > 0 {
            limbs.push(carry as u64);
        }
    }
    trim_limbs_vec(&mut limbs);
    limbs
}

fn base58_pow_limbs(mut exp: usize) -> Vec<u64> {
    let mut base = vec![58u64];
    let mut res = vec![1u64];
    while exp > 0 {
        if exp & 1 == 1 {
            res = limbs_mul(&res, &base);
        }
        exp >>= 1;
        if exp > 0 {
            base = limbs_mul(&base, &base);
        }
    }
    res
}

pub(crate) fn decode_base58(input: &str) -> Result<Vec<u8>, String> {
    const LEAF_DIGITS: usize = 256;
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return Err(crate::i18n_err::key("error.subscriptionBase58Empty"));
    }
    // Single-pass O(N) validation & whitespace stripping rejects invalid/oversized payloads upfront.
    let mut leading_zeros = 0usize;
    let mut saw_nonzero = false;
    let mut digits = Vec::with_capacity(trimmed.len().min(MAX_BASE58_INPUT_BYTES));
    for b in trimmed.bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if b >= 128 {
            return Err(crate::i18n_err::key("error.subscriptionBase58InvalidChar"));
        }
        let digit = BASE58_DECODE_TABLE[b as usize];
        if digit == 255 {
            return Err(crate::i18n_err::key("error.subscriptionBase58InvalidChar"));
        }
        if !saw_nonzero {
            if digit == 0 {
                leading_zeros += 1;
                if leading_zeros > MAX_BASE58_DECODED_BYTES {
                    return Err(crate::i18n_err::key("error.subscriptionSizeExceeded"));
                }
                continue;
            }
            saw_nonzero = true;
        }
        if digits.len() >= MAX_BASE58_INPUT_BYTES {
            return Err(crate::i18n_err::key("error.subscriptionSizeExceeded"));
        }
        digits.push(digit);
    }
    if digits.is_empty() {
        return Ok(vec![0u8; leading_zeros]);
    }
    let min_decoded = leading_zeros + (digits.len().saturating_sub(1) * 732) / 1000;
    if min_decoded >= MAX_BASE58_DECODED_BYTES {
        return Err(crate::i18n_err::key("error.subscriptionSizeExceeded"));
    }

    // Divide-and-conquer binary-tree radix conversion with Karatsuba multiplication avoids O(N²) stalls.
    let limbs = if digits.len() <= LEAF_DIGITS {
        base58_horner_limbs(&digits)
    } else {
        let mut chunks: Vec<Vec<u64>> = digits
            .rchunks(LEAF_DIGITS)
            .map(base58_horner_limbs)
            .collect();
        let mut pow = base58_pow_limbs(LEAF_DIGITS);
        while chunks.len() > 1 {
            let mut next = Vec::with_capacity(chunks.len().div_ceil(2));
            let mut iter = chunks.into_iter();
            while let Some(lo) = iter.next() {
                if let Some(hi) = iter.next() {
                    let mut combined = limbs_mul(&hi, &pow);
                    limbs_add_at(&mut combined, &lo, 0);
                    trim_limbs_vec(&mut combined);
                    next.push(combined);
                } else {
                    next.push(lo);
                }
            }
            chunks = next;
            if chunks.len() > 1 {
                pow = limbs_mul(&pow, &pow);
            }
        }
        chunks.pop().unwrap_or_default()
    };
    drop(digits);

    let payload_bytes = limbs
        .last()
        .map_or(0, |&top| (limbs.len() - 1) * 8 + (8 - (top.leading_zeros() as usize / 8)));
    if leading_zeros + payload_bytes > MAX_BASE58_DECODED_BYTES {
        return Err(crate::i18n_err::key("error.subscriptionSizeExceeded"));
    }
    let mut out = Vec::with_capacity(leading_zeros + payload_bytes);
    out.resize(leading_zeros, 0);
    if let Some((&top, rest)) = limbs.split_last() {
        let skip = top.leading_zeros() as usize / 8;
        out.extend_from_slice(&top.to_be_bytes()[skip..]);
        for &limb in rest.iter().rev() {
            out.extend_from_slice(&limb.to_be_bytes());
        }
    }
    Ok(out)
}

fn is_subscription_json(val: &Value) -> bool {
    let Some(obj) = val.as_object() else {
        return false;
    };
    if obj.contains_key("manifest") && obj.contains_key("code") {
        return false;
    }
    obj.get("api_site").and_then(Value::as_object).is_some()
        || obj.get("sites").and_then(Value::as_array).is_some()
        || obj.get("plugins").and_then(Value::as_array).is_some()
}

/// TVBox configs in the wild are often JSON-with-comments: a leading `// ...` banner line,
/// `/* ... */` blocks, and trailing commas. Strip those (outside string literals, so URLs
/// like `https://...` survive) so strict `serde_json` can parse them.
fn normalize_lenient_json(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    let mut in_string = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_string {
            // Copy the whole UTF-8 char; handle escapes so `\"` does not end the string.
            let ch_len = utf8_len(b);
            out.push_str(&text[i..(i + ch_len).min(text.len())]);
            i += ch_len;
            if b == b'\\' && i < bytes.len() {
                let esc_len = utf8_len(bytes[i]);
                out.push_str(&text[i..(i + esc_len).min(text.len())]);
                i += esc_len;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => {
                in_string = true;
                out.push('"');
                i += 1;
            }
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(bytes.len());
                out.push(' ');
            }
            b',' => {
                // Drop trailing commas: `,]` / `,}` (allowing whitespace/comments between).
                let mut j = i + 1;
                loop {
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if bytes.get(j) == Some(&b'/') && bytes.get(j + 1) == Some(&b'/') {
                        while j < bytes.len() && bytes[j] != b'\n' {
                            j += 1;
                        }
                    } else if bytes.get(j) == Some(&b'/') && bytes.get(j + 1) == Some(&b'*') {
                        j += 2;
                        while j + 1 < bytes.len() && !(bytes[j] == b'*' && bytes[j + 1] == b'/') {
                            j += 1;
                        }
                        j = (j + 2).min(bytes.len());
                    } else {
                        break;
                    }
                }
                if matches!(bytes.get(j), Some(b']') | Some(b'}')) {
                    i += 1;
                } else {
                    out.push(',');
                    i += 1;
                }
            }
            _ => {
                let ch_len = utf8_len(b);
                out.push_str(&text[i..(i + ch_len).min(text.len())]);
                i += ch_len;
            }
        }
    }
    out
}

fn utf8_len(first: u8) -> usize {
    if first < 0x80 {
        1
    } else if first >= 0xF0 {
        4
    } else if first >= 0xE0 {
        3
    } else if first >= 0xC0 {
        2
    } else {
        1
    }
}

fn try_parse_json_bytes(bytes: &[u8]) -> Option<Value> {
    if bytes.len() > MAX_IMPORT_PAYLOAD_BYTES {
        return None;
    }
    let text = std::str::from_utf8(bytes).ok()?;
    let clean = text.trim_start_matches('\u{feff}').trim();
    // Fast-path skip non-subscription JSON objects (e.g. multi-megabyte source bundles) before
    // building a full `serde_json::Value` AST.
    if !clean.contains("\"api_site\"") && !clean.contains("\"sites\"") && !clean.contains("\"plugins\"") {
        return None;
    }
    if clean.starts_with('{') {
        if let Ok(val) = serde_json::from_str::<Value>(clean) {
            return is_subscription_json(&val).then_some(val);
        }
    }
    // Lenient retry for TVBox configs with comments / trailing commas.
    let normalized = normalize_lenient_json(clean);
    let normalized = normalized.trim();
    if !normalized.starts_with('{') {
        return None;
    }
    let val: Value = serde_json::from_str(normalized).ok()?;
    is_subscription_json(&val).then_some(val)
}

fn decode_subscription_json(raw: &str) -> Option<Value> {
    let trimmed = raw.trim_start_matches('\u{feff}').trim();
    if trimmed.is_empty()
        || trimmed.starts_with(super::manifest::SHARE_CODE_PREFIX)
        || trimmed.starts_with(super::manifest::SHARE_BUNDLE_PREFIX)
    {
        return None;
    }
    // 1. Plain JSON
    if let Some(val) = try_parse_json_bytes(trimmed.as_bytes()) {
        return Some(val);
    }
    if trimmed.starts_with('{') {
        return None;
    }
    // 2. Base64 / Base64URL (short-circuit: only try URL-safe when standard decode fails;
    // avoid allocating `compact` when the input already contains no whitespace).
    let compact: Cow<'_, str> = if !trimmed.chars().any(char::is_whitespace) {
        if trimmed.len() < 16 || trimmed.len() > MAX_BASE64_INPUT_BYTES {
            return None;
        }
        Cow::Borrowed(trimmed)
    } else {
        let mut buf = String::with_capacity(trimmed.len().min(MAX_BASE64_INPUT_BYTES + 1));
        for ch in trimmed.chars() {
            if !ch.is_whitespace() {
                if buf.len() + ch.len_utf8() > MAX_BASE64_INPUT_BYTES {
                    return None;
                }
                buf.push(ch);
            }
        }
        if buf.len() < 16 {
            return None;
        }
        Cow::Owned(buf)
    };
    let b64_decoded = B64_STD
        .decode(compact.as_bytes())
        .or_else(|_| B64_URL.decode(compact.trim_end_matches('=').as_bytes()));
    if let Ok(decoded) = b64_decoded {
        let parsed = try_parse_json_bytes(&decoded);
        drop(decoded);
        if parsed.is_some() {
            return parsed;
        }
    }
    // 3. Base58 (e.g. MoonTV / LunaTV `format=2`; capped at MAX_BASE58_DECODED_BYTES).
    if compact.len() <= MAX_BASE58_INPUT_BYTES {
        let decoded = decode_base58(&compact);
        drop(compact);
        if let Ok(decoded) = decoded {
            return try_parse_json_bytes(&decoded);
        }
    }
    None
}

fn sanitize_label(raw: &str, fallback: &str, max_chars: usize) -> String {
    let cleaned: String = raw
        .chars()
        .filter(|&c| !matches!(c, '<' | '>' | '\r' | '\n' | '\t'))
        .collect();
    let trimmed = cleaned.trim();
    let chosen = if trimmed.is_empty() { fallback } else { trimmed };
    chosen.chars().take(max_chars).collect()
}

fn make_source_id(host: &str, api: &str, used: &mut HashSet<String>) -> String {
    let mut slug = String::from("maccms.");
    for ch in host.to_ascii_lowercase().chars() {
        if ch.is_ascii_lowercase() || ch.is_ascii_digit() || matches!(ch, '.' | '-' | '_') {
            slug.push(ch);
        } else {
            slug.push('-');
        }
    }
    while slug.ends_with('.') || slug.ends_with('-') || slug.ends_with('_') {
        slug.pop();
    }
    if slug.len() > 80 {
        slug.truncate(80);
        while slug.ends_with('.') || slug.ends_with('-') || slug.ends_with('_') {
            slug.pop();
        }
    }
    if slug.len() < 3 || !is_safe_id(&slug) {
        slug = format!("maccms.{}", sha256_short_hex(api));
    }
    if used.contains(&slug) {
        let suffix = sha256_short_hex(api);
        let base = if slug.len() > 86 { &slug[..86] } else { &slug };
        slug = format!("{base}.{suffix}");
    }
    used.insert(slug.clone());
    slug
}

fn canonical_api_url(parsed: &Url) -> String {
    let mut normalized = parsed.clone();
    normalized.set_fragment(None);
    let trimmed_path = normalized.path().trim_end_matches('/').to_string();
    if !trimmed_path.is_empty() {
        normalized.set_path(&trimmed_path);
    }
    normalized.to_string()
}

/// Detect and parse a MacCMS subscription payload (`api_site` or TVBox `sites` with `type: 1`).
/// Returns `Ok(None)` when the input is not a subscription list (e.g. a standard single source).
pub(crate) fn parse_subscription(
    raw: &str,
    installed_ids: &HashSet<String>,
) -> Result<Option<SubscriptionPreview>, String> {
    parse_subscription_with_base(raw, installed_ids, None)
}

/// Like `parse_subscription`, but `base_url` is the final URL the payload was
/// fetched from, used to resolve relative entries (HPP plugin lists declare
/// `plugins/<id>.js` relative to the manifest URL).
pub(crate) fn parse_subscription_with_base(
    raw: &str,
    installed_ids: &HashSet<String>,
    base_url: Option<&str>,
) -> Result<Option<SubscriptionPreview>, String> {
    // Direct live playlist URL (.txt/.m3u/.m3u8) or playlist file content.
    {
        let t = raw.trim();
        let lower = t.to_ascii_lowercase();
        let path_part = lower.split(['?','#']).next().unwrap_or("");
        if (t.starts_with("https://") || t.starts_with("http://")) && !t.contains(char::is_whitespace)
            && (path_part.ends_with(".txt") || path_part.ends_with(".m3u") || path_part.ends_with(".m3u8")) {
            if let Ok(parsed) = crate::network_policy::parse_target(t) {
                let host = parsed.host_str().unwrap_or("live").to_string();
                let mut used = HashSet::new();
                let id = make_source_id(&host, t, &mut used).replace("maccms.", "live.");
                let name = parsed.path_segments().and_then(|mut x| x.next_back()).unwrap_or("live").to_string();
                return Ok(Some(SubscriptionPreview{ format:"live_url".into(), total_count:1, skipped_http_count:0, skipped_unsupported_count:0,
                  items: vec![SubscriptionSitePreview{ installed: installed_ids.contains(&id), id, key: host.clone(), name: sanitize_label(&name,&host,80), api:t.to_string(), origin: parsed.origin().ascii_serialization(), kind:"live-url".into() }] }));
            }
        }
        if is_live_playlist_text(raw) {
            let id = format!("live.embedded.{}", sha256_short_hex(raw));
            if let Ok(mut g)=embedded_playlists().lock() { g.clear(); g.insert(id.clone(), raw.to_string()); }
            let channels = raw.lines().filter(|l| l.contains(",http")).count();
            return Ok(Some(SubscriptionPreview{ format:"live_playlist".into(), total_count:1, skipped_http_count:0, skipped_unsupported_count:0,
              items: vec![SubscriptionSitePreview{ installed: installed_ids.contains(&id), id, key:"local".into(), name: format!("本地直播列表 ({channels} 频道)"), api:"local://live-playlist.txt".into(), origin:"https://local.invalid".into(), kind:"live-embedded".into() }] }));
        }
    }
    // Single HPP plugin file pasted by URL: preview it as a one-item list.
    if is_hpp_plugin_code(raw) {
        if let Some(base) = base_url.filter(|u| u.starts_with("https://")) {
            if let Ok(parsed) = crate::network_policy::parse_target(base) {
                let meta = parse_hpp_meta(raw);
                let key = meta.id.clone().unwrap_or_else(|| "plugin".into());
                let id = hpp_source_id(&key);
                let name = meta.name.clone().unwrap_or_else(|| key.clone());
                return Ok(Some(SubscriptionPreview {
                    format: "hpp_plugins".into(),
                    total_count: 1,
                    skipped_http_count: 0,
                    skipped_unsupported_count: 0,
                    items: vec![SubscriptionSitePreview {
                        installed: installed_ids.contains(&id),
                        id,
                        key: sanitize_label(&key, "plugin", 64),
                        name: sanitize_label(&name, "plugin", 80),
                        api: base.to_string(),
                        origin: parsed.origin().ascii_serialization(),
                        kind: "hpp-plugin".into(),
                    }],
                }));
            }
        }
        return Ok(None);
    }
    let Some(val) = decode_subscription_json(raw) else {
        return Ok(None);
    };
    let Some(obj) = val.as_object() else {
        return Ok(None);
    };

    let mut raw_entries: Vec<(String, String, String, String)> = Vec::new();
    let mut skipped_unsupported = 0usize;
    let format: String;

    if let Some(api_site) = obj.get("api_site").and_then(Value::as_object) {
        format = "api_site".into();
        for (key, entry) in api_site {
            let Some(item) = entry.as_object() else {
                skipped_unsupported += 1;
                continue;
            };
            let api = item
                .get("api")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .to_string();
            let name = item
                .get("name")
                .and_then(Value::as_str)
                .unwrap_or(key)
                .trim()
                .to_string();
            if api.is_empty() {
                skipped_unsupported += 1;
                continue;
            }
            let kind = if api.to_ascii_lowercase().contains("xml") { "maccms-xml".to_string() } else { "maccms-json".to_string() }; raw_entries.push((key.clone(), name, api, kind));
        }
    } else if let Some(sites) = obj.get("sites").and_then(Value::as_array) {
        format = "tvbox_maccms".into();
        for entry in sites {
            let Some(item) = entry.as_object() else {
                skipped_unsupported += 1;
                continue;
            };
            let site_type = item.get("type").and_then(Value::as_i64).unwrap_or(-1);
            let api = item
                .get("api")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .to_string();
            let key = item
                .get("key")
                .and_then(Value::as_str)
                .unwrap_or("")
                .trim()
                .to_string();
            let name = item
                .get("name")
                .and_then(Value::as_str)
                .unwrap_or(&key)
                .trim()
                .to_string();
            let is_http = api.starts_with("https://") || api.starts_with("http://");
            // type 0 = MacCMS XML, type 1 = MacCMS JSON. Spider/JAR (type 3) skipped.
            let kind = if site_type == 0 && is_http { Some("maccms-xml") }
                else if is_http && (site_type == 1 || api.contains("/provide/vod")) { Some("maccms-json") }
                else { None };
            let Some(kind) = kind else { skipped_unsupported += 1; continue; };
            raw_entries.push((if key.is_empty() { name.clone() } else { key }, name, api, kind.to_string()));
        }
        if let Some(lives) = obj.get("lives").and_then(Value::as_array) {
            for entry in lives {
                let Some(item) = entry.as_object() else { continue; };
                let url = item.get("url").and_then(Value::as_str).unwrap_or("").trim().to_string();
                if !(url.starts_with("https://") || url.starts_with("http://")) { continue; }
                let name = item.get("name").and_then(Value::as_str).unwrap_or("直播").trim().to_string();
                raw_entries.push((name.clone(), name, url, "live-url".to_string()));
            }
        }
    } else if let Some(plugins) = obj.get("plugins").and_then(Value::as_array) {
        // HPP 1.0 plugin list (HGhub manifest): { name, description, plugins:
        // [{ id, name, version, url, description }] } with urls relative to
        // the manifest URL. Each entry is a single-file JS source.
        format = "hpp_plugins".into();
        let base = base_url.and_then(|u| Url::parse(u).ok());
        for entry in plugins {
            let Some(item) = entry.as_object() else {
                skipped_unsupported += 1;
                continue;
            };
            let key = item.get("id").and_then(Value::as_str).unwrap_or("").trim().to_string();
            let name = item.get("name").and_then(Value::as_str).unwrap_or(&key).trim().to_string();
            let rel = item.get("url").and_then(Value::as_str).unwrap_or("").trim().to_string();
            if key.is_empty() || rel.is_empty() {
                skipped_unsupported += 1;
                continue;
            }
            let resolved = if rel.starts_with("https://") {
                Some(rel.clone())
            } else if let Some(base) = &base {
                base.join(&rel).ok().map(|u| u.to_string()).filter(|u| u.starts_with("https://"))
            } else {
                None
            };
            let Some(api) = resolved else {
                skipped_unsupported += 1;
                continue;
            };
            raw_entries.push((key, name, api, "hpp-plugin".to_string()));
        }
    } else {
        return Ok(None);
    }

    let total_count = raw_entries.len() + skipped_unsupported;
    let mut skipped_http = 0usize;
    let mut seen_apis = HashSet::new();
    let mut used_ids = HashSet::new();
    let mut items = Vec::new();

    for (key, name, api, kind) in raw_entries {
        if items.len() >= MAX_SUBSCRIPTION_ITEMS {
            break;
        }
        let parsed = match crate::network_policy::parse_target(&api) {
            Ok(u) => u,
            Err(_) => {
                skipped_unsupported += 1;
                continue;
            }
        };
        if parsed.scheme() != "https" && parsed.scheme() != "http" {
            skipped_http += 1;
            continue;
        }
        let canonical = canonical_api_url(&parsed);
        if !seen_apis.insert(format!("{kind}:{canonical}")) {
            continue;
        }
        let host = parsed.host_str().unwrap_or("source");
        let origin = parsed.origin().ascii_serialization();
        let mut id = if kind == "hpp-plugin" {
            let candidate = hpp_source_id(&key);
            if used_ids.insert(candidate.clone()) { candidate } else { make_source_id(host, &canonical, &mut used_ids) }
        } else {
            make_source_id(host, &canonical, &mut used_ids)
        };
        if kind.starts_with("live") { id = id.replace("maccms.", "live."); }
        let safe_name = sanitize_label(&name, host, 80);
        items.push(SubscriptionSitePreview {
            installed: installed_ids.contains(&id),
            id,
            key: sanitize_label(&key, host, 64),
            name: safe_name,
            api: canonical,
            origin,
            kind,
        });
    }

    if items.is_empty() {
        if format == "tvbox_maccms" && skipped_unsupported > 0 && skipped_http == 0 {
            return Err(crate::i18n_err::key("error.subscriptionTvboxJarOnly"));
        }
        if skipped_http > 0 {
            return Err(crate::i18n_err::fmt1(
                "error.subscriptionNoHttpsSites",
                skipped_http,
            ));
        }
        return Err(crate::i18n_err::key("error.subscriptionNoMaccmsSites"));
    }

    Ok(Some(SubscriptionPreview {
        format,
        total_count,
        skipped_http_count: skipped_http,
        skipped_unsupported_count: skipped_unsupported,
        items,
    }))
}

fn append_query(base: &str, suffix: &str) -> String {
    if let Ok(mut outer) = Url::parse(base) {
        let pairs: Vec<(String, String)> = outer
            .query_pairs()
            .map(|(k, v)| (k.into_owned(), v.into_owned()))
            .collect();
        if pairs.len() == 1
            && pairs[0].0 == "url"
            && (pairs[0].1.starts_with("https://") || pairs[0].1.starts_with("http://"))
        {
            let inner = &pairs[0].1;
            let merged = if inner.contains('?') {
                format!("{inner}&{suffix}")
            } else {
                format!("{inner}?{suffix}")
            };
            outer.query_pairs_mut().clear().append_pair("url", &merged);
            return outer.to_string();
        }
    }
    if base.contains('?') {
        format!("{base}&{suffix}")
    } else {
        format!("{base}?{suffix}")
    }
}

/// Extracts MacCMS `ac=list` categories into `catalog.channels`.
///
/// Multi-level MacCMS sites usually attach videos only to leaf categories (`type_pid != 0`),
/// leaving parent nodes (`type_pid == 0`) with 0 items when queried directly. Prefer leaf
/// categories (any `type_id` that is not another entry's `type_pid`), while keeping all valid
/// categories on flat single-level sites.
fn extract_maccms_channels(classes: &[Value]) -> Option<SourceCatalogConfig> {
    let mut entries: Vec<(CatalogChannel, String)> = Vec::new();
    let mut parent_ids: HashSet<String> = HashSet::new();
    let mut seen: HashSet<String> = HashSet::new();

    for entry in classes {
        let Some(obj) = entry.as_object() else {
            continue;
        };
        let id = match obj.get("type_id") {
            Some(Value::Number(n)) => n.to_string(),
            Some(Value::String(s)) => s.trim().to_string(),
            _ => continue,
        };
        let raw_name = obj.get("type_name").and_then(Value::as_str).unwrap_or("");
        let label = sanitize_label(raw_name, "", 64);
        if id.is_empty() || id.len() > 64 || label.is_empty() || !seen.insert(id.clone()) {
            continue;
        }
        let pid = match obj.get("type_pid") {
            Some(Value::Number(n)) => n.to_string(),
            Some(Value::String(s)) => s.trim().to_string(),
            _ => String::new(),
        };
        if !pid.is_empty() && pid != "0" {
            parent_ids.insert(pid.clone());
        }
        entries.push((
            CatalogChannel {
                id,
                label,
                kind: Some("video".into()),
                icon: None,
                sorts: vec![],
                preview: None,
            },
            pid,
        ));
    }

    let leaves: Vec<CatalogChannel> = entries
        .iter()
        .filter(|(ch, _)| !parent_ids.contains(&ch.id))
        .map(|(ch, _)| ch.clone())
        .collect();
    let chosen = if !leaves.is_empty() {
        leaves
    } else {
        entries.into_iter().map(|(ch, _)| ch).collect()
    };
    let channels: Vec<CatalogChannel> = chosen.into_iter().take(MAX_PROBED_CHANNELS).collect();
    if channels.is_empty() {
        None
    } else {
        Some(SourceCatalogConfig {
            channels,
            ..Default::default()
        })
    }
}

/// Best-effort probe of a MacCMS endpoint's `ac=list` categories to populate `manifest.catalog.channels`.
/// Never fails import if the remote endpoint is slow or omits `class`.
pub(crate) async fn probe_maccms_channels(api: &str, origin: &str) -> Option<SourceCatalogConfig> {
    let url = append_query(api, "ac=list");
    let mut headers = HashMap::new();
    headers.insert("Accept".into(), "application/json".into());
    let origins = [origin.to_string()];
    let resp = host_http_request("GET", &url, &headers, None, Some(&origins), MAX_PROBE_BYTES, 6)
        .await
        .ok()?;
    if !resp.get("ok").and_then(Value::as_bool).unwrap_or(false) {
        return None;
    }
    let text = resp.get("text").and_then(Value::as_str)?;
    let parsed: Value = serde_json::from_str(text.trim_start_matches('\u{feff}').trim()).ok()?;
    let classes = parsed.get("class").and_then(Value::as_array)?;
    extract_maccms_channels(classes)
}

enum ProbeStreamCandidate {
    HttpsHls(String),
    HttpsMp4(String),
    InsecureOnly,
    None,
}

fn classify_probe_stream(list: &[Value]) -> ProbeStreamCandidate {
    let mut mp4: Option<String> = None;
    let mut saw_http_only = false;
    for item in list.iter().take(5) {
        let Some(play_url) = item.get("vod_play_url").and_then(Value::as_str) else {
            continue;
        };
        for group in play_url.split("$$$") {
            for part in group.split('#') {
                let raw = part.rsplit_once('$').map_or(part, |(_, u)| u).trim();
                if raw.is_empty() {
                    continue;
                }
                let normalized = if raw.starts_with("//") {
                    format!("https:{raw}")
                } else {
                    raw.to_string()
                };
                let lower = normalized.to_ascii_lowercase();
                let path = lower.split(['?', '#']).next().unwrap_or(&lower);
                let is_hls = path.contains(".m3u8") || lower.contains(".m3u8");
                let is_mp4 = path.ends_with(".mp4");
                if !is_hls && !is_mp4 {
                    continue;
                }
                if lower.starts_with("http://") {
                    saw_http_only = true;
                    continue;
                }
                if !lower.starts_with("https://") {
                    continue;
                }
                if is_hls {
                    return ProbeStreamCandidate::HttpsHls(normalized);
                }
                if mp4.is_none() {
                    mp4 = Some(normalized);
                }
            }
        }
    }
    if let Some(url) = mp4 {
        ProbeStreamCandidate::HttpsMp4(url)
    } else if saw_http_only {
        ProbeStreamCandidate::InsecureOnly
    } else {
        ProbeStreamCandidate::None
    }
}

// Note: the semantic keys returned by `short_probe_error` and `probe_maccms_site`
// are decoded by `trDynamic` in `src/features/settings/SubscriptionPicker.tsx`.
fn short_probe_error(err: &str, stream: bool) -> String {
    let pick = |api_key: &str, stream_key: &str| {
        crate::i18n_err::key(if stream { stream_key } else { api_key })
    };
    if err.contains("NET_REDIRECT_CROSS_ORIGIN") || err.contains("重定向目标不在") {
        return pick("source.crossOriginRedirect", "source.probeStreamCrossOrigin");
    }
    if err.contains("NET_REDIRECT_LIMIT")
        || err.contains("NET_REDIRECT_MISSING_LOCATION")
        || err.contains("NET_REDIRECT_INVALID")
        || err.contains("NET_REDIRECT_ABORTED")
        || err.contains("NET_REDIRECT_DENIED")
        || err.contains("SEC_POLICY_HTTPS_DOWNGRADE")
        || err.contains("重定向次数超出上限")
        || err.contains("重定向缺少")
        || err.contains("重定向地址无效")
        || err.contains("禁止 HTTPS 降级重定向")
    {
        return pick("source.unreachable", "source.streamUnreachable");
    }
    let lower = err.to_ascii_lowercase();
    if err.contains("NET_TIMEOUT")
        || err.contains("超时")
        || lower.contains("timeout")
        || lower.contains("timed out")
    {
        pick("source.timeout", "source.streamTimeout")
    } else if err.contains("NET_DNS") || err.contains("DNS") || lower.contains("dns") {
        pick("source.dnsFailed", "source.streamDnsFailed")
    } else if err.contains("SRC_PARSE_BODY_LIMIT") || err.contains("响应体超出上限") {
        pick("source.responseTooLarge", "source.streamTooLarge")
    } else {
        pick("source.unreachable", "source.streamUnreachable")
    }
}

/// Probe a MacCMS subscription site end-to-end: API availability + direct playable stream reachability
/// (catches dead endpoints, non-m3u8 embed-only sites, and geo-blocked 403/451 media CDNs before import).
pub(crate) async fn probe_subscription_site(id: String, api: &str, kind: &str) -> SubscriptionProbeResult {
    if kind == "live-embedded" {
        let ok = embedded_playlists().lock().map(|g| g.contains_key(&id)).unwrap_or(false);
        return SubscriptionProbeResult{ id, ok, ms:0, playable:ok, reason: if ok {None} else {Some(crate::i18n_err::key("source.invalidResponse"))} };
    }
    if kind == "hpp-plugin" {
        let started = Instant::now();
        let mut headers = HashMap::new();
        headers.insert("Accept".into(), "*/*".into());
        let resp = host_http_request("GET", api, &headers, None, None, 2 * 1024 * 1024, 6).await;
        return match resp {
            Ok(r) => {
                let status = r.get("status").and_then(Value::as_u64).unwrap_or(0);
                let text = r.get("text").and_then(Value::as_str).unwrap_or("");
                let ok = (200..300).contains(&status) && is_hpp_plugin_code(text);
                SubscriptionProbeResult { id, ok, ms: started.elapsed().as_millis() as u64, playable: ok, reason: if ok { None } else { Some(crate::i18n_err::key("source.invalidResponse")) } }
            }
            Err(e) => SubscriptionProbeResult { id, ok: false, ms: started.elapsed().as_millis() as u64, playable: false, reason: Some(short_probe_error(&e, false)) },
        };
    }
    if kind == "live-url" || kind == "maccms-xml" {
        let started = Instant::now();
        let url = if kind == "maccms-xml" { append_query(api, "ac=videolist&pg=1") } else { api.to_string() };
        let mut headers = HashMap::new(); headers.insert("Accept".into(), "*/*".into());
        if kind == "live-url" { headers.insert("Range".into(), "bytes=0-262143".into()); }
        let resp = host_http_request("GET", &url, &headers, None, None, 1024*1024, 6).await;
        return match resp {
            Ok(r) => { let status=r.get("status").and_then(Value::as_u64).unwrap_or(0); let text=r.get("text").and_then(Value::as_str).unwrap_or("");
                let ok = (200..300).contains(&status) && if kind=="maccms-xml" { text.contains("<video>") } else { is_live_playlist_text(text) || text.contains("#EXTM3U") };
                SubscriptionProbeResult{ id, ok, ms: started.elapsed().as_millis() as u64, playable: ok, reason: if ok {None} else {Some(crate::i18n_err::key("source.invalidResponse"))} } }
            Err(e) if kind == "live-url" && e.contains("SRC_PARSE_BODY_LIMIT") =>
                SubscriptionProbeResult{ id, ok:true, ms: started.elapsed().as_millis() as u64, playable:true, reason: None },
            Err(e) => SubscriptionProbeResult{ id, ok:false, ms: started.elapsed().as_millis() as u64, playable:false, reason: Some(short_probe_error(&e,false)) }
        };
    }
    probe_maccms_site(id, api).await
}
pub(crate) async fn probe_maccms_site(id: String, api: &str) -> SubscriptionProbeResult {
    let started = Instant::now();
    let fail = |reason: String| SubscriptionProbeResult {
        id: id.clone(),
        ok: false,
        ms: started.elapsed().as_millis() as u64,
        playable: false,
        reason: Some(reason),
    };
    let parsed = match crate::network_policy::parse_target(api.trim()) {
        Ok(u) if u.scheme() == "https" || u.scheme() == "http" => u,
        Ok(_) => return fail(crate::i18n_err::key("source.httpsOnly")),
        Err(_) => return fail(crate::i18n_err::key("source.invalidUrl")),
    };
    let origin = parsed.origin().ascii_serialization();
    let detail_url = append_query(api.trim(), "ac=detail&pg=1");
    let mut headers = HashMap::new();
    headers.insert("Accept".into(), "application/json".into());
    let resp = match host_http_request(
        "GET",
        &detail_url,
        &headers,
        None,
        Some(&[origin]),
        1024 * 1024,
        5,
    )
    .await
    {
        Ok(r) => r,
        Err(e) => return fail(short_probe_error(&e, false)),
    };
    let status = resp.get("status").and_then(Value::as_u64).unwrap_or(0);
    if !(200..300).contains(&status) {
        return fail(format!("HTTP {status}"));
    }
    let text = resp.get("text").and_then(Value::as_str).unwrap_or("");
    let json_val: Value = match serde_json::from_str(text.trim_start_matches('\u{feff}').trim()) {
        Ok(v) => v,
        Err(_) => return fail(crate::i18n_err::key("source.invalidResponse")),
    };
    let Some(list) = json_val.get("list").and_then(Value::as_array) else {
        return fail(crate::i18n_err::key("source.invalidResponse"));
    };
    if list.is_empty() {
        return fail(crate::i18n_err::key("source.noStreams"));
    }

    let mut media_headers = HashMap::new();
    media_headers.insert("Accept".into(), "*/*".into());
    match classify_probe_stream(list) {
        ProbeStreamCandidate::HttpsHls(stream_url) => {
            let mresp = match host_http_request(
                "GET",
                &stream_url,
                &media_headers,
                None,
                None,
                256 * 1024,
                4,
            )
            .await
            {
                Ok(r) => r,
                Err(e) => return fail(short_probe_error(&e, true)),
            };
            let mstatus = mresp.get("status").and_then(Value::as_u64).unwrap_or(0);
            if mstatus == 403 || mstatus == 451 {
                return fail(crate::i18n_err::fmt1("source.streamRestricted", mstatus));
            }
            if !(200..300).contains(&mstatus) {
                return fail(crate::i18n_err::fmt1("source.streamError", mstatus));
            }
            let body = mresp.get("text").and_then(Value::as_str).unwrap_or("");
            if !body.contains("#EXTM3U") && !body.contains("#EXT-X-") {
                return fail(crate::i18n_err::key("source.invalidManifest"));
            }
        }
        ProbeStreamCandidate::HttpsMp4(stream_url) => {
            let head = host_http_request("HEAD", &stream_url, &media_headers, None, None, 16 * 1024, 4).await;
            let mstatus = match head {
                Ok(r) => r.get("status").and_then(Value::as_u64).unwrap_or(0),
                Err(e) => return fail(short_probe_error(&e, true)),
            };
            let final_status = if mstatus == 405 {
                let mut range_headers = media_headers;
                range_headers.insert("Range".into(), "bytes=0-63".into());
                match host_http_request("GET", &stream_url, &range_headers, None, None, 16 * 1024, 4).await {
                    Ok(r) => r.get("status").and_then(Value::as_u64).unwrap_or(0),
                    Err(e) => return fail(short_probe_error(&e, true)),
                }
            } else {
                mstatus
            };
            if final_status == 403 || final_status == 451 {
                return fail(crate::i18n_err::fmt1("source.streamRestricted", final_status));
            }
            if !(200..300).contains(&final_status) {
                return fail(crate::i18n_err::fmt1("source.streamError", final_status));
            }
        }
        ProbeStreamCandidate::InsecureOnly => return fail(crate::i18n_err::key("source.streamNotHttps")),
        ProbeStreamCandidate::None => return fail(crate::i18n_err::key("source.noDirectStream")),
    }

    SubscriptionProbeResult {
        id,
        ok: true,
        ms: started.elapsed().as_millis() as u64,
        playable: true,
        reason: None,
    }
}

/// Generic MacCMS v10 JSON protocol adapter executed inside HGhubX's QuickJS sandbox.
const MACCMS_ADAPTER_BODY_JS: &str = r##"
function buildUrl(params) {
  const qs = Object.keys(params)
    .filter((k) => params[k] !== undefined && params[k] !== null && params[k] !== "")
    .map((k) => encodeURIComponent(k) + "=" + encodeURIComponent(String(params[k])))
    .join("&");
  if (!qs) return API_URL;
  const qPos = API_URL.indexOf("?");
  if (qPos >= 0) {
    const query = API_URL.slice(qPos + 1);
    if (query.indexOf("url=") === 0) {
      let inner = query.slice(4);
      if (/^https?%3a/i.test(inner) && inner.indexOf("&") < 0) {
        try { inner = decodeURIComponent(inner); } catch (e) {}
      }
      if (/^https?:\/\//i.test(inner)) {
        const merged = inner + (inner.indexOf("?") >= 0 ? "&" : "?") + qs;
        return API_URL.slice(0, qPos + 1) + "url=" + encodeURIComponent(merged);
      }
    }
    return API_URL + "&" + qs;
  }
  return API_URL + "?" + qs;
}

function fetchJson(params, timeoutMs) {
  const res = host.fetch({
    url: buildUrl(params),
    method: "GET",
    headers: { Accept: "application/json" },
    timeoutMs: timeoutMs || 10000,
  });
  if (!res || !res.ok) {
    throw new Error("HTTP " + (res ? res.status : 0));
  }
  const clean = String(res.text || "").replace(/^\uFEFF/, "").trim();
  if (!clean) throw new Error("SRC_PARSE: empty response");
  if (clean.charAt(0) === "<") {
    throw new Error("SRC_PARSE: html instead of json");
  }
  let parsed;
  try {
    parsed = JSON.parse(clean);
  } catch (e) {
    throw new Error("SRC_PARSE: invalid json");
  }
  if (
    parsed &&
    parsed.code !== undefined &&
    parsed.code !== null &&
    parsed.code !== "" &&
    Number(parsed.code) !== 1 &&
    !Array.isArray(parsed.list) &&
    !Array.isArray(parsed.class)
  ) {
    const msg = String(parsed.msg || "").trim();
    throw new Error(msg || ('@@i18n:["error.maccmsApiError",' + JSON.stringify(String(parsed.code)) + ']'));
  }
  return parsed;
}

function stripHtml(text) {
  return String(text || "")
    .replace(/<[^>]+>/g, " ")
    .replace(/&nbsp;/gi, " ")
    .replace(/&amp;/gi, "&")
    .replace(/&lt;/gi, "<")
    .replace(/&gt;/gi, ">")
    .replace(/\s+/g, " ")
    .trim();
}

function normalizeUrl(raw) {
  const s = String(raw || "").trim();
  if (!s) return "";
  if (s.indexOf("//") === 0) return "https:" + s;
  if (s.indexOf("/") === 0 && API_ORIGIN) return API_ORIGIN + s;
  return s;
}

function parseEpisodes(v) {
  const froms = String(v.vod_play_from || "").split("$$$");
  const groups = String(v.vod_play_url || "").split("$$$");
  let best = [];
  let bestScore = -1;
  for (let i = 0; i < groups.length; i++) {
    const rawGroup = String(groups[i] || "").trim();
    if (!rawGroup) continue;
    const fromName = String(froms[i] || "").toLowerCase();
    const parts = rawGroup.split("#");
    const parsed = [];
    let hasM3u8 = false;
    let hasMp4 = false;
    let hasHttps = false;
    let looksWebPage = false;
    for (let j = 0; j < parts.length; j++) {
      const seg = String(parts[j] || "").trim();
      if (!seg) continue;
      const sep = seg.indexOf("$");
      const label = sep >= 0 ? seg.slice(0, sep).trim() : "";
      const url = normalizeUrl(sep >= 0 ? seg.slice(sep + 1) : seg);
      if (!/^https?:\/\//i.test(url)) continue;
      if (/^https:\/\//i.test(url)) hasHttps = true;
      if (/\.m3u8(\?|$)/i.test(url)) hasM3u8 = true;
      else if (/\.mp4(\?|$)/i.test(url)) hasMp4 = true;
      else if (/\.(?:html?|php)(\?|$)|\/share\//i.test(url)) looksWebPage = true;
      parsed.push({ label, url });
    }
    if (!parsed.length) continue;
    let score = Math.min(parsed.length, 40);
    if (hasM3u8 || fromName.indexOf("m3u8") >= 0) score += 100;
    else if (hasMp4) score += 40;
    else if (looksWebPage) score -= 60;
    if (hasHttps) score += 20;
    if (score > bestScore) {
      bestScore = score;
      best = parsed;
    }
  }
  return best.map((item, idx) => ({
    ep_num: idx + 1,
    title: item.label || "",
    duration: 0,
    status: 1,
    url: item.url,
  }));
}

function buildTags(v) {
  const out = [];
  const push = (t) => {
    const s = String(t || "").trim();
    if (s && out.indexOf(s) < 0 && out.length < 5) out.push(s);
  };
  push(v.type_name);
  push(v.vod_area);
  push(v.vod_year);
  String(v.vod_class || "")
    .split(/[,，/\s]+/)
    .forEach(push);
  return out;
}

function mapVideoCard(v, parsedEps) {
  const id = Number(v.vod_id) || 0;
  const eps = Array.isArray(parsedEps) ? parsedEps : parseEpisodes(v);
  const total = eps.length || Number(v.vod_total) || 1;
  const remarks = String(v.vod_remarks || "").trim();
  const isFinished =
    v.vod_isend === 1 ||
    v.vod_isend === "1" ||
    /完结|全\d|HD|BD|TC|正片|1080|4K/i.test(remarks);
  return {
    id,
    title: String(v.vod_name || "").trim() || ("#" + id),
    cover: normalizeUrl(v.vod_pic),
    description: stripHtml(v.vod_blurb || v.vod_content),
    tags: buildTags(v),
    score: parseFloat(v.vod_score || v.vod_douban_score || "0") || 0,
    episode_count: eps.length || total,
    total_episodes: total,
    duration: remarks || String(v.vod_duration || "").trim(),
    hot: Number(v.vod_hits) || 0,
    like_count: Number(v.vod_up) || 0,
    collect_count: 0,
    comment_count: 0,
    is_finished: Boolean(isFinished),
    is_original: 0,
    created_at: String(v.vod_time || ""),
  };
}

function mapPaged(data, reqPage, reqSize) {
  const rawList = Array.isArray(data && data.list) ? data.list : [];
  const items = rawList.map((v) => mapVideoCard(v)).filter((x) => x.id > 0);
  const page = Number(data && data.page) || reqPage || 1;
  const pages = Number(data && data.pagecount) || 1;
  const size = Number(data && data.limit) || reqSize || items.length || 20;
  const total = Number(data && data.total) || items.length;
  return { items, pagination: { page, pages, size, total } };
}

function readEpCache() {
  try {
    const raw = host.storage.get("ep_cache");
    const arr = raw ? JSON.parse(raw) : [];
    return Array.isArray(arr) ? arr : [];
  } catch (e) {
    return [];
  }
}

function writeEpCache(id, title, eps) {
  try {
    const numId = Number(id);
    const urls = eps.map((e) => ({ title: e.title, url: e.url }));
    const next = [{ id: numId, title, urls }]
      .concat(readEpCache().filter((x) => Number(x && x.id) !== numId))
      .slice(0, 8);
    host.storage.set("ep_cache", JSON.stringify(next));
  } catch (e) {}
}

module.exports = {
  init() {
    return { ok: true, protocol: "maccms-v10" };
  },
  home({ page = 1, size = 20 } = {}) {
    const data = fetchJson({ ac: "detail", pg: page });
    return mapPaged(data, page, size);
  },
  category({ cate = "", page = 1, size = 20 } = {}) {
    const data = fetchJson({ ac: "detail", t: cate, pg: page });
    return mapPaged(data, page, size);
  },
  topics() {
    const data = fetchJson({ ac: "list" });
    const classes = Array.isArray(data && data.class) ? data.class : [];
    const parentIds = {};
    for (let i = 0; i < classes.length; i++) {
      const pid = String(classes[i] && classes[i].type_pid || "").trim();
      if (pid && pid !== "0") parentIds[pid] = true;
    }
    const items = classes
      .filter((c) => !parentIds[String(c && c.type_id || "").trim()])
      .map((c) => ({
        id: Number(c.type_id) || 0,
        title: String(c.type_name || "").trim(),
        slug: String(c.type_id || "").trim(),
        cover: "",
      }))
      .filter((c) => c.title && c.slug);
    return { items };
  },
  topic({ slug = "", page = 1, size = 20 } = {}) {
    const data = fetchJson({ ac: "detail", t: slug, pg: page });
    const videos = mapPaged(data, page, size);
    const first = videos.items[0];
    return {
      topic: {
        id: Number(slug) || 0,
        title: (first && first.tags && first.tags[0]) || String(slug),
        slug: String(slug),
        cover: (first && first.cover) || "",
      },
      videos,
    };
  },
  search({ q = "", page = 1, size = 20 } = {}) {
    const kw = String(q || "").trim();
    if (!kw) {
      return { items: [], pagination: { page: 1, pages: 1, size, total: 0 }, keyword: "" };
    }
    const data = fetchJson({ ac: "detail", wd: kw, pg: page });
    const paged = mapPaged(data, page, size);
    return { items: paged.items, pagination: paged.pagination, keyword: kw };
  },
  detail({ id }) {
    const data = fetchJson({ ac: "detail", ids: id });
    const rawList = Array.isArray(data && data.list) ? data.list : [];
    const v = rawList[0];
    if (!v) throw new Error("error.maccmsVideoNotFound");
    const eps = parseEpisodes(v);
    const card = mapVideoCard(v, eps);
    writeEpCache(card.id, card.title, eps);
    const actor = String(v.vod_actor || v.vod_director || "").trim();
    return {
      ...card,
      duration: 0,
      description: stripHtml(v.vod_content || v.vod_blurb),
      episodes: eps.map(({ ep_num, title, duration, status }) => ({ ep_num, title, duration, status })),
      counts: {
        like: card.like_count,
        collect: 0,
        comment: 0,
        hot: card.hot,
      },
      author: { id: 0, name: actor || host.info.name },
      video_url: eps[0] ? eps[0].url : "",
    };
  },
  playback({ id, ep = 1 }) {
    const epNum = Math.max(1, Number(ep) || 1);
    const cached = readEpCache().find((x) => Number(x && x.id) === Number(id));
    if (cached && Array.isArray(cached.urls) && cached.urls[epNum - 1] && cached.urls[epNum - 1].url) {
      const hit = cached.urls[epNum - 1];
      return {
        id: String(id),
        ep: epNum,
        duration: 0,
        title: cached.title && hit.title ? cached.title + " · " + hit.title : (cached.title || hit.title || ("EP " + epNum)),
        video_url: hit.url,
      };
    }
    const data = fetchJson({ ac: "detail", ids: id });
    const rawList = Array.isArray(data && data.list) ? data.list : [];
    const v = rawList[0];
    if (!v) throw new Error("error.maccmsPlayUrlNotFound");
    const title = String(v.vod_name || "").trim();
    const eps = parseEpisodes(v);
    writeEpCache(Number(v.vod_id) || Number(id), title, eps);
    const chosen = eps[epNum - 1] || eps[0];
    if (!chosen || !chosen.url) throw new Error("error.maccmsNoDirectPlayUrl");
    return {
      id: String(id),
      ep: epNum,
      duration: 0,
      title: title && chosen.title ? title + " · " + chosen.title : (title || chosen.title || ("EP " + epNum)),
      video_url: chosen.url,
    };
  },
};
"##;

const MACCMS_XML_ADAPTER_BODY_JS: &str = r##"function buildUrl(params){const qs=Object.keys(params).filter(k=>params[k]!==undefined&&params[k]!==null&&params[k]!=="").map(k=>encodeURIComponent(k)+"="+encodeURIComponent(String(params[k]))).join("&");return API_URL+(API_URL.indexOf("?")>=0?"&":"?")+qs;}
function fetchText(params){const res=host.fetch({url:buildUrl(params),method:"GET",headers:{Accept:"application/xml,text/xml,*/*"},timeoutMs:15000});if(!res||!res.ok)throw new Error("HTTP "+(res?res.status:0));return String(res.text||"");}
function dec(s){return String(s||"").replace(/<!\[CDATA\[([\s\S]*?)\]\]>/g,"$1").replace(/&lt;/g,"<").replace(/&gt;/g,">").replace(/&quot;/g,'"').replace(/&apos;/g,"'").replace(/&amp;/g,"&").trim();}
function tag(block,name){const m=new RegExp("<"+name+"(?:\\s[^>]*)?>([\\s\\S]*?)</"+name+">").exec(block);return m?dec(m[1]):"";}
function stripHtml(t){return dec(t).replace(/<[^>]+>/g," ").replace(/\s+/g," ").trim();}
function normalizeUrl(raw){const s=String(raw||"").trim();if(s.indexOf("//")===0)return "https:"+s;if(s.indexOf("/")===0&&API_ORIGIN)return API_ORIGIN+s;return s;}
function parseVideos(xml){const out=[];const re=/<video>([\s\S]*?)<\/video>/g;let m;while((m=re.exec(xml))){const b=m[1];const id=Number(tag(b,"id"))||0;if(!id)continue;
 const dds=[];const dre=/<dd[^>]*flag="([^"]*)"[^>]*>([\s\S]*?)<\/dd>/g;let d;while((d=dre.exec(b))){dds.push({flag:d[1],content:dec(d[2])});}
 if(!dds.length){const c=tag(b,"dl");if(c)dds.push({flag:"",content:c});}
 out.push({id:tag(b,"id"),tid:tag(b,"tid"),name:tag(b,"name"),type:tag(b,"type"),pic:tag(b,"pic"),lang:tag(b,"lang"),area:tag(b,"area"),year:tag(b,"year"),state:tag(b,"state"),note:tag(b,"note"),actor:tag(b,"actor"),director:tag(b,"director"),des:tag(b,"des"),last:tag(b,"last"),dds});}
 const lm=/<list[^>]*page="(\d+)"[^>]*pagecount="(\d+)"[^>]*pagesize="(\d+)"[^>]*recordcount="(\d+)"/.exec(xml);
 return {videos:out,page:lm?Number(lm[1]):1,pages:lm?Number(lm[2]):1,size:lm?Number(lm[3]):out.length,total:lm?Number(lm[4]):out.length};}
function parseEpisodes(v){let best=[],bestScore=-1;for(const dd of v.dds){const parts=dd.content.split("#");const parsed=[];let score=0;
 for(const seg0 of parts){const seg=seg0.trim();if(!seg)continue;const sep=seg.indexOf("$");const label=sep>=0?seg.slice(0,sep).trim():"";const url=normalizeUrl(sep>=0?seg.slice(sep+1):seg);if(!/^https?:\/\//i.test(url))continue;parsed.push({label,url});if(/\.m3u8(\?|$)/i.test(url))score+=100;else if(/\.mp4(\?|$)/i.test(url))score+=40;}
 if(/m3u8/i.test(dd.flag))score+=50;score+=Math.min(parsed.length,40);if(parsed.length&&score>bestScore){bestScore=score;best=parsed;}}
 return best.map((x,i)=>({ep_num:i+1,title:x.label||"",duration:0,status:1,url:x.url}));}
function card(v,eps){eps=eps||parseEpisodes(v);const tags=[];[v.type,v.area,v.year].forEach(t=>{if(t&&tags.indexOf(t)<0)tags.push(t);});
 return {id:Number(v.id)||0,title:v.name||("#"+v.id),cover:normalizeUrl(v.pic),description:stripHtml(v.des),tags,score:0,episode_count:eps.length||1,total_episodes:eps.length||1,duration:v.note||"",hot:0,like_count:0,collect_count:0,comment_count:0,is_finished:true,is_original:0,created_at:v.last||""};}
function paged(data,page,size){return {items:data.videos.map(v=>card(v)).filter(x=>x.id>0),pagination:{page:data.page||page,pages:data.pages||1,size:data.size||size,total:data.total||data.videos.length}};}
function readCache(){try{const a=JSON.parse(host.storage.get("ep_cache")||"[]");return Array.isArray(a)?a:[];}catch(e){return[];}}
function writeCache(id,title,eps){try{host.storage.set("ep_cache",JSON.stringify([{id:Number(id),title,urls:eps.map(e=>({title:e.title,url:e.url}))}].concat(readCache().filter(x=>Number(x.id)!==Number(id))).slice(0,8)));}catch(e){}}
module.exports={
 init(){return{ok:true,protocol:"maccms-xml"};},
 home({page=1,size=20}={}){return paged(parseVideos(fetchText({ac:"videolist",pg:page})),page,size);},
 category({cate="",page=1,size=20}={}){return paged(parseVideos(fetchText({ac:"videolist",t:cate,pg:page})),page,size);},
 topics(){const xml=fetchText({ac:"list"});const items=[];const re=/<ty\s+id="([^"]+)"[^>]*>([\s\S]*?)<\/ty>/g;let m;while((m=re.exec(xml))){items.push({id:Number(m[1])||0,title:dec(m[2]),slug:String(m[1]),cover:""});}return{items};},
 topic({slug="",page=1,size=20}={}){const videos=paged(parseVideos(fetchText({ac:"videolist",t:slug,pg:page})),page,size);return{topic:{id:Number(slug)||0,title:String(slug),slug:String(slug),cover:(videos.items[0]||{}).cover||""},videos};},
 search({q="",page=1,size=20}={}){const kw=String(q||"").trim();if(!kw)return{items:[],pagination:{page:1,pages:1,size,total:0},keyword:""};const p=paged(parseVideos(fetchText({ac:"videolist",wd:kw,pg:page})),page,size);return{items:p.items,pagination:p.pagination,keyword:kw};},
 detail({id}){const data=parseVideos(fetchText({ac:"videolist",ids:id}));const v=data.videos[0];if(!v)throw new Error("error.maccmsVideoNotFound");const eps=parseEpisodes(v);const c=card(v,eps);writeCache(c.id,c.title,eps);
  return Object.assign({},c,{duration:0,description:stripHtml(v.des),episodes:eps.map(e=>({ep_num:e.ep_num,title:e.title,duration:0,status:1})),counts:{like:0,collect:0,comment:0,hot:0},author:{id:0,name:v.actor||v.director||host.info.name},video_url:eps[0]?eps[0].url:""});},
 playback({id,ep=1}){const epNum=Math.max(1,Number(ep)||1);const hit=readCache().find(x=>Number(x.id)===Number(id));
  if(hit&&hit.urls&&hit.urls[epNum-1])return{id:String(id),ep:epNum,duration:0,title:hit.title,video_url:hit.urls[epNum-1].url};
  const data=parseVideos(fetchText({ac:"videolist",ids:id}));const v=data.videos[0];if(!v)throw new Error("error.maccmsPlayUrlNotFound");const eps=parseEpisodes(v);writeCache(v.id,v.name,eps);const chosen=eps[epNum-1]||eps[0];if(!chosen)throw new Error("error.maccmsNoDirectPlayUrl");
  return{id:String(id),ep:epNum,duration:0,title:v.name,video_url:chosen.url};}
};
"##;
const LIVE_ADAPTER_BODY_JS: &str = r##"function cleanUrl(u){return String(u||"").trim().replace(/\$\([^)]*\)\s*$/,"").trim();}
let cacheText=null;let synthetic=false;let m3uMode=false;let probeMeta=null;
function stripUntested(name){const m=/〔未测〕\s*$/.exec(name);return m?{name:name.slice(0,m.index).trim(),untested:true}:{name:name,untested:false};}
function statusTag(untested){return untested?"未测":"已连通";}
function loadText(){
 if(cacheText!==null)return cacheText;
 if(EMBEDDED_GZ){
   const res=host.crypto.gunzip({b64:EMBEDDED_GZ,maxBytes:25165824,textOnly:true});
   EMBEDDED_GZ=null;cacheText=String(res.text||"");
 }else if(/\.m3u8(\?|#|$)/i.test(LIVE_URL)){synthetic=true;cacheText="";}
 else{
   const res=host.fetch({url:LIVE_URL,method:"GET",headers:{Accept:"text/plain,*/*"},timeoutMs:30000,maxResponseBytes:25165824});
   if(!res||!res.ok)throw new Error("HTTP "+(res?res.status:0));
   cacheText=String(res.text||"");
   if(/^\s*#EXTM3U/.test(cacheText)&&cacheText.indexOf("#EXTINF")<0){synthetic=true;cacheText="";}
 }
 m3uMode=/^\s*#EXTM3U/.test(cacheText)&&cacheText.indexOf("#EXTINF")>=0;
 const pm=/^#hgprobe\s+(\{[^\n]*\})/.exec(cacheText);if(pm){try{probeMeta=JSON.parse(pm[1]);}catch(e){}}
 return cacheText;
}
function makeUrls(rest){
 const parts=String(rest||"").split("#");const urls=[];
 for(const part of parts){const u=cleanUrl(part);if(!/^https?:\/\//i.test(u))continue;if(urls.indexOf(u)>=0)continue;urls.push(u);if(urls.length>=64)break;}
 urls.sort((a,b)=>((/\.m3u8/i.test(b)?1:0)-(/\.m3u8/i.test(a)?1:0)));
 return urls;
}
// Stream-scan channels one at a time; never materializes the full channel list,
// so a 10MB+ playlist only retains the raw text, not tens of thousands of objects.
function scan(cb){
 const text=loadText();
 if(synthetic){cb({name:"直播",group:"直播",urls:[LIVE_URL]},0);return;}
 let group="直播";let pending=null;let idx=0;let pos=0;const len=text.length;
 while(pos<=len){
   let nl=text.indexOf("\n",pos);if(nl<0)nl=len;
   const linePos=pos;const line=text.slice(pos,nl).trim();pos=nl+1;
   if(line){
     if(m3uMode){
       if(line.indexOf("#EXTINF")===0){const gm=/group-title="([^"]*)"/.exec(line);const name=line.slice(line.lastIndexOf(",")+1).trim();pending={name:name||"频道",group:gm&&gm[1]?gm[1]:group};}
       else if(line.indexOf("#EXTGRP:")===0){group=line.slice(8).trim()||group;}
       else if(line[0]!=="#"&&pending){const urls=makeUrls(line);if(urls.length){if(cb({name:pending.name,group:pending.group,urls:urls},idx++,linePos)===false)return;}pending=null;}
     }else{
       const gm=/^(.+?),\s*#genre#\s*$/.exec(line);
       if(gm){group=gm[1].trim()||group;}
       else if(line.indexOf("#hgprobe")===0){/* probe metadata */}
       else{const ci=line.indexOf(",");if(ci>0){const st=stripUntested(line.slice(0,ci).trim());const urls=makeUrls(line.slice(ci+1));if(st.name&&urls.length){if(cb({name:st.name,group:group,urls:urls,untested:st.untested},idx++,linePos)===false)return;}}}
     }
   }
   if(nl>=len)break;
 }
}
function card(c,i){return{id:i+1,title:c.name,cover:"",description:c.group,tags:probeMeta?[c.group,statusTag(c.untested)]:[c.group],score:0,episode_count:c.urls.length,total_episodes:c.urls.length,duration:"直播",hot:0,like_count:0,collect_count:0,comment_count:0,is_finished:false,is_original:0,created_at:""};}
let index=null;
function ensureIndex(){
 if(index)return index;
 const pos=[];const names=[];const groups=[];const counts=[];const untested=[];
 scan((c,i,p)=>{pos.push(p||0);names.push(c.name);groups.push(c.group);counts.push(c.urls.length);untested.push(!!c.untested);});
 index={pos:pos,names:names,groups:groups,counts:counts,untested:untested,total:names.length};
 return index;
}
function cardAt(ix,i){return{id:i+1,title:ix.names[i],cover:"",description:ix.groups[i],tags:probeMeta?[ix.groups[i],statusTag(ix.untested[i])]:[ix.groups[i]],score:0,episode_count:ix.counts[i],total_episodes:ix.counts[i],duration:"直播",hot:0,like_count:0,collect_count:0,comment_count:0,is_finished:false,is_original:0,created_at:""};}
function collect(filter,page,size){
 page=Math.max(1,Number(page)||1);size=Math.max(1,Number(size)||20);
 const ix=ensureIndex();const start=(page-1)*size;const items=[];let total=0;
 for(let i=0;i<ix.total;i++){
   if(filter&&!filter(ix.names[i],ix.groups[i],ix.untested[i]))continue;
   const n=total++;if(n>=start&&items.length<size)items.push(cardAt(ix,i));
 }
 return{items:items,pagination:{page:page,pages:Math.max(1,Math.ceil(total/size)),size:size,total:total}};
}
function findChannel(id){
 const want=Number(id)-1;const ix=ensureIndex();
 if(want<0||want>=ix.total)return null;
 if(synthetic)return{name:ix.names[want],group:ix.groups[want],urls:[LIVE_URL]};
 const text=loadText();let nl=text.indexOf("\n",ix.pos[want]);if(nl<0)nl=text.length;
 const line=text.slice(ix.pos[want],nl).trim();
 const urls=m3uMode?makeUrls(line):makeUrls(line.slice(line.indexOf(",")+1));
 return{name:ix.names[want],group:ix.groups[want],urls:urls,untested:ix.untested[want]};
}
module.exports={
 init(){return{ok:true,protocol:"live-playlist"};},
 home({page=1,size=20}={}){return collect(null,page,size);},
 category({cate="",page=1,size=20}={}){const r=collect((n,g)=>!cate||g===cate,page,size);return r.pagination.total?r:collect(null,page,size);},
 topics(){const ix=ensureIndex();const seen={};const items=[];for(let i=0;i<ix.total&&items.length<1000;i++){const g=ix.groups[i];if(!seen[g]){seen[g]=1;items.push({id:items.length+1,title:g,slug:g,cover:""});}}return{items:items};},
 topic({slug="",page=1,size=20}={}){const videos=collect((n,g)=>g===slug,page,size);return{topic:{id:0,title:String(slug),slug:String(slug),cover:""},videos:videos};},
 search({q="",page=1,size=20}={}){let kw=String(q||"").trim();let want=null;if(kw.indexOf("已连通")===0){want=false;kw=kw.slice(3).trim();}else if(kw.indexOf("未测")===0){want=true;kw=kw.slice(2).trim();}const low=kw.toLowerCase();if(!low&&want===null)return{items:[],pagination:{page:1,pages:1,size:size,total:0},keyword:""};const r=collect((n,g,u)=>(want===null||u===want)&&(!low||n.toLowerCase().indexOf(low)>=0||g.toLowerCase().indexOf(low)>=0),page,size);return{items:r.items,pagination:r.pagination,keyword:q};},
 detail({id}){const i=Number(id)-1;const c=findChannel(id);if(!c)throw new Error("error.maccmsVideoNotFound");
  return Object.assign({},card(c,i),{duration:0,episodes:c.urls.map((u,j)=>({ep_num:j+1,title:"线路"+(j+1)+(probeMeta?" · "+statusTag(c.untested):""),duration:0,status:1})),counts:{like:0,collect:0,comment:0,hot:0},author:{id:0,name:host.info.name},video_url:c.urls[0]});},
 playback({id,ep=1}){const c=findChannel(id);if(!c)throw new Error("error.maccmsPlayUrlNotFound");const epNum=Math.max(1,Number(ep)||1);const url=c.urls[epNum-1]||c.urls[0];
  return{id:String(id),ep:epNum,duration:0,title:c.name,video_url:url};}
};
"##;
pub(crate) fn render_maccms_adapter_code(api_url: &str, origin: &str) -> Result<String, String> {
    let api_lit = serde_json::to_string(api_url)
        .map_err(|e| crate::i18n_err::fmt1("error.subscriptionSerializeFailed", e))?;
    let origin_lit = serde_json::to_string(origin)
        .map_err(|e| crate::i18n_err::fmt1("error.subscriptionSerializeFailed", e))?;
    Ok(format!(
        "// Generic MacCMS v10 JSON adapter\nconst API_URL = {api_lit};\nconst API_ORIGIN = {origin_lit};\n{MACCMS_ADAPTER_BODY_JS}"
    ))
}



/// Stream-normalize a live playlist (txt genre format or m3u) into compact txt:
/// strips non-http(s) lines, dedupes URLs per channel and identical channel
/// lines, sorts m3u8 first. Line-by-line, retains only the output + line hashes.
fn normalize_live_playlist(raw: &str) -> String {
    fn clean_url(u: &str) -> &str {
        let t = u.trim();
        if t.ends_with(')') {
            if let Some(i) = t.rfind("$(") {
                return t[..i].trim();
            }
        }
        t
    }
    fn push_channel(
        out: &mut String,
        seen: &mut HashSet<u128>,
        last_group: &mut String,
        group: &str,
        name: &str,
        rest: &str,
    ) {
        let name = name.trim();
        if name.is_empty() {
            return;
        }
        let mut urls: Vec<&str> = Vec::new();
        for part in rest.split('#') {
            let u = clean_url(part);
            let lower = u.get(..8).unwrap_or("").to_ascii_lowercase();
            if !(lower.starts_with("http://") || lower.starts_with("https://")) {
                continue;
            }
            if urls.contains(&u) {
                continue;
            }
            urls.push(u);
            if urls.len() >= 64 {
                break;
            }
        }
        if urls.is_empty() {
            return;
        }
        urls.sort_by_key(|u| if u.to_ascii_lowercase().contains(".m3u8") { 0 } else { 1 });
        // Keep group names within catalog id/label limits (64 chars, no <>) so a
        // large playlist import never fails package validation on one group.
        let group: String = group
            .trim()
            .chars()
            .map(|c| if c == ',' { ' ' } else { c })
            .filter(|&c| c != '<' && c != '>')
            .take(64)
            .collect();
        let group = group.trim().to_string();
        let group = if group.is_empty() { "直播".to_string() } else { group };
        let mut line = String::with_capacity(name.len() + rest.len() + 2);
        line.push_str(name);
        line.push(',');
        line.push_str(&urls.join("#"));
        let digest = ring::digest::digest(&ring::digest::SHA256, line.as_bytes());
        let mut key = [0u8; 16];
        key.copy_from_slice(&digest.as_ref()[..16]);
        // Identical channel under a different group is a different listing.
        let gdigest = ring::digest::digest(&ring::digest::SHA256, group.as_bytes());
        for (k, g) in key.iter_mut().zip(gdigest.as_ref()) {
            *k ^= g;
        }
        if !seen.insert(u128::from_le_bytes(key)) {
            return;
        }
        if *last_group != group {
            out.push_str(&group);
            out.push_str(",#genre#\n");
            *last_group = group;
        }
        out.push_str(&line);
        out.push('\n');
    }

    let text = raw.trim_start_matches('\u{feff}');
    let m3u_mode = text.trim_start().starts_with("#EXTM3U") && text.contains("#EXTINF");
    let mut out = String::with_capacity(text.len().min(1024 * 1024));
    let mut seen: HashSet<u128> = HashSet::new();
    let mut group = "直播".to_string();
    let mut last_group = String::new();
    let mut pending: Option<(String, String)> = None;
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if m3u_mode {
            if let Some(rest) = line.strip_prefix("#EXTINF") {
                let name = rest
                    .rsplit(',')
                    .next()
                    .map(str::trim)
                    .filter(|n| !n.is_empty())
                    .unwrap_or("频道")
                    .to_string();
                let grp = rest
                    .split("group-title=\"")
                    .nth(1)
                    .and_then(|t| t.split('"').next())
                    .map(str::trim)
                    .filter(|g| !g.is_empty())
                    .unwrap_or(&group)
                    .to_string();
                pending = Some((name, grp));
            } else if let Some(g) = line.strip_prefix("#EXTGRP:") {
                let g = g.trim();
                if !g.is_empty() {
                    group = g.to_string();
                }
            } else if !line.starts_with('#') {
                if let Some((name, grp)) = pending.take() {
                    push_channel(&mut out, &mut seen, &mut last_group, &grp, &name, line);
                }
            }
        } else if let Some(g) = line
            .strip_suffix(",#genre#")
            .or_else(|| line.strip_suffix(", #genre#"))
        {
            let g = g.trim();
            if !g.is_empty() {
                group = g.to_string();
            }
        } else if let Some((name, rest)) = line.split_once(',') {
            push_channel(&mut out, &mut seen, &mut last_group, &group, name, rest);
        }
    }
    out
}

/// gzip + base64 a normalized playlist for embedding in the adapter code.
/// A 10 MB txt compresses to roughly 2.4 MB of base64, well under the code cap.
fn compress_embedded_playlist(normalized: &str) -> Result<String, String> {
    let mut enc = GzEncoder::new(Vec::new(), Compression::new(9));
    enc.write_all(normalized.as_bytes())
        .map_err(|e| crate::i18n_err::fmt1("error.sourceCompressFailed", e))?;
    let gz = enc
        .finish()
        .map_err(|e| crate::i18n_err::fmt1("error.sourceCompressFailed", e))?;
    Ok(B64_STD.encode(gz))
}

fn build_live_package(site: &SubscriptionSiteInput, url: &str, embedded: Option<&str>) -> Result<SourcePackage, String> {
    let (origin, host) = if url.is_empty() { ("https://local.invalid".to_string(), "local".to_string()) }
        else { let parsed = crate::network_policy::parse_target(url)?; (parsed.origin().ascii_serialization(), parsed.host_str().unwrap_or("live").to_string()) };
    let mut used = HashSet::new();
    let id = match site.id.as_deref().map(str::trim).filter(|s| is_safe_id(s)) {
        Some(valid) => valid.to_string(),
        None => make_source_id(&host, if url.is_empty() { &site.name } else { url }, &mut used).replace("maccms.", "live."),
    };
    let name = sanitize_label(&site.name, &host, 80);
    let url_lit = serde_json::to_string(url).unwrap_or_default();
    let (emb_gz, catalog) = match embedded {
        Some(text) => {
            let normalized = normalize_live_playlist(text);
            if normalized.is_empty() {
                return Err(crate::i18n_err::key("error.subscriptionNoMaccmsSites"));
            }
            let mut seen = HashSet::new();
            let mut channels = Vec::new();
            for line in normalized.lines() {
                if let Some(g) = line.strip_suffix(",#genre#") {
                    // Catalog ids/labels are capped at 64 chars and must not contain <>;
                    // sanitize instead of failing the whole large-playlist import.
                    let g: String = g.trim().chars().filter(|&c| c != '<' && c != '>').take(64).collect();
                    let g = g.trim();
                    if !g.is_empty() && seen.insert(g.to_string()) {
                        channels.push(CatalogChannel{ id:g.to_string(), label:g.to_string(), kind:Some("video".into()), icon:None, sorts:vec![], preview:None });
                    }
                }
            }
            let catalog = if channels.is_empty() { None } else { Some(SourceCatalogConfig{ channels, ..Default::default() }) };
            (compress_embedded_playlist(&normalized)?, catalog)
        }
        None => (String::new(), None),
    };
    let emb_lit = serde_json::to_string(&emb_gz).unwrap_or_default();
    let code = format!("const LIVE_URL = {url_lit};\nlet EMBEDDED_GZ = {emb_lit};\n{LIVE_ADAPTER_BODY_JS}");
    let pkg = SourcePackage {
        schema_version: CURRENT_SCHEMA_VERSION,
        manifest: SourceManifest {
            schema_version: CURRENT_SCHEMA_VERSION, id, name, version: "1.0.0".into(), api_version: SUPPORTED_API_VERSION.into(),
            description: format!("Live playlist · {host}"), author: "Live Subscription".into(),
            runtime: SourceRuntime { kind: "quickjs".into(), entry: "inline".into() },
            network: SourceNetwork { origins: if url.is_empty() { vec![] } else { vec![origin] }, media_origins: vec![], publish_origins: vec![], mode: None },
            capabilities: SourceCapabilities { home: true, search: true,
                catalog: CatalogCapabilities { categories: true, topics: Some(true), tags: false, rankings: false, authors: false },
                detail: DetailCapabilities { episodes: true, related: false, comments: false },
                playback: PlaybackCapabilities { hls: true, mp4: true, flv: true, subtitles: false, qualities: false, danmaku: false },
                posts: false, account: false, lines: false },
            media: None, catalog, links: None, account: None,
        },
        code, update_urls: vec![], signature: None, code_sha256: Default::default(),
    };
    validate_package(&pkg)?;
    Ok(pkg)
}
pub(crate) fn build_maccms_package(
    site: &SubscriptionSiteInput,
    catalog: Option<SourceCatalogConfig>,
) -> Result<SourcePackage, String> {
    let kind = site.kind.as_deref().unwrap_or("maccms-json");
    if kind == "live-embedded" {
        let text = site.id.as_deref().and_then(|id| embedded_playlists().lock().ok().and_then(|mut g| g.remove(id)))
            .ok_or_else(|| crate::i18n_err::key("error.subscriptionNoMaccmsSites"))?;
        return build_live_package(site, "", Some(&text));
    }
    let parsed = crate::network_policy::parse_target(site.api.trim())?;
    if parsed.scheme() != "https" && parsed.scheme() != "http" {
        return Err(crate::i18n_err::fmt1(
            "error.subscriptionSiteHttpsOnly",
            &site.api,
        ));
    }
    if kind == "live-url" {
        return build_live_package(site, site.api.trim(), None);
    }
    let canonical = canonical_api_url(&parsed);
    let host = parsed
        .host_str()
        .ok_or_else(|| crate::i18n_err::key("error.subscriptionSiteMissingHost"))?;
    let origin = parsed.origin().ascii_serialization();
    let mut used = HashSet::new();
    let id = match site.id.as_deref().map(str::trim).filter(|s| is_safe_id(s)) {
        Some(valid) => valid.to_string(),
        None => make_source_id(host, &canonical, &mut used),
    };
    let name = sanitize_label(&site.name, host, 80);
    let code = if kind == "maccms-xml" {
        let api_lit = serde_json::to_string(&canonical).unwrap_or_default();
        let origin_lit = serde_json::to_string(&origin).unwrap_or_default();
        format!("const API_URL = {api_lit};\nconst API_ORIGIN = {origin_lit};\n{MACCMS_XML_ADAPTER_BODY_JS}")
    } else { render_maccms_adapter_code(&canonical, &origin)? };
    let pkg = SourcePackage {
        schema_version: CURRENT_SCHEMA_VERSION,
        manifest: SourceManifest {
            schema_version: CURRENT_SCHEMA_VERSION,
            id,
            name,
            version: "1.0.0".into(),
            api_version: SUPPORTED_API_VERSION.into(),
            description: format!("{} · {host}", if kind=="maccms-xml" {"MacCMS XML"} else {"MacCMS JSON"}),
            author: "MacCMS Subscription".into(),
            runtime: SourceRuntime {
                kind: "quickjs".into(),
                entry: "inline".into(),
            },
            network: SourceNetwork {
                origins: vec![origin],
                media_origins: vec![],
                publish_origins: vec![],
                mode: None,
            },
            capabilities: SourceCapabilities {
                home: true,
                search: true,
                catalog: CatalogCapabilities {
                    categories: true,
                    topics: Some(false),
                    tags: false,
                    rankings: false,
                    authors: false,
                },
                detail: DetailCapabilities {
                    episodes: true,
                    related: false,
                    comments: false,
                },
                playback: PlaybackCapabilities {
                    hls: true,
                    mp4: false,
                    flv: false,
                    subtitles: false,
                    qualities: false,
                    danmaku: false,
                },
                posts: false,
                account: false,
                lines: false,
            },
            media: None,
            catalog,
            links: None,
            account: None,
        },
        code,
        update_urls: vec![],
        signature: None,
        code_sha256: Default::default(),
    };
    validate_package(&pkg)?;
    Ok(pkg)
}


// ---- HPP 1.0 plugin list (HGhub manifest) adapter ----
//
// A plugin list is `{ name, description, plugins: [{ id, name, version, url,
// description }] }`; each url points at a single-file ESM source
// (`export const meta = {...}` + `export default function (hg) {...}`).
// Importing wraps the plugin code in hpp_adapter.js, which provides the `hg`
// host API over the HGhubX QuickJS host and maps the capability namespaces
// (home/catalog/search/media) onto the HGhubX source contract.

const HPP_ADAPTER_JS: &str = include_str!("hpp_adapter.js");
const HPP_ADAPTER_MARKER: &str = "// --- HGhubX contract mapping ---";

pub(crate) fn is_hpp_plugin_code(raw: &str) -> bool {
    raw.contains("export const meta") && raw.contains("export default")
}

fn hpp_source_id(key: &str) -> String {
    let mut slug = String::from("hpp.");
    for ch in key.trim().to_ascii_lowercase().chars() {
        if ch.is_ascii_lowercase() || ch.is_ascii_digit() || matches!(ch, '.' | '-' | '_') {
            slug.push(ch);
        } else {
            slug.push('-');
        }
    }
    while slug.ends_with('.') || slug.ends_with('-') || slug.ends_with('_') {
        slug.pop();
    }
    if slug.len() > 96 {
        slug.truncate(96);
        while slug.ends_with('.') || slug.ends_with('-') || slug.ends_with('_') {
            slug.pop();
        }
    }
    if is_safe_id(&slug) {
        slug
    } else {
        format!("hpp.{}", sha256_short_hex(key))
    }
}

#[derive(Debug, Default)]
struct HppMeta {
    id: Option<String>,
    name: Option<String>,
    version: Option<String>,
    description: Option<String>,
    author: Option<String>,
    link_domains: Vec<String>,
    allow_insecure_http: bool,
}

/// Extract a JS string literal following `field:` inside the meta object.
fn hpp_meta_string(meta: &str, field: &str) -> Option<String> {
    let needle = format!("{field}:");
    let mut search_from = 0usize;
    while let Some(pos) = meta[search_from..].find(&needle) {
        let start = search_from + pos + needle.len();
        let rest = meta[start..].trim_start();
        // Only accept when the field starts a line-ish position (avoid matching
        // inside longer identifiers or string values).
        let before = meta[..search_from + pos].chars().last();
        if matches!(before, Some(c) if c.is_ascii_alphanumeric() || c == '_' || c == '"' || c == '\'') {
            search_from = start;
            continue;
        }
        let mut chars = rest.chars();
        let quote = chars.next()?;
        if quote != '\'' && quote != '"' && quote != '`' {
            search_from = start;
            continue;
        }
        let mut out = String::new();
        let mut escaped = false;
        for ch in chars {
            if escaped {
                out.push(match ch {
                    'n' => '\n',
                    't' => '\t',
                    'r' => '\r',
                    other => other,
                });
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == quote {
                return Some(out);
            } else {
                out.push(ch);
            }
        }
        return None;
    }
    None
}

fn parse_hpp_meta(code: &str) -> HppMeta {
    let mut meta = HppMeta::default();
    let Some(start) = code.find("export const meta") else {
        return meta;
    };
    // Meta object is small; bound the scan so later code cannot spoof fields.
    let mut end = (start + 8192).min(code.len());
    while end > start && !code.is_char_boundary(end) {
        end -= 1;
    }
    let window = &code[start..end];
    meta.id = hpp_meta_string(window, "id");
    meta.name = hpp_meta_string(window, "name");
    meta.version = hpp_meta_string(window, "version");
    meta.description = hpp_meta_string(window, "description");
    meta.author = hpp_meta_string(window, "author");
    meta.allow_insecure_http = window.contains("allowInsecureHttp: true")
        || window.contains("allowInsecureHttp:true");
    if let Some(pos) = window.find("linkDomains") {
        let rest = &window[pos..];
        if let (Some(open), Some(close)) = (rest.find('['), rest.find(']')) {
            if open < close {
                for part in rest[open + 1..close].split(',') {
                    let domain = part.trim().trim_matches(|c| c == '\'' || c == '"' || c == '`').trim();
                    if !domain.is_empty() && domain.len() <= 253 {
                        meta.link_domains.push(domain.to_ascii_lowercase());
                    }
                }
            }
        }
    }
    meta
}

/// Collect fetch origins for the package whitelist: declared link domains
/// plus every literal http(s) origin in the plugin code (API/CDN hosts).
fn hpp_collect_origins(meta: &HppMeta, code: &str) -> Vec<String> {
    let mut origins: Vec<String> = Vec::new();
    let mut push = |origin: String, origins: &mut Vec<String>| {
        if origins.len() < MAX_ORIGINS && !origins.contains(&origin) {
            origins.push(origin);
        }
    };
    for domain in &meta.link_domains {
        let host = domain.trim_start_matches("*.");
        if host.is_empty() || host.contains('/') || host.contains(char::is_whitespace) {
            continue;
        }
        push(format!("https://{host}"), &mut origins);
        if meta.allow_insecure_http {
            push(format!("http://{host}"), &mut origins);
        }
    }
    for scheme in ["https://", "http://"] {
        if scheme == "http://" && !meta.allow_insecure_http {
            continue;
        }
        let mut rest = code;
        while let Some(pos) = rest.find(scheme) {
            rest = &rest[pos + scheme.len()..];
            let host_end = rest
                .find(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | ':')))
                .unwrap_or(rest.len());
            let host = &rest[..host_end];
            let hostname = host.split(':').next().unwrap_or("");
            if hostname.contains('.')
                && !hostname.ends_with(".example.com")
                && hostname != "example.com"
                && hostname != "www.w3.org"
            {
                push(format!("{scheme}{host}"), &mut origins);
            }
            if origins.len() >= MAX_ORIGINS {
                break;
            }
        }
    }
    origins
}

fn transform_hpp_code(code: &str) -> String {
    let mut out = code.to_string();
    out = out.replacen("export const meta", "const __HPP_META__", 1);
    if out.contains("export default function") {
        out = out.replacen("export default function", "const __HPP_FACTORY__ = function", 1);
    } else if out.contains("export default") {
        out = out.replacen("export default", "const __HPP_FACTORY__ =", 1);
    }
    // Drop bare export lists (`export { a, b };`) if present.
    while let Some(pos) = out.find("export {") {
        match out[pos..].find('}') {
            Some(end) => {
                let mut tail = pos + end + 1;
                if out[tail..].starts_with(';') {
                    tail += 1;
                }
                out.replace_range(pos..tail, "");
            }
            None => break,
        }
    }
    out
}

pub(crate) fn build_hpp_package(
    site: &SubscriptionSiteInput,
    plugin_code: &str,
) -> Result<SourcePackage, String> {
    if !is_hpp_plugin_code(plugin_code) {
        return Err(crate::i18n_err::key("source.invalidManifest"));
    }
    let meta = parse_hpp_meta(plugin_code);
    let key = meta
        .id
        .clone()
        .filter(|v| !v.trim().is_empty())
        .unwrap_or_else(|| site.name.clone());
    let id = match site.id.as_deref().map(str::trim).filter(|v| is_safe_id(v)) {
        Some(valid) => valid.to_string(),
        None => hpp_source_id(&key),
    };
    let name = sanitize_label(meta.name.as_deref().unwrap_or(&site.name), &key, 80);
    let version = meta
        .version
        .clone()
        .filter(|v| {
            let v = v.trim();
            !v.is_empty()
                && v.len() <= 32
                && v.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | '+'))
        })
        .unwrap_or_else(|| "1.0.0".into());
    let origins = hpp_collect_origins(&meta, plugin_code);
    let (prelude, epilogue) = HPP_ADAPTER_JS
        .split_once(HPP_ADAPTER_MARKER)
        .unwrap_or((HPP_ADAPTER_JS, ""));
    let code = format!(
        "{prelude}\n{}\n{HPP_ADAPTER_MARKER}{epilogue}",
        transform_hpp_code(plugin_code)
    );
    let pkg = SourcePackage {
        schema_version: CURRENT_SCHEMA_VERSION,
        manifest: SourceManifest {
            schema_version: CURRENT_SCHEMA_VERSION,
            id,
            name,
            version,
            api_version: SUPPORTED_API_VERSION.into(),
            description: sanitize_label(
                meta.description.as_deref().unwrap_or("HPP plugin"),
                "HPP plugin",
                200,
            ),
            author: sanitize_label(meta.author.as_deref().unwrap_or("community"), "community", 80),
            runtime: SourceRuntime { kind: "quickjs".into(), entry: "inline".into() },
            network: SourceNetwork {
                origins,
                media_origins: vec![],
                publish_origins: vec![],
                mode: None,
            },
            capabilities: SourceCapabilities {
                home: true,
                search: true,
                catalog: CatalogCapabilities {
                    categories: true,
                    topics: Some(true),
                    tags: false,
                    rankings: false,
                    authors: false,
                },
                detail: DetailCapabilities { episodes: true, related: false, comments: false },
                playback: PlaybackCapabilities {
                    hls: true,
                    mp4: true,
                    flv: true,
                    subtitles: false,
                    qualities: false,
                    danmaku: false,
                },
                posts: false,
                account: false,
                lines: false,
            },
            media: None,
            catalog: None,
            links: None,
            account: None,
        },
        code,
        update_urls: vec![site.api.trim().to_string()],
        signature: None,
        code_sha256: Default::default(),
    };
    validate_package(&pkg)?;
    Ok(pkg)
}


// ---- Live channel connectivity probe (测活清理) ----
//
// A txt/m3u playlist can carry tens of thousands of channels, most of them
// dead. Probing keeps only lines that actually answer with a playable
// payload; channels whose every line fails are dropped entirely.

#[derive(Debug, Clone, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LiveProbeStats {
    pub name: String,
    pub total_channels: usize,
    pub kept_channels: usize,
    pub removed_channels: usize,
    pub total_urls: usize,
    pub kept_urls: usize,
    pub tested_urls: usize,
    pub cancelled: bool,
}

const LIVE_PROBE_CONCURRENCY: usize = 48;
const LIVE_PROBE_PER_HOST: usize = 6;
const LIVE_PROBE_TIMEOUT_SECS: u64 = 5;

fn parse_normalized_channels(normalized: &str) -> Vec<(String, String, Vec<String>)> {
    let mut out = Vec::new();
    let mut group = "直播".to_string();
    for line in normalized.lines() {
        if let Some(g) = line.strip_suffix(",#genre#") {
            if !g.trim().is_empty() {
                group = g.trim().to_string();
            }
        } else if let Some((name, rest)) = line.split_once(',') {
            let urls: Vec<String> = rest
                .split('#')
                .map(str::trim)
                .filter(|u| !u.is_empty())
                .map(str::to_string)
                .collect();
            if !name.trim().is_empty() && !urls.is_empty() {
                out.push((group.clone(), name.trim().to_string(), urls));
            }
        }
    }
    out
}

/// Pure filter: keep lines whose probe verdict is not `Some(false)`.
/// Untested lines (`None`, e.g. after cancel) are retained so a cancelled
/// run never throws away channels it never got to check.
fn filter_channels_by_verdict(
    channels: &[(String, String, Vec<String>)],
    verdict: &HashMap<String, bool>,
) -> (String, usize, usize) {
    let mut out = String::new();
    let mut last_group = String::new();
    let mut kept_channels = 0usize;
    let mut kept_urls = 0usize;
    for (group, name, urls) in channels {
        let kept: Vec<&String> = urls
            .iter()
            .filter(|u| verdict.get(*u).copied() != Some(false))
            .collect();
        if kept.is_empty() {
            continue;
        }
        if last_group != *group {
            out.push_str(group);
            out.push_str(",#genre#\n");
            last_group = group.clone();
        }
        out.push_str(name);
        if kept.iter().any(|u| !verdict.contains_key(*u)) {
            out.push_str("〔未测〕");
        }
        out.push(',');
        out.push_str(
            &kept
                .iter()
                .map(|u| u.as_str())
                .collect::<Vec<_>>()
                .join("#"),
        );
        out.push('\n');
        kept_channels += 1;
        kept_urls += kept.len();
    }
    (out, kept_channels, kept_urls)
}

async fn probe_live_url(url: &str) -> bool {
    let mut headers = HashMap::new();
    headers.insert("Accept".into(), "*/*".into());
    headers.insert("Range".into(), "bytes=0-32767".into());
    let resp = host_http_request(
        "GET",
        url,
        &headers,
        None,
        None,
        128 * 1024,
        LIVE_PROBE_TIMEOUT_SECS,
    )
    .await;
    let Ok(r) = resp else { return false };
    let status = r.get("status").and_then(Value::as_u64).unwrap_or(0);
    if !(200..300).contains(&status) {
        return false;
    }
    let text = r.get("text").and_then(Value::as_str).unwrap_or("");
    let ctype = r
        .get("headers")
        .and_then(Value::as_object)
        .and_then(|h| {
            h.iter()
                .find(|(k, _)| k.eq_ignore_ascii_case("content-type"))
                .and_then(|(_, v)| v.as_str())
        })
        .unwrap_or("")
        .to_ascii_lowercase();
    let lower_url = url.to_ascii_lowercase();
    if lower_url.contains(".m3u8") || ctype.contains("mpegurl") {
        return text.contains("#EXTM3U");
    }
    if ctype.starts_with("video/") || ctype.starts_with("audio/") || ctype.contains("octet-stream") {
        return true;
    }
    let t = text.trim_start();
    if t.is_empty() {
        return false;
    }
    // HTML error/landing pages are not playable streams.
    let head: String = t.chars().take(64).collect::<String>().to_ascii_lowercase();
    !(head.starts_with("<!doctype") || head.starts_with("<html"))
}

/// Probe every unique URL in a playlist and return the cleaned playlist
/// (normalized txt, only reachable lines) plus statistics.
/// `progress(tested, total, kept_so_far)` fires as results land.
/// Cancelling keeps untested lines instead of discarding them.
pub(crate) async fn probe_filter_live_playlist(
    name: &str,
    raw: &str,
    cancel: std::sync::Arc<std::sync::atomic::AtomicBool>,
    progress: impl Fn(usize, usize, usize) + Send + Sync + 'static,
) -> (String, LiveProbeStats) {
    use std::sync::atomic::Ordering;
    let normalized = normalize_live_playlist(raw);
    let channels = parse_normalized_channels(&normalized);
    let mut unique: Vec<String> = Vec::new();
    let mut seen: HashSet<String> = HashSet::new();
    for (_, _, urls) in &channels {
        for u in urls {
            if seen.insert(u.clone()) {
                unique.push(u.clone());
            }
        }
    }
    let total_urls = unique.len();
    progress(0, total_urls, 0);

    let global = std::sync::Arc::new(tokio::sync::Semaphore::new(LIVE_PROBE_CONCURRENCY));
    let host_sems: std::sync::Arc<std::sync::Mutex<HashMap<String, std::sync::Arc<tokio::sync::Semaphore>>>> =
        std::sync::Arc::new(std::sync::Mutex::new(HashMap::new()));
    let mut join_set = tokio::task::JoinSet::new();
    for url in unique {
        let global = global.clone();
        let host_sems = host_sems.clone();
        let cancel = cancel.clone();
        join_set.spawn(async move {
            if cancel.load(Ordering::Relaxed) {
                return (url, None);
            }
            let host = Url::parse(&url)
                .ok()
                .and_then(|u| u.host_str().map(str::to_string))
                .unwrap_or_default();
            let host_sem = {
                let mut g = host_sems.lock().unwrap_or_else(|e| e.into_inner());
                g.entry(host)
                    .or_insert_with(|| {
                        std::sync::Arc::new(tokio::sync::Semaphore::new(LIVE_PROBE_PER_HOST))
                    })
                    .clone()
            };
            let _g = global.acquire_owned().await.ok();
            if cancel.load(Ordering::Relaxed) {
                return (url, None);
            }
            let _h = host_sem.acquire_owned().await.ok();
            if cancel.load(Ordering::Relaxed) {
                return (url, None);
            }
            let ok = probe_live_url(&url).await;
            (url, Some(ok))
        });
    }

    let mut verdict: HashMap<String, bool> = HashMap::new();
    let mut tested = 0usize;
    let mut kept_so_far = 0usize;
    while let Some(res) = join_set.join_next().await {
        if let Ok((url, Some(ok))) = res {
            tested += 1;
            if ok {
                kept_so_far += 1;
            }
            verdict.insert(url, ok);
            if tested % 16 == 0 || tested == total_urls {
                progress(tested, total_urls, kept_so_far);
            }
        }
    }
    progress(tested, total_urls, kept_so_far);
    let cancelled = cancel.load(Ordering::Relaxed) && tested < total_urls;
    let (body, kept_channels, kept_urls) = filter_channels_by_verdict(&channels, &verdict);
    let cleaned = format!(
        "#hgprobe {{\"kept\":{kept_channels},\"total\":{},\"cancelled\":{cancelled}}}\n{body}",
        channels.len()
    );
    let stats = LiveProbeStats {
        name: name.to_string(),
        total_channels: channels.len(),
        kept_channels,
        removed_channels: channels.len().saturating_sub(kept_channels),
        total_urls,
        kept_urls,
        tested_urls: tested,
        cancelled,
    };
    (cleaned, stats)
}


/// Merge several live playlists into one aggregated playlist.
/// Groups are prefixed with the source name (`源名 · 分组`) so the menu
/// stays multi-level and clear: source/group -> channel -> lines.
/// Same group+channel across parts merges line URLs (deduped, m3u8 first).
pub(crate) fn merge_live_playlists(parts: &[(String, String)]) -> String {
    let mut order: Vec<(String, String)> = Vec::new();
    let mut merged: HashMap<(String, String), Vec<String>> = HashMap::new();
    for (source_name, raw) in parts {
        let normalized = normalize_live_playlist(raw);
        for (group, name, urls) in parse_normalized_channels(&normalized) {
            let label: String = format!("{} · {}", source_name.trim(), group)
                .chars()
                .filter(|&c| c != '<' && c != '>' && c != ',')
                .take(64)
                .collect();
            let label = label.trim().to_string();
            let key = (label, name);
            let entry = merged.entry(key.clone()).or_insert_with(|| {
                order.push(key);
                Vec::new()
            });
            for u in urls {
                if !entry.contains(&u) && entry.len() < 64 {
                    entry.push(u);
                }
            }
        }
    }
    let mut out = String::new();
    let mut last_group = String::new();
    // Group-contiguous output: sort keys by first-seen group order, stable.
    let mut group_order: Vec<String> = Vec::new();
    for (g, _) in &order {
        if !group_order.contains(g) {
            group_order.push(g.clone());
        }
    }
    for group in &group_order {
        for key in order.iter().filter(|(g, _)| g == group) {
            let urls = &merged[key];
            if urls.is_empty() {
                continue;
            }
            if last_group != *group {
                out.push_str(group);
                out.push_str(",#genre#\n");
                last_group = group.clone();
            }
            let mut sorted = urls.clone();
            sorted.sort_by_key(|u| {
                if u.to_ascii_lowercase().contains(".m3u8") {
                    0
                } else {
                    1
                }
            });
            out.push_str(&key.1);
            out.push(',');
            out.push_str(&sorted.join("#"));
            out.push('\n');
        }
    }
    out
}

/// Take a staged embedded playlist out of the preview map (for probing).
pub(crate) fn take_embedded_playlist(id: &str) -> Option<String> {
    embedded_playlists()
        .lock()
        .ok()
        .and_then(|mut g| g.remove(id))
}

pub(crate) fn put_embedded_playlist(id: &str, text: String) {
    if let Ok(mut g) = embedded_playlists().lock() {
        g.insert(id.to_string(), text);
    }
}

pub(crate) enum LiveCodePlaylist {
    Embedded(String),
    Url(String),
}

fn extract_js_string(code: &str, marker: &str) -> Option<String> {
    let start = code.find(marker)? + marker.len();
    let rest = code[start..].trim_start();
    let mut chars = rest.char_indices();
    if chars.next()?.1 != '"' {
        return None;
    }
    let mut escaped = false;
    for (i, c) in chars {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c == '"' {
            return serde_json::from_str(&rest[..=i]).ok();
        }
    }
    None
}

/// Recover the playlist embedded in (or referenced by) an installed live
/// source package, so it can be re-probed and rebuilt cleaned.
pub(crate) fn extract_live_playlist_from_code(code: &str) -> Option<LiveCodePlaylist> {
    if let Some(gz_b64) = extract_js_string(code, "let EMBEDDED_GZ =") {
        if !gz_b64.is_empty() {
            let gz = B64_STD.decode(gz_b64).ok()?;
            let mut text = String::new();
            use std::io::Read as _;
            flate2::read::GzDecoder::new(&gz[..])
                .read_to_string(&mut text)
                .ok()?;
            if !text.is_empty() {
                return Some(LiveCodePlaylist::Embedded(text));
            }
        }
    }
    let url = extract_js_string(code, "const LIVE_URL =")?;
    if url.starts_with("http://") || url.starts_with("https://") {
        return Some(LiveCodePlaylist::Url(url));
    }
    None
}

/// Rebuild a live package from a cleaned playlist, keeping id and name.
pub(crate) fn build_cleaned_live_package(
    id: &str,
    name: &str,
    cleaned: &str,
) -> Result<SourcePackage, String> {
    let site = SubscriptionSiteInput {
        id: Some(id.to_string()),
        name: name.to_string(),
        api: "local://live-playlist.txt".into(),
        kind: Some("live-embedded".into()),
        probe_live: false, aggregate_live: false,
    };
    build_live_package(&site, "", Some(cleaned))
}

/// Fetch a live playlist URL's text (for probing before import).
pub(crate) async fn fetch_live_playlist_text(url: &str) -> Result<String, String> {
    let mut headers = HashMap::new();
    headers.insert("Accept".into(), "text/plain,*/*".into());
    let resp = host_http_request("GET", url, &headers, None, None, 24 * 1024 * 1024, 30).await?;
    let status = resp.get("status").and_then(Value::as_u64).unwrap_or(0);
    if !(200..300).contains(&status) {
        return Err(format!("HTTP {status}"));
    }
    Ok(resp
        .get("text")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::runtime::invoke_source;
    use crate::source::store::SourceStore;
    use serde_json::json;
    use std::sync::Arc;

    #[test]
    fn live_probe_filter_keeps_reachable_and_untested_drops_dead() {
        let raw = "央视,#genre#\nCCTV1,http://a.example.com/1.m3u8#http://dead.example.com/1.m3u8\nCCTV2,http://dead.example.com/2.m3u8\n卫视,#genre#\n湖南卫视,http://b.example.com/hn.m3u8\n";
        let normalized = normalize_live_playlist(raw);
        let channels = parse_normalized_channels(&normalized);
        assert_eq!(channels.len(), 3);
        let mut verdict = HashMap::new();
        verdict.insert("http://a.example.com/1.m3u8".to_string(), true);
        verdict.insert("http://dead.example.com/1.m3u8".to_string(), false);
        verdict.insert("http://dead.example.com/2.m3u8".to_string(), false);
        // 湖南卫视 untested (cancelled run) must be retained.
        let (cleaned, kept_channels, kept_urls) = filter_channels_by_verdict(&channels, &verdict);
        assert_eq!(kept_channels, 2);
        assert_eq!(kept_urls, 2);
        assert!(cleaned.contains("CCTV1,http://a.example.com/1.m3u8"));
        assert!(!cleaned.contains("CCTV2"));
        assert!(!cleaned.contains("dead.example.com"));
        assert!(cleaned.contains("湖南卫视〔未测〕,http://b.example.com/hn.m3u8"));
    }

    #[test]
    fn live_package_playlist_extract_roundtrip() {
        let pkg = build_cleaned_live_package(
            "live.embedded.test",
            "本地直播列表",
            "央视,#genre#\nCCTV1,http://a.example.com/1.m3u8\n",
        )
        .expect("cleaned package builds");
        match extract_live_playlist_from_code(&pkg.code) {
            Some(LiveCodePlaylist::Embedded(text)) => {
                assert!(text.contains("CCTV1,http://a.example.com/1.m3u8"));
            }
            _ => panic!("embedded playlist should extract"),
        }
    }

    #[test]
    fn merge_live_playlists_prefixes_groups_and_merges_lines() {
        let a = "央视,#genre#\nCCTV1,http://a.example.com/1.m3u8\n".to_string();
        let b = "央视,#genre#\nCCTV1,http://b.example.com/1.m3u8#http://a.example.com/1.m3u8\nCCTV2,http://b.example.com/2.m3u8\n".to_string();
        let merged = merge_live_playlists(&[("源甲".into(), a), ("源乙".into(), b)]);
        assert!(merged.contains("源甲 · 央视,#genre#"));
        assert!(merged.contains("源乙 · 央视,#genre#"));
        assert!(merged.contains("CCTV2,http://b.example.com/2.m3u8"));
        // Same channel under different source groups stays separate listings.
        assert_eq!(merged.matches("CCTV1,").count(), 2);
    }

    fn encode_base58(input: &[u8]) -> String {
        let mut zeros = 0usize;
        for &b in input {
            if b == 0 {
                zeros += 1;
            } else {
                break;
            }
        }
        let mut digits: Vec<u8> = Vec::new();
        for &byte in &input[zeros..] {
            let mut carry = byte as u32;
            for d in digits.iter_mut() {
                carry += (*d as u32) << 8;
                *d = (carry % 58) as u8;
                carry /= 58;
            }
            while carry > 0 {
                digits.push((carry % 58) as u8);
                carry /= 58;
            }
        }
        let mut out = String::with_capacity(zeros + digits.len());
        for _ in 0..zeros {
            out.push('1');
        }
        for &d in digits.iter().rev() {
            out.push(BASE58_ALPHABET[d as usize] as char);
        }
        out
    }

    #[test]
    fn decodes_base58_api_site_subscription_and_filters_unsafe_entries() {
        let payload = json!({
            "cache_time": 7200,
            "api_site": {
                "alpha": { "name": "<b>示例影视</b>", "api": "https://vod-a.example.com/api.php/provide/vod/" },
                "alpha_dup": { "name": "重复站点", "api": "https://vod-a.example.com/api.php/provide/vod" },
                "alpha_alt": { "name": "同域备用", "api": "https://vod-a.example.com/alt/provide/vod" },
                "insecure": { "name": "明文站", "api": "http://plain.example.com/api.php/provide/vod" },
                "private": { "name": "内网站", "api": "https://127.0.0.1/api.php/provide/vod" }
            }
        })
        .to_string();
        let b58 = encode_base58(payload.as_bytes());
        assert_eq!(decode_base58(&b58).unwrap(), payload.as_bytes());

        let mut installed = HashSet::new();
        installed.insert("maccms.vod-a.example.com".to_string());
        let preview = parse_subscription(&b58, &installed)
            .expect("valid subscription")
            .expect("detected as subscription");

        assert_eq!(preview.format, "api_site");
        assert_eq!(preview.items.len(), 3);
        assert_eq!(preview.skipped_http_count, 0);
        assert_eq!(preview.skipped_unsupported_count, 1);

        let ids: HashSet<_> = preview.items.iter().map(|i| i.id.as_str()).collect();
        assert_eq!(ids.len(), 3, "same-host distinct paths must get unique IDs");
        assert!(preview.items.iter().all(|i| !i.name.contains('<') && !i.name.contains('>')));
        assert!(preview.items.iter().any(|i| i.installed));
    }

    #[test]
    fn parses_tvbox_type1_and_rejects_jar_only_config() {
        let jar_only = json!({
            "spider": "https://cdn.testcdn.com/spider.jar",
            "sites": [
                { "key": "s1", "name": "JAR站", "type": 3, "api": "csp_Example" }
            ]
        })
        .to_string();
        let err = parse_subscription(&jar_only, &HashSet::new()).unwrap_err();
        assert_eq!(err, "error.subscriptionTvboxJarOnly");

        // Real-world TVBox configs often carry a `//` banner comment, block comments and
        // trailing commas; URLs inside strings must survive comment stripping.
        let mixed = r#"//以下全部来自网络，仅供学习使用
        {
            "spider": "https://cdn.testcdn.com/spider.jar;md5;abc",
            /* lives */ "lives": [
                { "name": "直播", "url": "https://live.example.com/list.txt", "type": 0 },
            ],
            "sites": [
                { "key": "jar", "name": "JAR站", "type": 3, "api": "csp_Example" },
                { "key": "cms", "name": "采集站", "type": 1, "api": "https://cms.example.com/api.php/provide/vod" },
                { "key": "xml", "name": "XML站", "type": 0, "api": "https://xml.example.com/api/xml.php" },
            ],
        }"#;
        let preview = parse_subscription(mixed, &HashSet::new())
            .unwrap()
            .expect("detected tvbox_maccms");
        assert_eq!(preview.format, "tvbox_maccms");
        assert_eq!(preview.items.len(), 3);
        assert_eq!(preview.skipped_unsupported_count, 1);
        assert!(preview.items.iter().any(|i| i.origin == "https://cms.example.com"));
        assert!(preview.items.iter().any(|i| i.kind == "maccms-xml"));
        assert!(preview.items.iter().any(|i| i.kind == "live-url"));
    }

    #[test]
    fn single_source_package_is_not_misclassified_as_subscription() {
        let pkg_json = json!({
            "schemaVersion": 1,
            "manifest": { "id": "com.example.src" },
            "code": "module.exports = {};"
        })
        .to_string();
        assert!(parse_subscription(&pkg_json, &HashSet::new()).unwrap().is_none());
        assert!(parse_subscription("hghubx-src://abc123", &HashSet::new()).unwrap().is_none());
    }

    #[tokio::test]
    async fn hpp_plugin_list_parses_relative_urls_and_adapter_maps_contract() {
        // HGhub HPP manifest: no schemaVersion, plugin urls relative to the
        // manifest URL (the reported missing-field failure).
        let manifest = json!({
            "name": "插件集",
            "description": "HPP 1.0 单文件源合集",
            "plugins": [
                { "id": "demo", "name": "演示源", "version": "1.0.1", "url": "plugins/demo.js", "description": "演示" },
                { "id": "sub", "name": "子列表源", "version": "1.0.0", "url": "../plugins/sub.js", "description": "" },
                { "id": "bad", "name": "坏条目", "version": "1.0.0", "url": "", "description": "" }
            ]
        })
        .to_string();
        let preview = parse_subscription_with_base(
            &manifest,
            &HashSet::new(),
            Some("https://raw.example.com/repo/main/subs/vod.json"),
        )
        .unwrap()
        .expect("detected hpp_plugins");
        assert_eq!(preview.format, "hpp_plugins");
        assert_eq!(preview.items.len(), 2);
        assert_eq!(preview.skipped_unsupported_count, 1);
        assert_eq!(preview.items[0].id, "hpp.demo");
        assert_eq!(preview.items[0].kind, "hpp-plugin");
        assert_eq!(preview.items[0].api, "https://raw.example.com/repo/main/subs/plugins/demo.js");
        assert_eq!(preview.items[1].api, "https://raw.example.com/repo/main/plugins/sub.js");
        // Without a base URL relative entries cannot resolve.
        let no_base = parse_subscription(&manifest, &HashSet::new());
        assert!(no_base.is_err());

        let plugin_code = r#"
export const meta = {
  id: 'demo', name: '演示源', version: '1.0.1', protocol: 1,
  description: '演示 HPP 源', author: 'community', kind: 'source',
  linkDomains: ['example.com', 'www.example.com'],
  defaultHeaders: { Referer: 'https://example.com/' },
};
export default function (hg) {
  return {
    home: { async getSections() {
      const res = await hg.http.fetch({ url: 'https://example.com/list', responseType: 'text' });
      const doc = hg.html.parse(res.data);
      const items = doc.select('.card').map((el) => {
        const a = el.first('a');
        return { id: a.attr('href'), title: a.text(), cover: 'https://example.com/c.jpg' };
      });
      return { items: [{ id: 'latest', layout: 'grid', items }], next: null };
    } },
    catalog: {
      async getCategories() { return [{ id: 'movie', label: '电影' }]; },
      async list() { return { items: [{ id: '/v/abc', title: 'Film A' }], next: null }; },
    },
    search: { async search(params) { return { items: [{ id: '/v/abc', title: 'Film A ' + params.query }], next: null }; } },
    media: {
      async getDetail(params) {
        return { id: params.id, title: 'Film A', playlists: [{ id: 'main', episodes: [
          { id: params.id + '/1', index: 1, label: '1' },
          { id: params.id + '/2', index: 2, label: '2' },
        ] }] };
      },
      async resolvePlayback() {
        const md5 = hg.codec.hexEncode(hg.crypto.digest('md5', 'x'));
        return { streams: [{ url: 'https://cdn.testcdn.com/' + md5 + '.m3u8', kind: 'media', format: 'hls', headers: { Referer: 'https://example.com/' } }] };
      },
    },
  };
}
"#;
        let site = SubscriptionSiteInput {
            id: Some(preview.items[0].id.clone()),
            name: preview.items[0].name.clone(),
            api: preview.items[0].api.clone(),
            kind: Some("hpp-plugin".into()),
            probe_live: false,
            aggregate_live: false,
        };
        let pkg = build_hpp_package(&site, plugin_code).expect("valid hpp package");
        assert_eq!(pkg.manifest.id, "hpp.demo");
        assert_eq!(pkg.manifest.version, "1.0.1");
        assert!(pkg.manifest.network.origins.contains(&"https://example.com".to_string()));
        assert!(pkg.manifest.network.origins.contains(&"https://cdn.testcdn.com".to_string()));

        let store = Arc::new(SourceStore::new());
        let init_res = invoke_source(store.clone(), pkg.clone(), "init", json!({}), Some(6))
            .await
            .expect("hpp init succeeds in QuickJS");
        assert_eq!(init_res["ok"], json!(true));

        let mut test_pkg = pkg;
        test_pkg.code = format!(
            "const __realHost = host; {{ const host = Object.assign({{}}, __realHost, {{ fetchAsync: async () => ({{ ok: true, status: 200, url: 'https://example.com/list', headers: {{}}, text: '<div class=\"card\"><a href=\"/v/abc\">Film A</a></div>' }}) }});\n{}\n}}",
            test_pkg.code
        );
        let home_res = invoke_source(store.clone(), test_pkg.clone(), "home", json!({ "page": 1, "size": 20 }), Some(6))
            .await
            .expect("hpp home maps sections");
        assert_eq!(home_res["items"][0]["title"], json!("Film A"));
        let video_id = home_res["items"][0]["id"].clone();
        assert!(video_id.as_u64().is_some_and(|n| n > 0));

        let detail_res = invoke_source(store.clone(), test_pkg.clone(), "detail", json!({ "id": video_id }), Some(6))
            .await
            .expect("hpp detail maps playlists");
        assert_eq!(detail_res["episodes"].as_array().map(|a| a.len()), Some(2));

        let play_res = invoke_source(store.clone(), test_pkg.clone(), "playback", json!({ "id": video_id, "ep": 2 }), Some(6))
            .await
            .expect("hpp playback maps streams");
        assert!(play_res["video_url"].as_str().is_some_and(|u| u.ends_with(".m3u8")));
        assert_eq!(play_res["headers"]["Referer"], json!("https://example.com/"));
    }

    #[tokio::test]
    async fn maccms_adapter_executes_in_quickjs_and_maps_contract() {
        let site = SubscriptionSiteInput {
            id: None,
            name: "测试采集站".into(),
            api: "https://cms.example.com/api.php/provide/vod".into(), kind: None, probe_live: false, aggregate_live: false,
        };
        let pkg = build_maccms_package(&site, None).expect("valid maccms package");
        assert!(pkg.manifest.capabilities.home);
        assert!(pkg.manifest.capabilities.search);
        assert!(pkg.manifest.capabilities.catalog.categories);
        assert_eq!(pkg.manifest.capabilities.catalog.topics, Some(false));
        assert!(pkg.manifest.capabilities.detail.episodes);
        assert!(pkg.manifest.capabilities.playback.hls);
        assert!(!pkg.manifest.capabilities.account);
        assert_eq!(pkg.manifest.network.origins, vec!["https://cms.example.com"]);

        // Two-level MacCMS tree should select leaf categories rather than empty parent buckets.
        let extracted = extract_maccms_channels(&[
            json!({ "type_id": 1, "type_pid": 0, "type_name": "电影" }),
            json!({ "type_id": 2, "type_pid": 0, "type_name": "连续剧" }),
            json!({ "type_id": 6, "type_pid": 1, "type_name": "动作片" }),
            json!({ "type_id": 7, "type_pid": 1, "type_name": "喜剧片" }),
        ])
        .expect("leaf channels extracted");
        let extracted_ids: Vec<&str> = extracted.channels.iter().map(|c| c.id.as_str()).collect();
        assert_eq!(extracted_ids, vec!["2", "6", "7"]);

        let store = Arc::new(SourceStore::new());
        let init_res = invoke_source(store.clone(), pkg.clone(), "init", json!({}), Some(6))
            .await
            .expect("init succeeds in QuickJS");
        assert_eq!(init_res["ok"], json!(true));

        // Verify episode scoring (prefer m3u8 over share page), card normalization, and ep_cache hit
        // by wrapping the real adapter code with an offline mock `host.fetch` inside QuickJS.
        let mock_resp = json!({
            "page": "1",
            "pagecount": 3,
            "limit": "20",
            "total": 45,
            "class": [
                { "type_id": 1, "type_name": "电影" },
                { "type_id": 2, "type_name": "连续剧" }
            ],
            "list": [{
                "vod_id": 8801,
                "vod_name": "星际漫游",
                "type_id": 2,
                "type_name": "连续剧",
                "vod_pic": "//img.example.com/p/8801.jpg",
                "vod_remarks": "更新至02集",
                "vod_year": "2026",
                "vod_area": "大陆",
                "vod_class": "科幻,冒险",
                "vod_score": "8.7",
                "vod_hits": 1234,
                "vod_up": 56,
                "vod_actor": "张三,李四",
                "vod_content": "<p>一段<b>太空</b>旅程</p>",
                "vod_play_from": "shareyun$$$hkm3u8",
                "vod_play_url": "第1集$https://share.example.com/play/1#第2集$https://share.example.com/play/2$$$第1集$https://cdn.testcdn.com/ep1.m3u8#第2集$https://cdn.testcdn.com/ep2.m3u8"
            }]
        })
        .to_string();
        let mock_lit = serde_json::to_string(&mock_resp).unwrap();
        let mut test_pkg = pkg;
        test_pkg.code = format!(
            "const __realHost = host; {{ const host = Object.assign({{}}, __realHost, {{ fetch() {{ return {{ ok: true, status: 200, text: {mock_lit} }}; }} }});\n{}\n}}",
            test_pkg.code
        );

        let home_res = invoke_source(store.clone(), test_pkg.clone(), "home", json!({ "page": 1, "size": 20 }), Some(6))
            .await
            .expect("home maps MacCMS list");
        assert_eq!(home_res["items"][0]["id"], json!(8801));
        assert_eq!(home_res["items"][0]["cover"], json!("https://img.example.com/p/8801.jpg"));
        assert_eq!(home_res["items"][0]["episode_count"], json!(2));
        assert_eq!(home_res["pagination"]["pages"], json!(3));

        let topics_res = invoke_source(store.clone(), test_pkg.clone(), "topics", json!({}), Some(6))
            .await
            .expect("topics maps class list");
        assert_eq!(topics_res["items"].as_array().unwrap().len(), 2);
        assert_eq!(topics_res["items"][0]["slug"], json!("1"));

        let detail_res = invoke_source(store.clone(), test_pkg.clone(), "detail", json!({ "id": 8801 }), Some(6))
            .await
            .expect("detail prefers m3u8 group");
        assert_eq!(detail_res["description"], json!("一段 太空 旅程"));
        assert_eq!(detail_res["video_url"], json!("https://cdn.testcdn.com/ep1.m3u8"));
        assert_eq!(detail_res["episodes"].as_array().unwrap().len(), 2);

        let play_res = invoke_source(store.clone(), test_pkg, "playback", json!({ "id": 8801, "ep": 2 }), Some(6))
            .await
            .expect("playback resolves episode 2");
        assert_eq!(play_res["video_url"], json!("https://cdn.testcdn.com/ep2.m3u8"));
    }

    #[tokio::test]
    async fn large_embedded_playlist_compresses_and_scans_in_quickjs() {
        // ~10 MB txt like the reported file: many channels, duplicate lines,
        // non-http entries that must be stripped during normalization.
        let mut raw = String::with_capacity(11 * 1024 * 1024);
        // 52 groups like the reported deduped file: catalog.channels must not cap at 24.
        for i in 0..30_000usize {
            if i % 577 == 0 {
                raw.push_str(&format!("分组{},#genre#\n", i / 577));
            }
            raw.push_str(&format!(
                "频道{i},http://cdn{i}.example.com/live/{i}/index.m3u8#http://cdn{i}.example.com/live/{i}/index.m3u8#rtp://239.0.0.1:8008#https://backup.example.com/{i}.m3u8\n"
            ));
        }
        raw.push_str("分组0,#genre#\n频道0,http://cdn0.example.com/live/0/index.m3u8#https://backup.example.com/0.m3u8\n");
        assert!(raw.len() > 2 * 1024 * 1024, "raw {} must exceed old 2MB cap", raw.len());

        let normalized = normalize_live_playlist(&raw);
        assert!(!normalized.contains("rtp://"));
        assert_eq!(normalized.matches("频道0,").count(), 1, "duplicate channel deduped");

        let site = SubscriptionSiteInput {
            id: Some("live.embedded.test".into()),
            name: "本地直播列表".into(),
            api: "local://live-playlist.txt".into(),
            kind: Some("live-embedded".into()), probe_live: false, aggregate_live: false,
        };
        let pkg = build_live_package(&site, "", Some(&raw)).expect("large playlist builds");
        assert!(
            pkg.code.len() < raw.len() / 2,
            "compressed code {} vs raw {}",
            pkg.code.len(),
            raw.len()
        );
        validate_package(&pkg).expect("within raised code cap");
        assert_eq!(
            pkg.manifest.catalog.as_ref().map(|c| c.channels.len()),
            Some(52),
            "all playlist groups become catalog channels"
        );

        let store = Arc::new(SourceStore::new());
        let home = invoke_source(store.clone(), pkg.clone(), "home", json!({"page": 2, "size": 5}), Some(12))
            .await
            .expect("home scans");
        assert_eq!(home["pagination"]["total"], json!(30_000));
        assert_eq!(home["items"][0]["title"], json!("频道5"));
        assert_eq!(home["items"][0]["episode_count"], json!(2));

        let search = invoke_source(store.clone(), pkg.clone(), "search", json!({"q": "频道29999", "page": 1, "size": 5}), Some(12))
            .await
            .expect("search scans");
        assert_eq!(search["pagination"]["total"], json!(1));

        let play = invoke_source(store, pkg, "playback", json!({"id": 30_000, "ep": 2}), Some(12))
            .await
            .expect("playback scans");
        assert_eq!(play["video_url"], json!("https://backup.example.com/29999.m3u8"));
    }

    #[test]
    fn live_url_adapter_requests_large_response_budget() {
        let site = SubscriptionSiteInput {
            id: None,
            name: "live.txt".into(),
            api: "https://example.com/live.txt".into(),
            kind: Some("live-url".into()), probe_live: false, aggregate_live: false,
        };
        let pkg = build_maccms_package(&site, None).expect("live url package");
        assert!(pkg.code.contains("maxResponseBytes:25165824"));
    }

    #[test]
    fn short_probe_error_prioritizes_redirect_whitelist_and_loop_errors() {
        assert_eq!(
            short_probe_error("NET_REDIRECT_CROSS_ORIGIN:dns.timeout.example", false),
            "source.crossOriginRedirect"
        );
        assert_eq!(
            short_probe_error("NET_REDIRECT_CROSS_ORIGIN:cdn.example", true),
            "source.probeStreamCrossOrigin"
        );
        assert_eq!(
            short_probe_error("NET_REDIRECT_LIMIT", false),
            "source.unreachable"
        );
        assert_eq!(
            short_probe_error("NET_REDIRECT_LIMIT", true),
            "source.streamUnreachable"
        );
        assert_eq!(
            short_probe_error("SRC_PARSE_BODY_LIMIT:1024", false),
            "source.responseTooLarge"
        );
        assert_eq!(
            short_probe_error("SRC_PARSE_BODY_LIMIT:256", true),
            "source.streamTooLarge"
        );
        assert_eq!(short_probe_error("NET_TIMEOUT", false), "source.timeout");
        assert_eq!(short_probe_error("NET_DNS_FAILED", false), "source.dnsFailed");
    }
}
