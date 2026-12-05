#![cfg(not(verus_keep_ghost))]

use serde_json::Value;
use std::fmt::Write;

// Field insertion order of the original human-facing summary. Archive keys
// follow Python's sort_keys=True and use its compact separators with spaces.
const DISPLAY_ORDER: &[&str] = &[
    "scope",
    "scenario",
    "budget",
    "candidates",
    "selected",
    "request_cgroup",
    "driver",
    "workers",
    "median_seconds",
    "median_request_seconds",
    "peak_tree_rss_bytes",
    "memory_within_limit",
    "swap_free",
];

fn separate(out: &mut String, index: usize, depth: usize, pretty: bool) {
    if index != 0 {
        out.push(',');
    }
    if pretty {
        out.push('\n');
        out.push_str(&"  ".repeat(depth));
    } else if index != 0 {
        out.push(' ');
    }
}

fn number(out: &mut String, n: &serde_json::Number) {
    if !n.is_f64() {
        write!(out, "{n}").unwrap();
        return;
    }
    let v = n.as_f64().unwrap();
    let mut buffer = ryu::Buffer::new();
    let raw = buffer.format_finite(v);
    if let Some((base, power)) = raw.split_once('e') {
        let exponent: i32 = power.parse().unwrap();
        write!(
            out,
            "{}e{}{:02}",
            base.trim_end_matches(".0"),
            if exponent < 0 { '-' } else { '+' },
            exponent.unsigned_abs()
        )
        .unwrap();
    } else if v != 0.0 && v.abs() < 0.0001 {
        let decimals = raw.trim_start_matches('-').trim_start_matches("0.");
        let significant = decimals.trim_start_matches('0');
        let exponent = decimals.len() - significant.len() + 1;
        let sign = if v.is_sign_negative() { "-" } else { "" };
        write!(out, "{sign}{}", &significant[..1]).unwrap();
        if significant.len() > 1 {
            write!(out, ".{}", &significant[1..]).unwrap();
        }
        write!(out, "e-{exponent:02}").unwrap();
    } else {
        out.push_str(raw);
    }
}

fn value(out: &mut String, item: &Value, depth: usize, pretty: bool) {
    match item {
        Value::Array(values) => {
            out.push('[');
            for (i, item) in values.iter().enumerate() {
                separate(out, i, depth + 1, pretty);
                value(out, item, depth + 1, pretty);
            }
            if pretty && !values.is_empty() {
                separate(out, 0, depth, true);
            }
            out.push(']');
        }
        Value::Object(values) => {
            out.push('{');
            let mut keys: Vec<_> = values.keys().collect();
            if pretty {
                keys.sort_by_key(|k| DISPLAY_ORDER.iter().position(|known| known == k));
            }
            for (i, key) in keys.into_iter().enumerate() {
                separate(out, i, depth + 1, pretty);
                write!(out, "\"{key}\": ").unwrap();
                value(out, &values[key], depth + 1, pretty);
            }
            if pretty && !values.is_empty() {
                separate(out, 0, depth, true);
            }
            out.push('}');
        }
        Value::Number(n) => number(out, n),
        _ => write!(out, "{item}").unwrap(),
    }
}

pub fn render(item: &Value, pretty: bool) -> String {
    let mut out = String::new();
    value(&mut out, item, 0, pretty);
    out.push('\n');
    out
}
