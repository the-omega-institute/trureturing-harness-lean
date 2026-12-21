//! Optional maintenance observations for the Report cache reader.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> ((48 <= b && b <= 57) || (65 <= b && b <= 70) || (97 <= b && b <= 102)),
))]
fn session_hex(b: u8) -> bool {
    (b >= 48 && b <= 57) || (b >= 65 && b <= 70) || (b >= 97 && b <= 102)
}

#[test]
fn session_digits_match_the_ascii_reader() {
    for byte in u8::MIN..=u8::MAX {
        assert_eq!(session_hex(byte), byte.is_ascii_hexdigit());
    }
}

#[cfg(not(verus_keep_ghost))]
use super::report_admission::ReceiptFormat;
#[cfg(not(verus_keep_ghost))]
use serde::ser::{SerializeMap, Serializer};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::env;
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{self, Command, Stdio};

#[cfg(not(verus_keep_ghost))]
const RUN_ID: &str = "TRURETURING_MAINTENANCE_RUN_ID";
#[cfg(not(verus_keep_ghost))]
const INTERRUPTED: &str = concat!(
    r#"{"action":"cache-reader","operation":"cache-reader","status":"interrupted","#,
    r#""outcome":"interrupted","stage":"cache-reader","reason_code":"signal","error_type":null}"#,
);

#[cfg(not(verus_keep_ghost))]
pub(super) struct Maintenance(Option<Session>);

#[cfg(not(verus_keep_ghost))]
struct Session {
    source: String,
    executable: String,
    state: String,
    fields: String,
}

#[cfg(not(verus_keep_ghost))]
impl Maintenance {
    /// Call before starting worker threads. The run ID is inherited by children.
    pub(super) fn start() -> Self {
        Self(Session::begin())
    }

    pub(super) fn interrupted(&mut self) {
        if let Some(session) = self.0.as_mut() {
            session.record(INTERRUPTED.to_owned());
        }
    }

    /// RunWithWriter observes FailureReceipt, but not a successful ensure or
    /// errors from the guarded command itself.
    pub(super) fn failure_receipt(&mut self, receipt: &[u8]) {
        if let Some(session) = self.0.as_mut() {
            if let Some(payload) = receipt.strip_prefix(b"LEAN_CACHE ") {
                if let Ok(fields) = failure_fields(payload) {
                    session.record(fields);
                }
            }
        }
    }

    pub(super) fn finish(self, code: u8) {
        if let Some(session) = self.0 {
            let _ = observe(
                &session.executable,
                &session.source,
                &[
                    "finish",
                    "--state",
                    &session.state,
                    "--exit-code",
                    &code.to_string(),
                    "--fields",
                    &session.fields,
                ],
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Session {
    fn begin() -> Option<Self> {
        let script = env::var("TRURETURING_MAINTENANCE_SCRIPT").ok()?;
        let repository = env::var("TRURETURING_MAINTENANCE_REPOSITORY").ok()?;
        if script.is_empty()
            || repository.is_empty()
            || env::var_os(RUN_ID).is_some_and(|s| !s.is_empty())
        {
            return None;
        }

        let path = Path::new(&repository).join("tools/scripts/maintenance_log.py");
        let source = text(&fs::read(path).ok()?);
        let state = observe(
            "python3",
            &source,
            &[
                "begin",
                "--script",
                &script,
                "--repository",
                &repository,
                "--owner-pid",
                &process::id().to_string(),
            ],
        )?;
        let (id, executable) = resolve(&state)?;
        env::set_var(RUN_ID, id);
        Some(Self {
            source,
            executable,
            state,
            fields: "{}".to_owned(),
        })
    }

    fn record(&mut self, fields: String) {
        // Finish repeats the latest observation even when emit failed.
        self.fields = fields;
        let _ = observe(
            &self.executable,
            &self.source,
            &[
                "emit",
                "--state",
                &self.state,
                "--event",
                "operation_finished",
                "--fields",
                &self.fields,
            ],
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn observe(program: &str, source: &str, args: &[&str]) -> Option<String> {
    let output = Command::new(program)
        .current_dir("/")
        .args(["-B", "-c", source])
        .args(args)
        .stdin(Stdio::piped())
        .output()
        .ok()?;
    output
        .status
        .success()
        .then(|| text(&output.stdout).trim().to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes)).into_owned()
}

#[cfg(not(verus_keep_ghost))]
fn resolve(state: &str) -> Option<(&str, String)> {
    let (id, payload) = state.split_once(':')?;
    if id.len() != 32 || !id.bytes().all(session_hex) {
        return None;
    }
    let payload: Value = serde_json::from_slice(&decode(payload)?).ok()?;
    let interpreter = payload.get("interpreter")?.as_str()?;
    Path::new(interpreter)
        .is_absolute()
        .then(|| (id, interpreter.to_owned()))
}

// Convert.FromBase64String skips space, horizontal tab, CR and LF.
#[cfg(not(verus_keep_ghost))]
fn decode(input: &str) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut bits = 0u8;
    let mut buffer = 0u16;
    let mut padding = 0;
    for b in input.bytes() {
        let value = match b {
            b' ' | b'\t' | b'\r' | b'\n' => continue,
            b'=' if padding < 2 => {
                padding += 1;
                continue;
            }
            _ if padding != 0 => return None,
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return None,
        };
        buffer = (buffer << 6) | u16::from(value);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            bytes.push((buffer >> bits) as u8);
        }
    }
    (bits == padding * 2).then_some(bytes)
}

#[cfg(not(verus_keep_ghost))]
fn failure_fields(payload: &[u8]) -> serde_json::Result<String> {
    let parsed = serde_json::from_slice::<Value>(payload);
    let mut output = Vec::new();
    let mut writer = serde_json::Serializer::with_formatter(&mut output, ReceiptFormat);
    let mut fields = writer.serialize_map(None)?;
    fields.serialize_entry("action", "ensure-cache")?;
    fields.serialize_entry("operation", "ensure-cache")?;
    if let Ok(Value::Object(values)) = &parsed {
        let text = |name: &str| values.get(name).and_then(Value::as_str);
        let method = match text("method") {
            None | Some("none") => "preflight",
            Some(method) => method,
        };
        let degraded = matches!(text("archive_status"), Some("miss" | "rejected" | "failed"));
        let fallback = match (text("project_olean_state"), text("mathlib_olean_state")) {
            _ if !degraded => "none",
            (Some("warm"), Some("warm")) => "warm",
            (Some("cold"), _) | (_, Some("cold")) => "build_required",
            _ => "unknown",
        };
        fields.serialize_entry("status", &text("status"))?;
        fields.serialize_entry("outcome", &text("status"))?;
        fields.serialize_entry("stage", method)?;
        fields.serialize_entry(
            "reason_code",
            if degraded {
                "optional_archive_unsuccessful"
            } else {
                "ensure_failed"
            },
        )?;
        fields.serialize_entry("error_type", "CommandResult")?;
        for name in [
            "method",
            "archive_status",
            "archive_mode",
            "project_olean_state",
            "mathlib_olean_state",
            "stamp_miss",
            "cold_build_consent",
        ] {
            if let Some(value @ (Value::String(_) | Value::Bool(_))) = values.get(name) {
                fields.serialize_entry(name, value)?;
            }
        }
        fields.serialize_entry("degraded", &degraded)?;
        fields.serialize_entry("cache_fallback", fallback)?;
    } else {
        fields.serialize_entry("status", "failed")?;
        fields.serialize_entry("outcome", "failed")?;
        fields.serialize_entry("stage", "result")?;
        fields.serialize_entry("reason_code", "invalid_receipt")?;
        fields.serialize_entry(
            "error_type",
            if parsed.is_err() {
                "JsonException"
            } else {
                "InvalidOperationException"
            },
        )?;
    }
    fields.end()?;
    Ok(String::from_utf8(output).expect("JSON is UTF-8"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    const ID: &str = "0123456789abcdef0123456789ABCDEF";
    const STATE: &str = "0123456789abcdef0123456789ABCDEF:eyJpbnRlcnByZXRlciI6Ii9iaW4vYmFzaCJ9";
    const FAILED: &str = concat!(
        r#"{"action":"ensure-cache","operation":"ensure-cache","status":"busy","outcome":"busy","#,
        r#""stage":"preflight","reason_code":"ensure_failed","error_type":"CommandResult","#,
        r#""method":"none","archive_status":"not_attempted","degraded":false,"cache_fallback":"none"}"#,
    );

    #[test]
    fn state_requires_hex_id_and_absolute_interpreter() {
        assert_eq!(resolve(STATE), Some((ID, "/bin/bash".to_owned())));
        assert_eq!(resolve(&STATE.replace("eyJ", "e \ty\r\nJ")), resolve(STATE));
        assert!(resolve(&STATE[1..]).is_none());
        assert!(resolve(&STATE.replacen('0', "G", 1)).is_none());
        for body in [
            "!",
            "e30=",
            "eyJpbnRlcnByZXRlciI6bnVsbH0=",
            "eyJpbnRlcnByZXRlciI6InB5dGhvbjMifQ==",
        ] {
            assert!(resolve(&format!("{ID}:{body}")).is_none());
        }
        assert_eq!(decode("QQ=="), Some(vec![65]));
        assert_eq!(decode("QUI="), Some(vec![65, 66]));
        for invalid in ["QQ", "QQ=", "QQ===", "QQ==A", "QQ=A", "Q~=="] {
            assert!(decode(invalid).is_none());
        }
    }

    #[test]
    fn failure_projection_keeps_selected_scalar_details_and_wire_order() {
        let payload = br#"{"status":"failed","method":"clonefile","archive_status":"miss","archive_mode":1,
            "mathlib_olean_state":"warm","project_olean_state":"cold","stamp_miss":"a+b","cold_build_consent":true,
            "reason":"not a maintenance field"}"#;
        assert_eq!(
            failure_fields(payload).unwrap(),
            concat!(
                r#"{"action":"ensure-cache","operation":"ensure-cache","status":"failed","outcome":"failed","#,
                r#""stage":"clonefile","reason_code":"optional_archive_unsuccessful","error_type":"CommandResult","#,
                r#""method":"clonefile","archive_status":"miss","project_olean_state":"cold","mathlib_olean_state":"warm","#,
                r#""stamp_miss":"a\u002Bb","cold_build_consent":true,"degraded":true,"cache_fallback":"build_required"}"#,
            )
        );
        for (payload, expected) in [
            (
                r#"{"archive_status":"rejected","mathlib_olean_state":"warm","project_olean_state":"warm"}"#,
                "warm",
            ),
            (r#"{"archive_status":"failed"}"#, "unknown"),
            (r#"{"method":null}"#, "none"),
        ] {
            let fields: Value =
                serde_json::from_str(&failure_fields(payload.as_bytes()).unwrap()).unwrap();
            assert_eq!(fields["cache_fallback"], expected);
            assert_eq!(fields["stage"], "preflight");
            assert!(fields["status"].is_null());
        }
        for (payload, expected) in [("{", "JsonException"), ("[]", "InvalidOperationException")] {
            let fields: Value =
                serde_json::from_str(&failure_fields(payload.as_bytes()).unwrap()).unwrap();
            assert_eq!(fields["reason_code"], "invalid_receipt");
            assert_eq!(fields["error_type"], expected);
        }
    }

    // The run ID belongs to the child process, never the parent test harness.
    fn observer_child(scenario: &str) {
        let mut log = Maintenance::start();
        if matches!(scenario, "normal" | "failure" | "signal") {
            assert_eq!(env::var(RUN_ID).unwrap(), ID);
            assert!(Maintenance::start().0.is_none());
        } else {
            assert!(log.0.is_none());
        }
        log.failure_receipt(b"workspace failure\n");
        if scenario != "normal" {
            log.failure_receipt(
                br#"LEAN_CACHE {"status":"busy","method":"none","archive_status":"not_attempted"}"#,
            );
        }
        if scenario == "signal" {
            log.interrupted();
        }
        log.finish(match scenario {
            "normal" => 0,
            "signal" => 143,
            _ => 2,
        });
        if scenario == "signal" {
            assert_eq!(env::var(RUN_ID).unwrap(), ID);
        }
    }

    #[test]
    fn lifecycle_uses_saved_source_and_last_fields_without_forwarding_observer_errors() {
        const CASE: &str = "REPORT_MAINTENANCE_TEST_CASE";
        if let Ok(scenario) = env::var(CASE) {
            return observer_child(&scenario);
        }
        for scenario in [
            "normal",
            "failure",
            "signal",
            "nested",
            "disabled",
            "bad_begin",
            "missing",
        ] {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path().canonicalize().unwrap();
            let source = root.join("tools/scripts/maintenance_log.py");
            let python = root.join("python3");
            let log = root.join("log");
            fs::create_dir_all(source.parent().unwrap()).unwrap();
            if scenario != "missing" {
                fs::write(
                    &source,
                    r#"
[ "$PWD" = / ] || exit 97
if read -r line; then exit 98; fi
printf '%s|%s' "$TRURETURING_MAINTENANCE_RUN_ID" "$0" >> "$LOG"
printf '|%s' "$@" >> "$LOG"
printf '\n' >> "$LOG"
printf 'hidden diagnostic\n' >&2
if [ "$0" = begin ]; then
    /bin/rm "$SOURCE"
    printf '  %s \n' "$STATE"
    [ "$REPORT_MAINTENANCE_TEST_CASE" != bad_begin ]
    exit $?
fi
exit 17
"#,
                )
                .unwrap();
            }
            fs::write(
                &python,
                r#"#!/bin/sh
[ "$1" = -B ] && [ "$2" = -c ] && [ "$4" = begin ] || exit 99
exec /bin/bash "$@"
"#,
            )
            .unwrap();
            fs::set_permissions(&python, fs::Permissions::from_mode(0o755)).unwrap();
            let child = Command::new(env::current_exe().unwrap())
                .args(["--test-threads=1", "lifecycle_uses_saved_source_and_last_fields_without_forwarding_observer_errors", "--nocapture"])
                .env_clear()
                .env(CASE, scenario)
                .env("PATH", &root)
                .env("LOG", &log)
                .env("SOURCE", &source)
                .env("STATE", STATE)
                .env("TRURETURING_MAINTENANCE_SCRIPT", if scenario == "disabled" { "" } else { "report worker" })
                .env("TRURETURING_MAINTENANCE_REPOSITORY", &root)
                .env(RUN_ID, if scenario == "nested" { "existing" } else { "" })
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn().unwrap();
            let pid = child.id();
            let result = child.wait_with_output().unwrap();
            assert!(result.status.success(), "{scenario}: {result:?}");
            assert!(result.stderr.is_empty());
            let events = fs::read_to_string(log).unwrap_or_default();
            if matches!(scenario, "disabled" | "nested" | "missing") {
                assert!(events.is_empty());
                continue;
            }
            let mut expected = format!(
                "|begin|--script|report worker|--repository|{}|--owner-pid|{pid}\n",
                root.display()
            );
            if scenario != "bad_begin" {
                let mut last = "{}";
                let signal = r#"{"action":"cache-reader","operation":"cache-reader","status":"interrupted","outcome":"interrupted","stage":"cache-reader","reason_code":"signal","error_type":null}"#;
                for fields in [FAILED, signal].into_iter().take(match scenario {
                    "signal" => 2,
                    "failure" => 1,
                    _ => 0,
                }) {
                    expected.push_str(&format!(
                        "{ID}|emit|--state|{STATE}|--event|operation_finished|--fields|{fields}\n"
                    ));
                    last = fields;
                }
                let code = match scenario {
                    "normal" => 0,
                    "signal" => 143,
                    _ => 2,
                };
                expected.push_str(&format!(
                    "{ID}|finish|--state|{STATE}|--exit-code|{code}|--fields|{last}\n"
                ));
            }
            assert_eq!(events, expected, "{scenario}");
        }
    }
}
