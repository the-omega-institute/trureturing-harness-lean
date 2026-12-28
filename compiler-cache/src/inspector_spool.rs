//! Stream noncanonical inspector spools in the order consumed by native batch.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() == (if modules { !seen.0 } else { !seen.1 }),
    next.is_some() ==> next.unwrap().0 == (seen.0 || modules),
    next.is_some() ==> next.unwrap().1 == (seen.1 || !modules),
    next.is_some() ==> (next.unwrap() == (true, true)) == (seen.0 || seen.1)
))]
fn accept_field(seen: (bool, bool), modules: bool) -> Option<(bool, bool)> {
    if modules && !seen.0 {
        Some((true, seen.1))
    } else if !modules && !seen.1 {
        Some((seen.0, true))
    } else {
        None
    }
}

// CPython limits the decimal digit count, excluding a leading minus.
#[cfg_attr(verus_keep_ghost,verus_spec(valid => ensures
    valid == (fraction || digits <= 4300)
))]
fn template_number(fraction: bool, digits: usize) -> bool {
    fraction || digits <= 4300
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::accept_field;
    use crate::report_shard_verify::runtime::{io_message, read_json};
    use serde::de::{Deserialize, IgnoredAny};
    use serde_json::{Deserializer, Value, value::RawValue};
    use std::{fs::File, io::Read, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const SPOOL: &str = "stratalint-lean-inspector-spool-v1";
    const BUFFER: usize = 64 * 1024;
    const SCHEMA: &str = "invalid raw report schema";
    const TRUNCATED: &str = "truncated or invalid report JSON value";

    // The decoder may reject a number before seeing another occurrence
    // of a field. At each closed object examine just its own decoded keys.
    // Consume every value first so an unfinished object never wins.
    struct Duplicate;
    impl<'de> serde::de::Visitor<'de> for Duplicate {
        type Value = Option<String>;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("a spool object")
        }
        fn visit_map<M: serde::de::MapAccess<'de>>(
            self,
            mut map: M,
        ) -> std::result::Result<Self::Value, M::Error> {
            let mut seen = std::collections::BTreeSet::new();
            let mut duplicate = None;
            while let Some((key, _)) = map.next_entry::<String, IgnoredAny>()? {
                if duplicate.is_none() && !seen.insert(key.clone()) {
                    duplicate = Some(key);
                }
            }
            Ok(duplicate)
        }
    }

    // Only replay a rejected value. Nested objects close before their
    // parents, even if a repeated parent key was encountered first.
    fn closed_duplicate(bytes: &[u8]) -> Option<Box<dyn std::error::Error>> {
        let mut tail = bytes;
        let _ = IgnoredAny::deserialize(&mut Deserializer::from_reader(&mut tail));
        let prefix = &bytes[..bytes.len() - tail.len()];
        let mut starts = Vec::new();
        let mut pos = 0;
        while pos < prefix.len() {
            match prefix[pos] {
                b'"' => {
                    let mut string =
                        Deserializer::from_slice(&prefix[pos..]).into_iter::<IgnoredAny>();
                    string.next()?.ok()?;
                    pos += string.byte_offset();
                    continue;
                }
                b'{' => starts.push(pos),
                b'}' => {
                    let object = &prefix[starts.pop()?..=pos];
                    let mut decoder = Deserializer::from_slice(object);
                    if let Ok(Some(key)) =
                        serde::Deserializer::deserialize_map(&mut decoder, Duplicate)
                    {
                        return Some(format!("duplicate JSON field: {key}").into());
                    }
                }
                _ => {}
            }
            pos += 1;
        }
        None
    }

    fn decode(bytes: &[u8], complete: bool) -> Result<Value> {
        match read_json(bytes) {
            Ok(value) if complete => Ok(value),
            Err(error) if complete => {
                // Duplicate list names can prevent the typed template borrow.
                // In that case even the first list may contain a number beyond
                // Value's range. Recover the first error from the complete row,
                // never returning the masked copy as a successful decode.
                let mut projected = bytes.to_owned();
                project_numbers(&mut projected, 0, bytes.len())?;
                Err(closed_duplicate(&projected).unwrap_or(error))
            }
            _ => Err(closed_duplicate(bytes).unwrap_or_else(|| TRUNCATED.into())),
        }
    }

    // The Inspector emits compressed JSON. Only the three opaque template
    // lists can carry arbitrary integers. Borrow those lists before Value
    // decoding, leaving the ordinary field, shape and duplicate checks intact.
    #[derive(serde::Deserialize, Default)]
    struct Lists<'a> {
        #[serde(borrow)]
        inventory: Option<&'a RawValue>,
        #[serde(borrow)]
        records: Option<&'a RawValue>,
        #[serde(borrow)]
        registered: Option<&'a RawValue>,
    }

    #[derive(serde::Deserialize)]
    struct Module<'a> {
        #[serde(borrow)]
        information_templates: Option<Lists<'a>>,
    }

    pub(crate) struct Row<'a> {
        pub value: Value,
        pub lists: Option<[&'a RawValue; 3]>,
    }

    // Serde has already established token boundaries in this RawValue.
    // Mask just numbers for the duplicate-key pass. Preserve every container
    // and key, including escaped spellings, in their original input order.
    fn project_numbers(bytes: &mut [u8], mut i: usize, end: usize) -> Result<()> {
        while i < end {
            match bytes[i] {
                b'"' => {
                    let mut string =
                        Deserializer::from_slice(&bytes[i..]).into_iter::<IgnoredAny>();
                    string.next().ok_or(TRUNCATED)??;
                    i += string.byte_offset();
                }
                b'-' | b'0'..=b'9' => {
                    let start = i;
                    while i < end
                        && matches!(bytes[i], b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E')
                    {
                        i += 1;
                    }
                    let token = std::str::from_utf8(&bytes[start..i])?;
                    let fraction = token.contains(['e', 'E', '.']);
                    if !super::template_number(fraction, token.trim_start_matches('-').len()) {
                        // An integer can fail while decoding. Floats fail
                        // later, when canonicalizing the already decoded row.
                        return Err(closed_duplicate(&bytes[..start])
                            .unwrap_or_else(|| "invalid template integer".into()));
                    }
                    bytes[start] = b'0';
                    bytes[start + 1..i].fill(b' ');
                }
                _ => i += 1,
            }
        }
        Ok(())
    }

    // Borrow the actual lists until publication. Check all object closures
    // before handing a row to the material reader, then drop the masked data.
    fn decode_row(bytes: &[u8]) -> Result<Row<'_>> {
        let lists = serde_json::from_slice::<Module>(bytes)
            .ok()
            .and_then(|module| module.information_templates)
            .unwrap_or_default();
        let plain = || {
            Ok(Row {
                value: decode(bytes, true)?,
                lists: None,
            })
        };
        let (Some(inventory), Some(records), Some(registered)) =
            (lists.inventory, lists.records, lists.registered)
        else {
            return plain();
        };
        let lists = [inventory, records, registered];
        if !lists.iter().all(|array| array.get().starts_with('[')) {
            return plain();
        }
        let mut projected = bytes.to_owned();
        // Borrowed slices can be out of schema order. Walk them in wire
        // order for errors, keeping the original list order for publication.
        let mut spans = lists.map(|list| {
            let start = list.get().as_ptr().addr() - bytes.as_ptr().addr();
            (start, start + list.get().len())
        });
        spans.sort_unstable();
        for (start, end) in spans {
            project_numbers(&mut projected, start, end)?;
        }
        let mut value = decode(&projected, true)?;
        if let Some(fields) = value
            .get_mut("information_templates")
            .and_then(Value::as_object_mut)
        {
            for key in ["inventory", "records", "registered"] {
                if let Some(array) = fields.get_mut(key).and_then(Value::as_array_mut) {
                    *array = Vec::new();
                }
            }
        }
        Ok(Row {
            value,
            lists: Some(lists),
        })
    }

    struct Input<'a, R> {
        path: &'a Path,
        source: R,
        text: String,
        pos: usize,
    }

    impl<R: Read> Input<'_, R> {
        fn append(&mut self, bytes: &mut Vec<u8>, limit: usize) -> Result<usize> {
            Ok(self
                .source
                .by_ref()
                .take(limit as u64)
                .read_to_end(bytes)
                .map_err(|e| io_message(&e, self.path))?)
        }

        fn refill(&mut self) -> Result<bool> {
            self.text.drain(..self.pos);
            self.pos = 0;
            let mut bytes = Vec::new();
            if self.append(&mut bytes, self.text.len().max(BUFFER))? == 0 {
                return Ok(false);
            }
            // A byte block may end partway through a UTF-8 scalar.
            while let Err(error) = std::str::from_utf8(&bytes) {
                let pos = error.valid_up_to();
                let len = error.error_len();
                if len.is_none() && self.append(&mut bytes, 1)? != 0 {
                    continue;
                }
                let byte = bytes[pos];
                let end = pos + len.unwrap_or(bytes.len() - pos);
                let location = if end == pos + 1 {
                    format!("byte 0x{byte:02x} in position {pos}")
                } else {
                    format!("bytes in position {pos}-{}", end - 1)
                };
                let reason = match (len, byte) {
                    (None, _) => "unexpected end of data",
                    (_, 0xc2..=0xf4) => "invalid continuation byte",
                    _ => "invalid start byte",
                };
                return Err(format!("'utf-8' codec can't decode {location}: {reason}").into());
            }
            let extra = String::from_utf8(bytes)?;
            if self.text.is_empty() {
                self.text = extra;
            } else {
                self.text.push_str(&extra);
            }
            Ok(true)
        }

        fn peek(&mut self) -> Result<Option<char>> {
            loop {
                let rest = self.text[self.pos..].trim_start_matches(|c: char| {
                    c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}')
                });
                self.pos = self.text.len() - rest.len();
                if let Some(c) = rest.chars().next() {
                    return Ok(Some(c));
                }
                if !self.refill()? {
                    return Ok(None);
                }
            }
        }

        fn take(&mut self, expected: char) -> Result<bool> {
            if self.peek()? != Some(expected) {
                return Ok(false);
            }
            self.pos += expected.len_utf8();
            Ok(true)
        }

        fn value_bytes(&mut self) -> Result<&[u8]> {
            if !matches!(self.peek()?, Some('{' | '"')) {
                return Err("invalid report JSON value".into());
            }
            loop {
                // Locate just this self-delimiting value. Decode its original bytes
                // so duplicate keys at any depth remain visible to read_json.
                let rest = &self.text[self.pos..];
                let mut stream = Deserializer::from_str(rest).into_iter::<IgnoredAny>();
                match stream.next() {
                    Some(Ok(_)) => {
                        let end = stream.byte_offset();
                        self.pos += end;
                        return Ok(&self.text.as_bytes()[self.pos - end..self.pos]);
                    }
                    Some(Err(error)) if error.is_eof() && self.refill()? => continue,
                    _ => return Err(decode(&self.text.as_bytes()[self.pos..], false).unwrap_err()),
                }
            }
        }

        fn value(&mut self) -> Result<Value> {
            decode(self.value_bytes()?, true)
        }

        fn modules(&mut self, emit: &mut impl FnMut(Row<'_>) -> Result<()>) -> Result<()> {
            if !self.take('[')? {
                return Err(SCHEMA.into());
            }
            if self.take(']')? {
                return Ok(());
            }
            loop {
                let row = decode_row(self.value_bytes()?)?;
                if !row.value.is_object() {
                    return Err("invalid report module".into());
                }
                // The caller may already have published this row when a later
                // separator, module or schema fails.
                emit(row)?;
                if self.take(']')? {
                    return Ok(());
                }
                if !self.take(',')? {
                    return Err("invalid report module separator".into());
                }
            }
        }

        fn report(&mut self, mut emit: impl FnMut(Row<'_>) -> Result<()>) -> Result<()> {
            if !self.take('{')? {
                return Err(SCHEMA.into());
            }
            let mut seen = (false, false);
            loop {
                let modules = match self.value()?.as_str() {
                    Some("modules") => true,
                    Some("schema") => false,
                    _ => return Err(SCHEMA.into()),
                };
                seen = accept_field(seen, modules).ok_or(SCHEMA)?;
                if !self.take(':')? {
                    return Err(SCHEMA.into());
                }
                if modules {
                    self.modules(&mut emit)?;
                } else if self.value()? != SPOOL {
                    return Err(SCHEMA.into());
                }
                if self.take('}')? {
                    break;
                }
                if !self.take(',')? {
                    return Err("invalid report field separator".into());
                }
            }
            if seen != (true, true) || self.peek()?.is_some() {
                return Err(SCHEMA.into());
            }
            Ok(())
        }
    }

    pub(crate) fn rows(path: &Path, emit: impl FnMut(Row<'_>) -> Result<()>) -> Result<()> {
        let source = File::open(path).map_err(|e| io_message(&e, path))?;
        Input {
            path,
            source,
            text: String::new(),
            pos: 0,
        }
        .report(emit)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        fn input(source: &[u8]) -> Input<'_, &[u8]> {
            Input {
                path: Path::new("spool.json"),
                source,
                text: String::new(),
                pos: 0,
            }
        }

        fn check(text: &str, expected: Value, error: Option<&str>) {
            let mut rows = Vec::new();
            let result = input(text.as_bytes()).report(|row| {
                rows.push(row.value);
                Ok(())
            });
            assert_eq!(Value::Array(rows), expected, "{text}");
            assert_eq!(
                result.err().map(|e| e.to_string()).as_deref(),
                error,
                "{text}"
            );
        }

        #[cfg(unix)]
        #[test]
        fn directory_failure_identifies_the_spool_path() {
            let err = rows(Path::new("."), |_| panic!("unexpected row")).unwrap_err();
            let expected = std::io::Error::from_raw_os_error(libc::EISDIR);
            assert_eq!(err.to_string(), io_message(&expected, Path::new(".")));
        }

        #[test]
        fn accepts_either_order_and_leaves_row_fields_to_the_consumer() {
            check(
                &format!("{{\"schema\":\"{SPOOL}\",\"modules\":[]}}"),
                json!([]),
                None,
            );
            check(
                &format!(
                    "\u{1c}{{\r\n \"mod\\u0075les\" : [{{}}, {{\"module\":\"Z\"}}, {{}}], \
                     \"schema\": \"{SPOOL}\"}}\u{3000}"
                ),
                json!([{}, {"module": "Z"}, {}]),
                None,
            );
        }

        #[test]
        fn keeps_every_closed_row_before_truncation_or_bad_separator() {
            for (suffix, error) in [
                ("", "invalid report module separator"),
                (" {}", "invalid report module separator"),
                (",", "invalid report JSON value"),
                (",]", "invalid report JSON value"),
                (",null", "invalid report JSON value"),
                (",[]", "invalid report JSON value"),
                (",\"string\"", "invalid report module"),
                (",{\"x\":[", TRUNCATED),
                (",{\"x\":}", TRUNCATED),
                (",{\"x\":1,\"x\":}", TRUNCATED),
                ("]", "invalid report field separator"),
                ("]}", SCHEMA),
                ("],\"schema\":\"wrong\"}", SCHEMA),
                ("],\"modules\":[]}", SCHEMA),
                ("],\"other\":{}", SCHEMA),
                ("],\"schema\":", "invalid report JSON value"),
                ("],\"schema\":\"unfinished", TRUNCATED),
            ] {
                check(
                    &format!(r#"{{"modules":[{{}},{{"x":1}}{suffix}"#),
                    json!([{}, {"x":1}]),
                    Some(error),
                );
            }
        }

        #[test]
        fn refuses_bad_envelopes_at_the_field_that_fails() {
            for text in [
                "".to_owned(),
                r#"{"schema":"other","modules":[{}]}"#.to_owned(),
                r#"{"modules":{}}"#.to_owned(),
                r#"{"modules"[{}]}"#.to_owned(),
                format!(r#"{{"schema":"{SPOOL}"}}"#),
                format!(r#"{{"schema":"{SPOOL}","sch\u0065ma":"{SPOOL}","modules":[{{}}]}}"#),
            ] {
                check(&text, json!([]), Some(SCHEMA));
            }
            check("{}", json!([]), Some("invalid report JSON value"));
            check(
                &format!(r#"{{"modules":[{{}}],"schema":"{SPOOL}"}}x"#),
                json!([{}]),
                Some(SCHEMA),
            );
        }

        #[test]
        fn nested_duplicates_are_checked_before_emitting_their_row() {
            check(
                r#"{"modules":[{},{"declarations":[{"x":1,"\u0078":2}]}]}"#,
                json!([{}]),
                Some("duplicate JSON field: x"),
            );
        }

        #[test]
        fn duplicate_errors_follow_object_closure_order() {
            for suffix in ["", ",", "}", ",\"broken\":]"] {
                check(
                    &format!(r#"{{"modules":[{{}},{{"x":1,"x":{{"a":"}}","a":2}}{suffix}"#),
                    json!([{}]),
                    Some("duplicate JSON field: a"),
                );
            }
            check(
                r#"{"modules":[{},{"x":1,"x":2"#,
                json!([{}]),
                Some(TRUNCATED),
            );
        }

        #[test]
        fn callback_failure_precedes_next_token_even_at_buffer_end() {
            let mut text = String::from("{\"modules\":[");
            text.push_str(&" ".repeat(BUFFER - text.len() - 2));
            text.push_str("{}");
            let mut bytes = text.into_bytes();
            bytes.push(0xff);
            let mut reader = input(&bytes);
            let error = reader
                .report(|row| {
                    assert_eq!(row.value, json!({}));
                    Err("publication failed".into())
                })
                .unwrap_err();
            assert_eq!(error.to_string(), "publication failed");
            assert_eq!(reader.source, &[0xff]);
        }

        #[test]
        fn a_multiblock_value_can_split_utf8_and_contain_escaped_delimiters() {
            let prefix = r#"{"modules":[{"text":""#;
            let padding = "a".repeat(BUFFER - prefix.len() - 1);
            let content = format!("{padding}\u{1f680}{}\"}}],\\", "b".repeat(2 * BUFFER));
            let row = json!({"text": content});
            let text = format!(r#"{{"modules":[{row},{{}}],"schema":"{SPOOL}"}}"#);
            check(&text, json!([row, {}]), None);
        }
    }
}
