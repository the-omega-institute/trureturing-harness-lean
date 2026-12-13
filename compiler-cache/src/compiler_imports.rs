//! Compare archived compiler import traces against the current project graph.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(conflict => ensures
    conflict == (observed != exported || (known && recorded != expected))
))]
fn conflicts(observed: u64, exported: u64, known: bool, recorded: u64, expected: u64) -> bool {
    observed != exported || (known && recorded != expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(review => ensures
    review == (!mismatch && (native || !same_edges || incomplete))
))]
fn needs_lake(mismatch: bool, native: bool, same_edges: bool, incomplete: bool) -> bool {
    !mismatch && (native || !same_edges || incomplete)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    const NIL: u64 = 0x6bb;

    // Lake.Hash.nil and lean_uint64_mix_hash, preserving import order.
    fn fold(parts: impl IntoIterator<Item = u64>) -> u64 {
        const M: u64 = 0xc6a4a7935bd1e995;
        parts.into_iter().fold(NIL, |h, item| {
            let k = item.wrapping_mul(M);
            (h ^ k ^ (k >> 47) ^ M).wrapping_mul(M)
        })
    }

    #[derive(Clone, Copy, Deserialize, PartialEq, Eq)]
    #[serde(try_from = "String")]
    enum Mode {
        Public,
        Meta,
        All,
        Legacy,
    }

    impl TryFrom<String> for Mode {
        type Error = &'static str;

        fn try_from(value: String) -> Result<Self, Self::Error> {
            match value.as_str() {
                "public" => Ok(Self::Public),
                "meta" => Ok(Self::Meta),
                "all" => Ok(Self::All),
                "legacy" => Ok(Self::Legacy),
                _ => Err("invalid import mode"),
            }
        }
    }

    #[derive(Deserialize)]
    struct Hash(#[serde(deserialize_with = "read_hash")] u64);

    fn read_hash<'de, D: serde::Deserializer<'de>>(de: D) -> Result<u64, D::Error> {
        let s = String::deserialize(de)?;
        if s.len() != 16
            || !s
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err(serde::de::Error::custom("invalid Lake hash"));
        }
        u64::from_str_radix(&s, 16).map_err(serde::de::Error::custom)
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Record {
        parts: Vec<Hash>,
        imports: Vec<(String, Mode, Hash, Hash)>,
        native: bool,
    }

    struct Exports {
        outputs: [u64; 4],
        transitive: [Option<u64>; 4],
    }

    impl Record {
        fn parse(value: Value) -> Option<Self> {
            if !value.is_object() {
                return None;
            }
            let r: Self = serde_json::from_value(value).ok()?;
            if !matches!(r.parts.len(), 1 | 5)
                || r.imports.iter().any(|(name, mode, _, _)| {
                    name.is_empty() || (*mode == Mode::Legacy) != (r.parts.len() == 1)
                })
            {
                return None;
            }
            Some(r)
        }

        fn exports(&self) -> Exports {
            let public = fold([self.parts[0].0]);
            let meta = fold(
                self.parts
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i == 0 || *i >= 3)
                    .map(|(_, p)| p.0),
            );
            let all = fold(self.parts.iter().map(|p| p.0));
            let mut transitive = [None; 4];
            if self.imports.is_empty() {
                transitive.fill(Some(NIL));
            } else {
                let mode = if self.parts.len() == 1 {
                    Mode::Legacy
                } else {
                    Mode::All
                };
                let h = fold(self.imports.iter().flat_map(|(_, _, t, a)| [t.0, a.0]));
                transitive[mode as usize] = Some(h);
                if self.imports.iter().all(|e| e.1 == Mode::Meta) {
                    transitive[Mode::Meta as usize] = Some(h);
                }
            }
            Exports {
                outputs: [public, meta, all, all],
                transitive,
            }
        }
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        graph: BTreeMap<String, BTreeSet<String>>,
        records: BTreeMap<String, Value>,
    }

    pub(crate) fn valid_record(record: &Value) -> bool {
        Record::parse(record.clone()).is_some()
    }

    pub(crate) fn classify_graph(
        graph: &BTreeMap<String, BTreeSet<String>>,
        records: BTreeMap<String, Value>,
    ) -> Value {
        classify(Request {
            graph: graph.clone(),
            records,
        })
    }

    fn classify(req: Request) -> Value {
        let records: BTreeMap<_, _> = req
            .records
            .into_iter()
            .filter_map(|(name, v)| Record::parse(v).map(|r| (name, (r.exports(), r))))
            .collect();
        let mut mismatch = Vec::new();
        let mut unknown = Vec::new();
        for (name, deps) in &req.graph {
            let Some((_, row)) = records.get(name) else {
                unknown.push(name);
                continue;
            };
            let mut project = BTreeSet::new();
            let mut bad = false;
            let mut incomplete = false;
            for (dep, mode, trace, artifact) in &row.imports {
                if !req.graph.contains_key(dep) {
                    continue;
                }
                project.insert(dep);
                let Some((exports, _)) = records.get(dep) else {
                    incomplete = true;
                    continue;
                };
                let i = *mode as usize;
                let expected = exports.transitive[i];
                bad |= conflicts(
                    artifact.0,
                    exports.outputs[i],
                    expected.is_some(),
                    trace.0,
                    expected.unwrap_or_default(),
                );
                incomplete |= expected.is_none();
            }
            if bad {
                mismatch.push(name);
            }
            let same_edges = project.iter().copied().eq(deps.iter());
            if needs_lake(bad, row.native, same_edges, incomplete) {
                unknown.push(name);
            }
        }
        json!({"mismatch":mismatch,"unknown":unknown})
    }

    pub fn run(path: &OsStr) -> ExitCode {
        let input =
            || -> Result<Request, Box<dyn Error>> { Ok(serde_json::from_slice(&fs::read(path)?)?) };
        match input() {
            Ok(req) => {
                println!("{}", classify(req));
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("compiler imports: {err}");
                ExitCode::FAILURE
            }
        }
    }
}
