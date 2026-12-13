//! Release notes for verified compiler and report indexes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == ((current_title && current_body) || (old_title && (old_body || old_without_link)))
))]
fn keep_page(
    current_title: bool,
    current_body: bool,
    old_title: bool,
    old_body: bool,
    old_without_link: bool,
) -> bool {
    (current_title && current_body) || (old_title && (old_body || old_without_link))
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= total, count <= limit, count == total || count == limit
))]
fn visible(total: usize, limit: usize) -> usize {
    if total < limit { total } else { limit }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::publication_policy::{commit_id, resolved_mathlib};
    use serde_json::Value;
    use std::{collections::BTreeMap, error::Error, fmt::Write, fs, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const BASE: &str = "https://github.com/the-omega-institute/trureturing";

    fn version(input: &str) -> bool {
        let Some(v) = input.strip_prefix('v') else {
            return false;
        };
        let stem = match v.split_once('-') {
            Some((stem, tag))
                if !tag.is_empty()
                    && tag
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-')) =>
            {
                stem
            }
            Some(_) => return false,
            None => v,
        };
        let mut components = stem.split('.');
        (0..3).all(|_| {
            components
                .next()
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()))
        }) && components.next().is_none()
    }

    pub(crate) fn mathlib() -> Result<Option<(String, String)>> {
        let path = Path::new("lake-manifest.json");
        if !path.is_file() {
            return Ok(None);
        }
        let manifest: Value = serde_json::from_slice(&fs::read(path)?)?;
        let packages = manifest["packages"]
            .as_array()
            .ok_or("missing manifest packages")?;
        if !packages.iter().all(Value::is_object) {
            return Err("invalid package".into());
        }
        let names: Vec<_> = packages
            .iter()
            .map(|p| p["name"].as_str().unwrap_or_default().as_bytes())
            .collect();
        let package = &packages[resolved_mathlib(&names).ok_or("expected one mathlib package")?];
        let rev = package["rev"]
            .as_str()
            .filter(|v| commit_id(v.as_bytes()))
            .ok_or("invalid mathlib revision")?;
        let input = package["inputRev"]
            .as_str()
            .filter(|v| version(v))
            .ok_or("expected a mathlib release version")?;
        Ok(Some((rev.to_owned(), input.to_owned())))
    }

    fn checkout(index: &Value) -> Result<Option<String>> {
        Ok(mathlib()?.and_then(|(rev, input)| (index["mathlib"] == rev).then_some(input)))
    }

    fn grouped(value: usize) -> String {
        let mut text = value.to_string();
        let mut pos = text.len();
        while pos > 3 {
            pos -= 3;
            text.insert(pos, ',');
        }
        text
    }

    fn quote(name: &str) -> String {
        let mut encoded = String::new();
        for byte in name.bytes() {
            if byte.is_ascii_alphanumeric() || b"-._~/".contains(&byte) {
                encoded.push(byte as char)
            } else {
                write!(encoded, "%{byte:02X}").unwrap()
            }
        }
        encoded
    }

    struct Page {
        title: String,
        navigation: String,
        content: String,
    }
    impl Page {
        fn body(&self) -> String {
            format!("{} · {}", self.navigation, self.content)
        }
    }

    // Callers have checked the root and each owner against the source-tag grammar.
    fn render(index: &Value, report: bool, checkout: Option<&str>, old: bool) -> Result<Page> {
        let tag = index["version"].as_str().ok_or("missing version")?;
        let source = index["source"].as_str().ok_or("missing source")?;
        let short = &source[..8];
        let mut release = checkout;
        let mut current = Vec::new();
        let mut reused = BTreeMap::new();
        let shards = index["shards"].as_object().ok_or("missing shards")?;
        let prefix = format!("{tag}-part-");
        for (i, (name, row)) in shards.iter().enumerate() {
            let owner = row["version"].as_str().ok_or("missing shard tag")?;
            if owner == tag || owner.starts_with(&prefix) {
                current.push(row)
            } else {
                reused.entry(owner).or_insert((0usize, i)).0 += 1;
            }
            let key = if row.get("assembly").is_some() {
                "key"
            } else {
                "asset"
            };
            let file = row[key].as_str().ok_or("missing shard file")?;
            let file = file.strip_suffix("-report").unwrap_or(file);
            let candidate = file
                .strip_suffix(&format!("-{name}.tar.gz"))
                .unwrap_or(file);
            if version(candidate) {
                release = Some(candidate)
            }
        }
        let product = match (report, old) {
            (true, false) => "Lean module report",
            (false, false) => "Lean compilation cache",
            (true, true) => "Lean 模块报告",
            (false, true) => "Lean 编译缓存",
        };
        let mathlib = release
            .map(|v| format!(" · mathlib {v}"))
            .unwrap_or_default();
        let title = format!("{product}{mathlib} · {short}");
        let link = format!("{BASE}/releases/download/{tag}/index.json");
        let (truth, download, tree) = if old {
            (
                "下载最新 Truth 与 DAG",
                "下载完整索引（index.json）",
                "查看源码",
            )
        } else {
            (
                "Download the latest Truth snapshot and DAG",
                "Download the full index (index.json)",
                "View source ",
            )
        };
        let navigation = format!("[{truth}]({BASE}/releases/latest)");
        let source_link = if old {
            format!("{tree}（{short}）")
        } else {
            format!("{tree}({short})")
        };
        let mut content =
            format!("[{download}]({link}) · [{source_link}]({BASE}/tree/{source})\n\n");
        let targets = grouped(index["targets"].as_object().ok_or("missing targets")?.len());
        let total = grouped(shards.len());
        let here = grouped(current.len());
        let history = grouped(shards.len() - current.len());
        if old {
            write!(
                content,
                "覆盖 **{targets}** 个模块，共 **{total}** 个分片。本版发布 **{here}** 个，复用历史分片 **{history}** 个。"
            )?;
        } else {
            write!(
                content,
                "**{targets}** modules across **{total}** shards. This release publishes **{here}** and reuses **{history}** from earlier releases."
            )?;
        }
        if !current.is_empty() {
            content.push_str(if old {
                "\n\n### 本版下载\n\n| 文件 | 模块数 | 压缩大小 |"
            } else {
                "\n\n### Downloads for this release\n\n| File | Modules | Compressed size |"
            });
            content.push_str("\n| --- | ---: | ---: |");
            let shown = visible(current.len(), 32);
            for row in &current[..shown] {
                let asset = row["asset"].as_str().ok_or("missing asset")?;
                let owner = row["version"].as_str().ok_or("missing owner")?;
                let size = row["bytes"].as_u64().ok_or("missing size")? as f64 / 1048576.0;
                let formatted = format!("{size:.2}");
                let (whole, fraction) =
                    formatted.split_once('.').ok_or("invalid compressed size")?;
                let size = grouped(whole.parse()?);
                let count = grouped(row["members"].as_array().ok_or("missing members")?.len());
                write!(
                    content,
                    "\n| [{asset}]({BASE}/releases/download/{owner}/{}) | {count} | {size}.{fraction} MiB |",
                    quote(asset)
                )?;
            }
            if current.len() > shown {
                let n = grouped(current.len() - shown);
                if old {
                    write!(
                        content,
                        "\n\n其余 {n} 个本版分片可通过[完整索引]({link})定位。"
                    )?
                } else {
                    write!(
                        content,
                        "\n\nSee the [full index]({link}) for the remaining {n} shards."
                    )?
                }
            }
        }
        if !reused.is_empty() {
            content.push_str(if old {
                "\n\n### 历史分片来源\n\n| Release | 复用分片数 |"
            } else {
                "\n\n### Sources of reused shards\n\n| Release | Reused shards |"
            });
            content.push_str("\n| --- | ---: |");
            let mut sources: Vec<_> = reused.into_iter().collect();
            sources.sort_unstable_by_key(|(_, (count, order))| (std::cmp::Reverse(*count), *order));
            let shown = visible(sources.len(), 16);
            for (owner, (n, _)) in &sources[..shown] {
                let part = owner
                    .split_once("-part-")
                    .map(|(_, p)| format!(" / part {p}"))
                    .unwrap_or_default();
                write!(
                    content,
                    "\n| [{}{part}]({BASE}/releases/tag/{owner}) | {} |",
                    &owner[13..21],
                    grouped(*n)
                )?;
            }
            if sources.len() > shown {
                let n = grouped(sources.len() - shown);
                if old {
                    write!(content, "\n\n其余 {n} 个来源见[完整索引]({link})。")?
                } else {
                    write!(
                        content,
                        "\n\nSee the [full index]({link}) for the remaining {n} source releases."
                    )?
                }
            }
        }
        content.push_str(if old{"\n\n按模块下载时，在索引中查 `targets[模块].shard`，再用 `shards[分片].version` 和 `.asset` 定位文件。"}
            else{"\n\nTo download a module, find `targets[module].shard` in the index. Use `shards[shard].version` and `.asset` to locate its file."});
        Ok(Page {
            title,
            navigation,
            content,
        })
    }

    #[cfg(test)]
    #[test]
    fn report_overflow_preserves_published_pages() {
        use serde_json::json;
        use sha2::{Digest, Sha256};
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}-report");
        let mut shards = json!({});
        for i in 0..52 {
            let owner = match i {
                1 => tag.clone(),
                0..34 => format!("{tag}-part-2"),
                _ => format!("lean-modules-{:040x}-report-part-3", i % 17),
            };
            shards[i.to_string()] = json!({"members":["A"],"version":owner,"asset":format!("foo x+{i}π"),"bytes":1400000000+i});
        }
        shards["1"]["assembly"] = json!(true);
        shards["1"]["key"] = json!("v4.36.0-rc.1-1.tar.gz-report");
        let index =
            json!({"source":source,"version":tag,"shards":shards,"targets":{},"kind":"report"});
        let page = render(&index, true, Some("v4.33.0"), false).unwrap();
        let legacy = render(&index, true, Some("v4.33.0"), true).unwrap();
        assert_eq!(
            page.title,
            "Lean module report · mathlib v4.36.0-rc.1 · aaaaaaaa"
        );
        assert_eq!(
            legacy.title,
            "Lean 模块报告 · mathlib v4.36.0-rc.1 · aaaaaaaa"
        );
        // Byte identities from the Tools release_page renderer at 48c0fad3d406.
        for (title, body, hash) in [
            (
                &page.title,
                page.body(),
                "8c22689eb6687db631d71c7b0f614ab83d8b18242d3cf52726a1030bd6ce5ea2",
            ),
            (
                &legacy.title,
                legacy.body(),
                "b9af5b1242d2ae49870a9593d4e7fa1c3604a5d285aae52ccde7e392f1752740",
            ),
            (
                &legacy.title,
                legacy.content,
                "2d50de06a2441387b90e69fc25451050ca477120899a32139cb49a3db44c7a07",
            ),
        ] {
            assert_eq!(format!("{:x}", Sha256::digest(body.as_bytes())), hash);
            let stored = json!({"name":title,"body":body});
            assert!(update(&index, &stored, true).unwrap().is_none());
        }
        assert!(
            update(&index, &json!({"name":legacy.title,"body":"stale"}), true)
                .unwrap()
                .is_some()
        );
    }

    pub(crate) fn update(
        index: &Value,
        release: &Value,
        report: bool,
    ) -> Result<Option<(String, String)>> {
        let version = checkout(index)?;
        let page = render(index, report, version.as_deref(), false)?;
        let body = page.body();
        let old = if release["name"]
            .as_str()
            .is_some_and(|s| s.starts_with("Lean 编译缓存 · ") || s.starts_with("Lean 模块报告 · "))
        {
            Some(render(index, report, version.as_deref(), true)?)
        } else {
            None
        };
        let keep = keep_page(
            release["name"] == page.title,
            release["body"] == body,
            old.as_ref().is_some_and(|p| release["name"] == p.title),
            old.as_ref().is_some_and(|p| release["body"] == p.body()),
            old.as_ref().is_some_and(|p| release["body"] == p.content),
        );
        Ok((!keep).then_some((page.title, body)))
    }
}
