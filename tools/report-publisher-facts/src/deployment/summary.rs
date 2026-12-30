//! Match the existing Report status strings and step summary.
#[cfg(not(verus_keep_ghost))]
use super::{sample, Api, Result, REPO};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, env, fs::OpenOptions, io::Write};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n == (if workers < 72 {workers as int} else {72int}),
))]
fn visible(workers: usize) -> usize {
    if workers < 72 {
        workers
    } else {
        72
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Progress<'a> {
    pub run: u64,
    pub attempt: u64,
    pub phase: &'a str,
    pub stage: &'a str,
    pub label: String,
    pub source: &'a str,
    pub attempt_url: String,
    pub release_url: String,
    pub keys: &'a BTreeMap<String, String>,
    pub pending: bool,
    pub seen: usize,
    pub physical: usize,
    pub last: &'a str,
    pub full: usize,
    pub groups: usize,
}

#[cfg(not(verus_keep_ghost))]
impl Progress<'_> {
    fn workers(&self, api: &mut dyn Api, jobs: Vec<Value>) -> Result<Vec<Value>> {
        let phase = self.phase;
        if self.stage == "coordinate" {
            let coordinator = jobs
                .iter()
                .find(|j| j["name"] == format!("{phase} / coordinate"))
                .ok_or("missing active Report coordinator")?;
            if let Some(since) = coordinator["started_at"].as_str().filter(|s| !s.is_empty()) {
                let prefix = format!("Report worker {}/{} {phase}/", self.run, self.attempt);
                let pages=api.api(&format!("actions/workflows/report-release-publish.yml/runs?event=workflow_dispatch&branch=dev&created=%3E%3D{since}&per_page=100"),None,true)?;
                let mut workers = vec![];
                for page in pages.as_array().ok_or("missing worker pages")? {
                    for job in page["workflow_runs"]
                        .as_array()
                        .ok_or("missing worker runs")?
                    {
                        if job["display_title"]
                            .as_str()
                            .is_some_and(|title| title.starts_with(&prefix))
                            && job["actor"]["login"] == "github-actions[bot]"
                        {
                            let mut worker = job.clone();
                            worker["name"] = job["display_title"].clone();
                            workers.push(worker);
                        }
                    }
                }
                return Ok(workers);
            }
        }
        let prefix = format!("{phase} / progress (");
        Ok(jobs
            .into_iter()
            .filter(|j| j["name"].as_str().is_some_and(|s| s.starts_with(&prefix)))
            .collect())
    }

    pub(super) fn render(self, api: &mut dyn Api, jobs: Vec<Value>) -> Result<(String, String)> {
        let mut workers = self.workers(api, jobs)?;
        let running = workers
            .iter()
            .filter(|j| j["status"] == "in_progress")
            .count();
        let failed = workers
            .iter()
            .filter(|j| matches!(j["conclusion"].as_str(), Some("failure" | "timed_out")))
            .count();
        let units = sample::units(api, self.run, self.attempt, self.phase, self.source)?;
        let mut observation = String::new();
        let mut detail = String::new();
        let total = self.keys.len();
        let mut extra = String::new();
        let cached_text = if let Some(([ready, cached, modules, published], created)) = units {
            observation = format!(" | 派工 {}Z", created.get(11..19).unwrap_or_default());
            detail = format!("最近观察到的编译单元派工记录生成于 {created}。");
            extra = format!(" | 已核验 {published} 分片");
            format!("编译单元就绪 {ready} | 报告单元缓存 {cached} | 模块 {modules}/{total}")
        } else {
            let (cached, newest) = sample::modules(api, self.source, self.keys)?;
            if let Some([created, module]) = newest {
                observation = format!(" | cache {}Z", created.get(11..19).unwrap_or_default());
                detail = format!("最近观察到的模块缓存：`{module}`（{created}）。");
            }
            format!("CI 缓存已见 {cached}/{total}")
        };
        let mut matrix = if self.stage == "coordinate" {
            let queued = workers
                .iter()
                .filter(|j| !matches!(j["status"].as_str(), Some("completed" | "in_progress")))
                .count();
            format!("worker 运行 {running} 排队 {queued}")
        } else if !workers.is_empty() {
            format!("matrix {running}/{}", workers.len())
        } else {
            String::new()
        };
        if failed != 0 {
            matrix.push_str(&format!(" 失败 {failed}"));
        }
        if !matrix.is_empty() {
            matrix.push_str(" | ");
        }
        let lower = if self.pending { "≥" } else { "" };
        let text=format!("{} | {matrix}{cached_text} | Release 已见 {lower}{}/{total} | {} 分片{extra}{observation}",
            self.label,self.seen,self.physical);
        if let Some(path) = env::var_os("GITHUB_STEP_SUMMARY").filter(|s| !s.is_empty()) {
            let mut file = OpenOptions::new().create(true).append(true).open(path)?;
            writeln!(
                file,
                "## Lean Report Release · `{}`\n\n{text}\n",
                &self.source[..9]
            )?;
            writeln!(
                file,
                "[报告任务]({}) · [报告分片]({})\n",
                self.attempt_url, self.release_url
            )?;
            if !detail.is_empty() {
                writeln!(file, "{detail}\n")?;
            }
            let last = if self.last.is_empty() {
                "尚无"
            } else {
                self.last
            };
            writeln!(
                file,
                "最近上传的报告分片：{last}。Release 已覆盖 {}/{} 个完整组。\n",
                self.full, self.groups
            )?;
            writeln!(
                file,
                "CI 缓存按本轮输入键累计去重，Release 按已观察到的分片成员去重。\n"
            )?;
            if !workers.is_empty() {
                writeln!(file, "| Worker | Actions 当前步骤 |\n|---|---|")?;
                workers.sort_by_key(|j| {
                    (
                        j["status"] == "completed",
                        std::cmp::Reverse(j["id"].as_u64()),
                    )
                });
                for job in workers.iter().take(visible(workers.len())) {
                    let step = job["steps"]
                        .as_array()
                        .and_then(|steps| steps.iter().find(|s| s["status"] == "in_progress"))
                        .and_then(|s| s["name"].as_str())
                        .or_else(|| job["conclusion"].as_str())
                        .or_else(|| job["status"].as_str())
                        .ok_or("missing worker status")?;
                    writeln!(
                        file,
                        "| [{}]({}) | {step} |",
                        job["name"].as_str().ok_or("missing worker name")?,
                        job["html_url"].as_str().ok_or("missing worker URL")?
                    )?;
                }
            }
            if let Some(observer) = env::var("GITHUB_RUN_ID").ok().filter(|id| !id.is_empty()) {
                return Ok((
                    text,
                    format!("https://github.com/{REPO}/actions/runs/{observer}#summary"),
                ));
            }
        }
        Ok((text, self.release_url))
    }
}
