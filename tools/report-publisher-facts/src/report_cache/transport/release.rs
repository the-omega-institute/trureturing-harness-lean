//! Stream the physical Release asset. The module cache is optional, but
//! failure of the authenticated Release is terminal for this final lane.
use super::{release_response, Failure, Http, Result};
use crate::asset_policy::{
    authorize, retry_seconds, route, segment, signed_address, valid_range, Action,
};
use sha2::{Digest, Sha256};
use std::{
    fs::File,
    io::{Read, Write},
    thread,
    time::{Duration, Instant},
};
use ureq::{http::Response, Body};

#[cfg(test)]
const REPO: &str = "the-omega-institute/trureturing";
const DEADLINE: &str = "Release operation deadline exhausted";

pub(in crate::report_cache) struct Asset<'a> {
    pub repo: &'a str,
    pub id: u64,
    pub version: &'a str,
    pub name: &'a str,
    pub size: u64,
    pub sha: &'a str,
}

struct Request<'a> {
    url: &'a str,
    api: bool,
    range: Option<String>,
    refresh: bool,
}

impl Http {
    pub(in crate::report_cache) fn release_asset(
        &self,
        asset: &Asset<'_>,
        dest: &File,
        deadline: Instant,
        credential: &str,
    ) -> Result<()> {
        asset.transfer(
            dest,
            deadline,
            |req| {
                release_response(
                    "Module Release asset",
                    req.url,
                    req.api,
                    || deadline.saturating_duration_since(Instant::now()),
                    |url, timeout| {
                        let mut get = self
                            .agent
                            .get(url)
                            .config()
                            .timeout_global(Some(timeout))
                            .build();
                        if req.api {
                            if !authorize(
                                req.api,
                                url.starts_with("https://api.github.com/"),
                                credential.len() > 7,
                            ) {
                                return Err(Failure::invalid("invalid Release API request"));
                            }
                            get = get
                                .header("Authorization", credential)
                                .header("Accept", "application/octet-stream");
                        }
                        if req.refresh {
                            get = get.header("Cache-Control", "no-cache");
                        }
                        if let Some(range) = &req.range {
                            get = get.header("Range", range);
                        }
                        get.call().map_err(|_| Failure::interrupted())
                    },
                    thread::sleep,
                )
            },
            thread::sleep,
        )
    }
}

impl Asset<'_> {
    fn transfer(
        &self,
        dest: &File,
        deadline: Instant,
        send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        wait: impl FnMut(Duration),
    ) -> Result<()> {
        let repo = self.repo;
        if !repo
            .split_once('/')
            .is_some_and(|(org, name)| segment(org) && segment(name))
            || self.id == 0
            || self.size == 0
            || !segment(self.version)
            || !segment(self.name)
            || !crate::policy::report_digest(self.sha.as_bytes())
        {
            return Err(Failure::invalid("invalid Release asset identity"));
        }
        super::append_verified(dest, |file| self.download(file, deadline, send, wait))
    }

    fn download(
        &self,
        file: &mut impl Write,
        deadline: Instant,
        mut send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        mut wait: impl FnMut(Duration),
    ) -> Result<()> {
        let repo = self.repo;
        let public = format!(
            "https://github.com/{repo}/releases/download/{}/{}",
            self.version, self.name
        );
        let api = format!(
            "https://api.github.com/repos/{repo}/releases/assets/{}",
            self.id
        );
        let mut cursor = 0;
        let mut hash = Sha256::new();
        let mut signed = None;
        for attempt in 0..5 {
            let mut use_api = false;
            let mut refresh = String::new();
            let failed = loop {
                if Instant::now() >= deadline {
                    return Err(Failure::invalid(DEADLINE));
                }
                let cdn = signed.is_some();
                let endpoint = if use_api { &api } else { &public };
                // The Report publisher refreshes every unsigned redirect
                // request. Never rewrite the CDN's signed query.
                let url = signed.clone().unwrap_or_else(|| {
                    let separator = if refresh.is_empty() { '?' } else { '&' };
                    let nonce = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .unwrap_or_default()
                        .as_nanos();
                    format!("{endpoint}{refresh}{separator}report_refresh={nonce}")
                });
                let reply = send(Request {
                    url: &url,
                    api: !cdn && use_api,
                    range: (cursor != 0).then(|| format!("bytes={cursor}-{}", self.size - 1)),
                    refresh: !cdn && !refresh.is_empty(),
                });
                let status = match &reply {
                    Ok(response) => response.status().as_u16(),
                    Err(f) if f.interrupted => break f.clone(),
                    Err(f) if f.inventory_wait.is_some() || f.status.is_none() => {
                        return Err(f.clone())
                    }
                    Err(f) => f.status.unwrap(),
                };
                match route(status, !cdn && !use_api, cdn, !refresh.is_empty()) {
                    Action::Body => {
                        let result = self.append(reply?, &mut cursor, &mut hash, file, deadline);
                        if let Err(f) = result {
                            if f.interrupted && cursor < self.size {
                                break f;
                            }
                            return Err(f);
                        }
                        if format!("{:x}", hash.finalize()) != self.sha {
                            return Err(Failure::corrupt(
                                "Release asset readback differs from metadata",
                            ));
                        }
                        file.flush()?;
                        return Ok(());
                    }
                    Action::Api => use_api = true,
                    Action::Redirect => {
                        let response = reply?;
                        signed = Some(
                            response
                                .headers()
                                .get("location")
                                .and_then(|v| v.to_str().ok())
                                .filter(|v| signed_address(v))
                                .ok_or_else(|| {
                                    Failure::invalid("unexpected GitHub Release download origin")
                                })?
                                .to_owned(),
                        );
                    }
                    Action::Refresh => {
                        signed = None;
                        use_api = false;
                        refresh = format!("?retry={:032x}", fastrand::u128(..));
                    }
                    Action::Retry => {
                        break Failure {
                            status: Some(status),
                            ..Failure::invalid("Release asset request failed")
                        }
                    }
                    Action::Reject => {
                        return Err(Failure {
                            status: Some(status),
                            ..Failure::invalid("Release asset rejected")
                        })
                    }
                }
            };
            let seconds = retry_seconds(attempt);
            if seconds == 0 {
                return Err(failed);
            }
            let delay = Duration::from_secs(u64::from(seconds));
            if delay >= deadline.saturating_duration_since(Instant::now()) {
                return Err(Failure::invalid(DEADLINE));
            }
            eprintln!(
                "Retrying Release asset {} at byte {cursor} in {seconds}s",
                self.id
            );
            wait(delay);
        }
        unreachable!("retry_seconds forbids a sixth request")
    }

    fn append(
        &self,
        reply: Response<Body>,
        cursor: &mut u64,
        hash: &mut Sha256,
        out: &mut impl Write,
        deadline: Instant,
    ) -> Result<()> {
        let range =
            (*cursor != 0).then(|| format!("bytes {}-{}/{}", *cursor, self.size - 1, self.size));
        let headers = reply.headers();
        let matches = match (range, headers.get("content-range")) {
            (None, None) => true,
            (Some(expected), Some(actual)) => expected.as_bytes() == actual.as_bytes(),
            _ => false,
        };
        if !valid_range(*cursor != 0, reply.status().as_u16(), matches) {
            return Err(Failure::invalid("Release asset range mismatch"));
        }
        if let Some(length) = headers.get("content-length") {
            let s = length.as_bytes();
            if !(1..=18).contains(&s.len())
                || !s.iter().all(u8::is_ascii_digit)
                || length.to_str().ok().and_then(|s| s.parse::<u64>().ok())
                    != Some(self.size - *cursor)
            {
                return Err(Failure::invalid("Release asset Content-Length mismatch"));
            }
        }
        let mut reader = reply.into_body().into_reader();
        let mut buf = [0; 64 * 1024];
        loop {
            if Instant::now() >= deadline {
                return Err(Failure::invalid(DEADLINE));
            }
            let n = reader.read(&mut buf).map_err(|_| Failure::interrupted())?;
            if n == 0 {
                return if *cursor == self.size {
                    Ok(())
                } else {
                    Err(Failure::interrupted())
                };
            }
            if n as u64 > self.size - *cursor {
                return Err(Failure::invalid("Release asset exceeded requested length"));
            }
            // A partial local write can advance the file without advancing
            // the digest or request cursor. Only the input is resumable.
            out.write_all(&buf[..n])
                .map_err(|_| Failure::invalid("Release staging write failed"))?;
            hash.update(&buf[..n]);
            *cursor += n as u64;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    fn asset(sha: &str) -> Asset<'_> {
        Asset {
            repo: REPO,
            id: 123,
            version: "lean-modules-older-report",
            name: "old.tar.gz-report",
            size: 6,
            sha,
        }
    }

    fn bytes(code: u16, data: &'static str) -> Response<Body> {
        Response::builder()
            .status(code)
            .body(Body::builder().data(data))
            .unwrap()
    }

    #[test]
    fn a_new_location_is_not_authorized_and_resumption_keeps_the_cursor() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("payload");
        let dest = File::create_new(&path).unwrap();
        let mut calls = 0;
        let mut delays = vec![];
        let sha = format!("{:x}", Sha256::digest(b"123456"));
        let public=format!("https://github.com/{REPO}/releases/download/lean-modules-older-report/old.tar.gz-report");
        let cdn = "https://release-assets.githubusercontent.com/a";
        asset(&sha)
            .transfer(
                &dest,
                Instant::now() + Duration::from_secs(10),
                |req| {
                    calls += 1;
                    assert_eq!(req.api, calls == 2);
                    assert_eq!(req.refresh, calls == 5);
                    assert_eq!(
                        req.range.as_deref(),
                        if calls <= 3 { None } else { Some("bytes=3-5") }
                    );
                    match calls {
                        1 => {
                            assert!(req.url.starts_with(&format!("{public}?report_refresh=")));
                            Err(Failure::http(404))
                        }
                        2 => {
                            assert_eq!(
                                req.url.split_once('?').unwrap().0,
                                format!("https://api.github.com/repos/{REPO}/releases/assets/123")
                            );
                            Ok(Response::builder()
                                .status(302)
                                .header("location", cdn)
                                .body(Body::builder().data(""))
                                .unwrap())
                        }
                        3 => {
                            assert_eq!(req.url, cdn);
                            Ok(bytes(200, "123"))
                        }
                        4 => {
                            assert_eq!(req.url, cdn);
                            Err(Failure::http(618))
                        }
                        5 => {
                            assert!(req.url.starts_with(&format!("{public}?retry=")));
                            Ok(Response::builder()
                                .status(206)
                                .header("content-length", "3")
                                .header("content-range", "bytes 3-5/6")
                                .body(Body::builder().data("456"))
                                .unwrap())
                        }
                        _ => panic!("unexpected GET"),
                    }
                },
                |t| delays.push(t.as_secs()),
            )
            .unwrap();
        assert_eq!(delays, [1]);
        assert_eq!(fs::read(&path).unwrap(), b"123456");
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
    }

    #[test]
    fn partial_disk_write_never_resumes_at_the_previous_network_offset() {
        use std::io;
        #[derive(Default)]
        struct Disk(Vec<u8>);
        impl Write for Disk {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                if self.0.is_empty() {
                    self.0.push(buf[0]);
                    return Ok(1);
                }
                Err(io::ErrorKind::TimedOut.into())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let mut out = Disk::default();
        let mut cursor = 0;
        let mut hash = Sha256::new();
        let err = asset("")
            .append(
                bytes(200, "123456"),
                &mut cursor,
                &mut hash,
                &mut out,
                Instant::now() + Duration::from_secs(10),
            )
            .unwrap_err();
        assert_eq!(out.0, b"1");
        assert_eq!(cursor, 0);
        assert!(!err.interrupted, "local writes cannot resume: {err:?}");
    }

    #[test]
    fn bad_metadata_or_body_never_installs_a_partial_file() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("payload");
        let dest = File::create_new(&path).unwrap();
        let sha = format!("{:x}", Sha256::digest(b"123456"));
        (&dest).write_all(b"prior").unwrap();
        for (case, attempts) in [
            ("short", 5),
            ("long", 1),
            ("digest", 1),
            ("length", 1),
            ("redirect", 1),
            ("range", 2),
            ("restart", 2),
            ("quota", 1),
        ] {
            let mut calls = 0;
            let mut delays = vec![];
            let res = asset(&sha).transfer(
                &dest,
                Instant::now() + Duration::from_secs(15),
                |req| {
                    calls += 1;
                    Ok(match case {
                        "short" => bytes(200, ""),
                        "long" => bytes(200, "1234567"),
                        "digest" => bytes(200, "12345x"),
                        "length" => Response::builder()
                            .status(200)
                            .header("content-length", 5)
                            .body(Body::builder().data("123456"))
                            .unwrap(),
                        "redirect" => Response::builder()
                            .status(302)
                            .header("location", "https://example.invalid/test")
                            .body(Body::builder().data(""))
                            .unwrap(),
                        "range" | "restart" if calls == 1 => bytes(200, "123"),
                        "range" => {
                            assert_eq!(req.range.unwrap(), "bytes=3-5");
                            Response::builder()
                                .status(206)
                                .header("content-range", "bytes 1-3/6")
                                .body(Body::builder().data("456"))
                                .unwrap()
                        }
                        "restart" => bytes(200, "456"),
                        "quota" => {
                            return Err(Failure {
                                inventory_wait: Some(Duration::MAX),
                                ..Failure::http(403)
                            })
                        }
                        _ => unreachable!(),
                    })
                },
                |d| delays.push(d.as_secs()),
            );
            assert!(res.is_err(), "{case}");
            assert_eq!(calls, attempts, "{case}");
            assert_eq!(delays, [1, 2, 4, 8][..attempts - 1]);
            assert_eq!(fs::read(&path).unwrap(), b"prior");
            assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
        }
    }
}
