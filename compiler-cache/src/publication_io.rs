//! JSON requests, failures and process status for the publication commands.
#![cfg(not(verus_keep_ghost))]
use serde::de::DeserializeOwned;
use serde_json::Value;
use std::{error::Error, io, process::ExitCode};

pub(crate) const USAGE: &str =
    "usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler";
pub(crate) const VERIFY_REPORT_PARENT_USAGE: &str =
    "usage: trureturing-compiler-publication verify-report-parent SOURCE RUN ATTEMPT";

pub(crate) enum Failure {
    Unsupported(String),
    Refused(Box<dyn Error>),
}

impl<E: Into<Box<dyn Error>>> From<E> for Failure {
    fn from(error: E) -> Self {
        Self::Refused(error.into())
    }
}

pub(crate) type Result<T> = std::result::Result<T, Failure>;

pub(crate) fn unsupported<T>(reason: impl Into<String>) -> Result<T> {
    Err(Failure::Unsupported(reason.into()))
}

pub(crate) fn request<T: DeserializeOwned>() -> Result<T> {
    Ok(serde_json::from_reader(io::stdin().lock())?)
}

pub(crate) fn finish(result: Result<Value>) -> ExitCode {
    match result {
        Ok(value) => {
            println!("{value}");
            ExitCode::SUCCESS
        }
        Err(Failure::Unsupported(reason)) => {
            eprintln!("{reason}");
            ExitCode::from(2)
        }
        Err(Failure::Refused(error)) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
