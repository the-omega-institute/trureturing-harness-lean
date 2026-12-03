#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub enum Step {
    Branch,
    MainCheckout,
    Status,
    Pull,
    Lean,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Observation {
    Branch(bool),
    MainCheckout(bool),
    Status { code: i32, clean: bool },
    Pull(i32),
    Lean(i32),
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Outcome {
    OtherBranch,
    LinkedCheckout,
    StatusFailed(i32),
    Dirty,
    PullFailed(i32),
    LeanFailed(i32),
    Warmed,
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Next {
    Observe(Step),
    Finish(Outcome),
}

#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures
    admitted == (request@.len() == 1 && request@[0] == 49),
))]
pub fn full_build(request: &[u8]) -> bool {
    request.len() == 1 && request[0] == 49u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    match observation {
        Observation::Branch(dev) => if dev {
            next == Next::Observe(Step::MainCheckout)
        } else {
            next == Next::Finish(Outcome::OtherBranch)
        },
        Observation::MainCheckout(main) => if main {
            next == Next::Observe(Step::Status)
        } else {
            next == Next::Finish(Outcome::LinkedCheckout)
        },
        Observation::Status { code, clean } =>
            (code != 0 ==> next == Next::Finish(Outcome::StatusFailed(code))) &&
            (code == 0 && !clean ==> next == Next::Finish(Outcome::Dirty)) &&
            (code == 0 && clean ==> next == Next::Observe(Step::Pull)),
        Observation::Pull(code) => if code == 0 {
            next == Next::Observe(Step::Lean)
        } else {
            next == Next::Finish(Outcome::PullFailed(code))
        },
        Observation::Lean(code) => if code == 0 {
            next == Next::Finish(Outcome::Warmed)
        } else {
            next == Next::Finish(Outcome::LeanFailed(code))
        },
    },
))]
pub fn advance(observation: Observation) -> Next {
    use Next::{Finish, Observe};

    match observation {
        Observation::Branch(true) => Observe(Step::MainCheckout),
        Observation::Branch(false) => Finish(Outcome::OtherBranch),
        Observation::MainCheckout(true) => Observe(Step::Status),
        Observation::MainCheckout(false) => Finish(Outcome::LinkedCheckout),
        Observation::Status { code, .. } if code != 0 => Finish(Outcome::StatusFailed(code)),
        Observation::Status { clean: false, .. } => Finish(Outcome::Dirty),
        Observation::Status { clean: true, .. } => Observe(Step::Pull),
        Observation::Pull(0) => Observe(Step::Lean),
        Observation::Pull(code) => Finish(Outcome::PullFailed(code)),
        Observation::Lean(0) => Finish(Outcome::Warmed),
        Observation::Lean(code) => Finish(Outcome::LeanFailed(code)),
    }
}
