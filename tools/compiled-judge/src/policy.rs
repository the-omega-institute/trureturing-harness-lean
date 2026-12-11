#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Stage {
    Build,
    CompiledJudge,
    TypedCapacity,
}

pub enum Transition {
    Run(Stage),
    Failed(u8),
    Complete,
}

/// Decide what can run after the current stage's observed exit status.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    status != 0 ==> next == Transition::Failed(status),
    status == 0 ==> match stage {
        Stage::Build => next == Transition::Run(Stage::CompiledJudge),
        Stage::CompiledJudge => next == Transition::Run(Stage::TypedCapacity),
        Stage::TypedCapacity => next == Transition::Complete,
    },
))]
pub fn advance(stage: Stage, status: u8) -> Transition {
    if status != 0 {
        return Transition::Failed(status);
    }
    match stage {
        Stage::Build => Transition::Run(Stage::CompiledJudge),
        Stage::CompiledJudge => Transition::Run(Stage::TypedCapacity),
        Stage::TypedCapacity => Transition::Complete,
    }
}
