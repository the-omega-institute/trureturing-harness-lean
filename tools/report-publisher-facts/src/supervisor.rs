//! Keep one protected publisher's worker reservations across compiler observations.
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Assignment = (Vec<String>, String);
type Active = Vec<(u64, Assignment)>;
type Pending = Vec<(String, Assignment)>;

struct Reservations {
    published: bool,
    active: Active,
    pending: Pending,
    cooldown: BTreeMap<String, u64>,
}

struct Pool {
    maximum: usize,
    batch: u64,
    held: Reservations,
}

enum Turn {
    Wait,
    Discover(usize, Vec<String>),
    Handoff,
}

enum Dispatch {
    Idle,
    Submit(u64, Vec<u64>),
}

#[cfg(verus_keep_ghost)]
verus! {
    impl Reservations {
        spec fn count(self) -> nat {
            self.active@.len() + self.pending@.len()
        }
    }

    spec fn fresh_run(old: Active, rows: Active, i: int) -> bool {
        rows@[i].0 > 0
        && (forall|j: int| 0 <= j < old.len() ==> (#[trigger] old@[j]).0 != rows@[i].0)
        && (forall|j: int| 0 <= j < i ==> (#[trigger] rows@[j]).0 != rows@[i].0)
    }

    spec fn fresh_title(old: Pending, rows: Pending, i: int) -> bool {
        rows@[i].0@.len() > 0
        && (forall|j: int| 0 <= j < old.len() ==> (#[trigger] old@[j]).0@ != rows@[i].0@)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> forall|i: int| 0 <= i < rows.len() ==> #[trigger] fresh_run(*held, *rows, i),
))]
fn fresh_runs(held: &Active, rows: &Active) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] fresh_run(*held, *rows, k),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let id = rows[i].0;
        if id == 0 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!fresh_run(*held, *rows, i as int)); }
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= held.len(), i < rows.len(), id == rows@[i as int].0,
                forall|k: int| 0 <= k < j ==> (#[trigger] held@[k]).0 != id,
            decreases held.len() - j,
        ))]
        while j < held.len() {
            if held[j].0 == id {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!fresh_run(*held, *rows, i as int)); }
                return false;
            }
            j += 1;
        }
        j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= i, i < rows.len(), id == rows@[i as int].0,
                forall|k: int| 0 <= k < j ==> (#[trigger] rows@[k]).0 != id,
            decreases i - j,
        ))]
        while j < i {
            if rows[j].0 == id {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!fresh_run(*held, *rows, i as int)); }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

// A receipt has one entry per title in its JSON map. None may overwrite a
// previous reservation, even if the compiler plan changed in the meantime.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> forall|i: int| 0 <= i < rows.len() ==> #[trigger] fresh_title(*held, *rows, i),
))]
fn fresh_titles(held: &Pending, rows: &Pending) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] fresh_title(*held, *rows, k),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let name = &rows[i].0;
        if name.as_str().is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!fresh_title(*held, *rows, i as int)); }
            return false;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant j <= held.len(), i < rows.len(), *name == rows@[i as int].0,
                forall|k: int| 0 <= k < j ==> (#[trigger] held@[k]).0@ != name@,
            decreases held.len() - j,
        ))]
        while j < held.len() {
            if held[j].0 == *name {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!fresh_title(*held, *rows, i as int)); }
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(pool => ensures
        pool.is_some() <==> 1 <= maximum <= 64,
        pool matches Some(p) ==> p.maximum == maximum && p.batch == 0 &&
            !p.held.published && p.held.count() == 0 && p.held.cooldown@.is_empty(),
    ))]
fn start(maximum: usize) -> Option<Pool> {
    if !crate::archives::dispatch_capacity(maximum, 0) {
        return None;
    }
    Some(Pool {
        maximum,
        batch: 0,
        held: Reservations {
            published: false,
            active: Vec::new(),
            pending: Vec::new(),
            cooldown: BTreeMap::new(),
        },
    })
}

impl Pool {
    // A published compiler closes admission. Only confirmed runs delay handoff.
    #[cfg_attr(verus_keep_ghost, verus_spec(turn => ensures
        turn.is_some() <==> (0 < old(self).maximum <= 64 && held.count() <= old(self).maximum
            && (old(self).held.published ==> held.published)
            && (done <==> held.published && held.active.len() == 0)
            && free == (if held.published { 0int } else { old(self).maximum - held.count() })),
        self.maximum == old(self).maximum, self.batch == old(self).batch,
        self.held == if turn.is_some() { held } else { old(self).held },
        turn.is_some() ==> ((turn.unwrap() is Handoff) <==> held.published && held.active.len() == 0),
        turn.is_some() ==> ((turn.unwrap() is Discover) <==> !held.published && held.count() < self.maximum),
        turn.is_some() ==> ((turn.unwrap() is Wait) <==> !done && free == 0),
        turn matches Some(Turn::Discover(n, names)) ==> n == free && names == occupied,
    ))]
    fn observe(
        &mut self,
        held: Reservations,
        free: usize,
        done: bool,
        occupied: Vec<String>,
    ) -> Option<Turn> {
        let active = held.active.len();
        let pending = held.pending.len();
        if !crate::archives::dispatch_capacity(self.maximum, active)
            || pending > self.maximum - active
            || (self.held.published && !held.published)
            || done != (held.published && active == 0)
            || free
                != if held.published {
                    0
                } else {
                    self.maximum - active - pending
                }
        {
            return None;
        }
        self.held = held;
        Some(if done {
            Turn::Handoff
        } else if free == 0 {
            Turn::Wait
        } else {
            Turn::Discover(free, occupied)
        })
    }

    // Bind dispatch to this poll's capacity, immutable batch and active run order.
    #[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
        action.is_some() <==> (!self.held.published && self.maximum <= 64
            && 0 < free && lanes <= free && free + self.held.count() == self.maximum),
        action.is_some() ==> ((action.unwrap() is Idle) <==> lanes == 0),
        action matches Some(Dispatch::Submit(batch, ids)) ==> batch == self.batch && lanes > 0
            && ids.len() == self.held.active.len()
            && forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids@[i] == self.held.active@[i].0,
    ))]
    fn dispatch(&self, free: usize, lanes: usize) -> Option<Dispatch> {
        if self.held.published
            || !crate::archives::dispatch_capacity(self.maximum, free)
            || !crate::archives::dispatch_capacity(free, lanes)
            || self.held.active.len() > self.maximum - free
            || self.held.pending.len() != self.maximum - free - self.held.active.len()
        {
            return None;
        }
        if lanes == 0 {
            return Some(Dispatch::Idle);
        }
        let mut ids = Vec::with_capacity(self.held.active.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= self.held.active.len(), i == ids.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] ids@[j] == self.held.active@[j].0,
            decreases self.held.active.len() - i,
        ))]
        while i < self.held.active.len() {
            ids.push(self.held.active[i].0);
            i += 1;
        }
        Some(Dispatch::Submit(self.batch, ids))
    }

    // A retried artifact upload can consume more than one immutable batch name.
    #[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
        accepted <==> (!old(self).held.published && next > old(self).batch
            && 0 < lanes && old(self).held.count() + lanes <= old(self).maximum <= 64
            && started.len() + reserved.len() == lanes
            && (forall|i: int| 0 <= i < started.len() ==> #[trigger] fresh_run(old(self).held.active, started, i))
            && (forall|i: int| 0 <= i < reserved.len() ==> #[trigger] fresh_title(old(self).held.pending, reserved, i))),
        !accepted ==> *self == *old(self),
        accepted ==> self.batch == next && self.maximum == old(self).maximum
            && !self.held.published && self.held.cooldown == old(self).held.cooldown
            && self.held.active@ == old(self).held.active@ + started@
            && self.held.pending@ == old(self).held.pending@ + reserved@
            && self.held.count() == old(self).held.count() + lanes
            && self.held.count() <= self.maximum,
    ))]
    fn record(
        &mut self,
        lanes: usize,
        next: u64,
        mut started: Active,
        mut reserved: Pending,
    ) -> bool {
        if self.held.published
            || next <= self.batch
            || !crate::archives::dispatch_capacity(self.maximum, lanes)
            || !crate::archives::dispatch_capacity(lanes, started.len())
            || reserved.len() != lanes - started.len()
            || self.held.active.len() > self.maximum - lanes
            || self.held.pending.len() > self.maximum - lanes - self.held.active.len()
            || !fresh_runs(&self.held.active, &started)
            || !fresh_titles(&self.held.pending, &reserved)
        {
            return false;
        }
        self.batch = next;
        self.held.active.append(&mut started);
        self.held.pending.append(&mut reserved);
        true
    }
}

// A quota reset advances only the quota delay. Read interruptions have a
// separate five-retry budget for this exact discovery request.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> match following {
        Some(next) => 0 < wait <= 9223372036854775808int &&
            (next == 120 || next == 240 || next == 480 || next == 900),
        None => attempt < 5 && (wait == 5 || wait == 10 || wait == 20 || wait == 40 || wait == 80),
    },
    result matches Some(pair) ==> match following {
        Some(next) => pair.0 == attempt && pair.1 == next,
        None => pair.0 == attempt + 1 && pair.0 <= 5 && pair.1 == delay,
    },
))]
fn advance(attempt: u64, delay: u64, wait: u64, following: Option<u64>) -> Option<(u64, u64)> {
    match following {
        Some(next)
            if matches!(next, 120 | 240 | 480 | 900)
                && wait > 0
                && wait <= 9_223_372_036_854_775_808 =>
        {
            Some((attempt, next))
        }
        None if attempt < 5 && matches!(wait, 5 | 10 | 20 | 40 | 80) => Some((attempt + 1, delay)),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{supervise, Operations, Retryable};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{advance, Active, Assignment, Dispatch, Pool, Reservations, Turn};
    use crate::{observation::response, report_submit::signed};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        fmt,
        io::{self, Write},
    };

    const POLL: u64 = 30;
    const BAD_POLL: &str = "invalid report worker observations from report-poll-workers";
    const BAD_BATCH: &str = "invalid report-dispatch-batch response";
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Pending = BTreeMap<String, Assignment>;

    pub(crate) trait Operations {
        fn poll(&mut self, request: Value) -> Result<Value>;
        fn dispatch(&mut self, request: Value) -> Result<Value>;
        fn discover(&mut self, free: usize, occupied: &[String]) -> Result<Value>;
        fn quota(&mut self) -> Value;
        fn now(&mut self) -> u64;
        fn sleep(&mut self, seconds: u64) -> Result<()>;
    }

    /// Only discovery reads marked by their owner may enter observation retry.
    #[derive(Debug)]
    pub(crate) struct Retryable(pub Box<dyn Error>);

    impl fmt::Display for Retryable {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Display::fmt(&self.0, f)
        }
    }

    impl Error for Retryable {
        fn source(&self) -> Option<&(dyn Error + 'static)> {
            Some(self.0.as_ref())
        }
    }

    #[derive(Deserialize)]
    struct Observation {
        active: Active,
        pending: Pending,
        cooldown: BTreeMap<String, u64>,
        published: bool,
        confirmed: BTreeMap<String, u64>,
        completed: Vec<(u64, String)>,
        done: bool,
        free: usize,
        occupied: BTreeSet<String>,
    }

    #[derive(Deserialize)]
    struct Batch {
        batch: u64,
        active: Active,
        pending: Pending,
    }

    fn retry(
        operations: &mut impl Operations,
        error: &Retryable,
        attempt: u64,
        delay: u64,
    ) -> Option<(u64, Option<u64>)> {
        let decision = response(&json!(["read", error.to_string(), "", attempt]))?;
        if decision == "quota" {
            let quota = operations.quota();
            let timing = response(&json!([
                "quota",
                delay,
                signed(&quota["remaining"], false),
                signed(&quota["reset"], true),
                operations.now()
            ]))?;
            let [wait, next] = timing.as_array()?.as_slice() else {
                return None;
            };
            return Some((wait.as_u64()?, Some(next.as_u64()?)));
        }
        match decision.as_array()?.as_slice() {
            [kind, wait] if kind == "transient" => Some((wait.as_u64()?, None)),
            _ => None,
        }
    }

    fn discover(
        operations: &mut impl Operations,
        free: usize,
        occupied: &[String],
        log: &mut impl Write,
    ) -> Result<Value> {
        let (mut attempt, mut delay) = (0, 60);
        loop {
            let error = match operations.discover(free, occupied) {
                Ok(execution) => return Ok(execution),
                Err(error) => error.downcast::<Retryable>()?,
            };
            let Some((wait, following)) = retry(operations, &error, attempt, delay) else {
                return Err(error.0);
            };
            let Some(next) = advance(attempt, delay, wait, following) else {
                return Err(error.0);
            };
            (attempt, delay) = next;
            if following.is_some() {
                writeln!(
                    log,
                    "GitHub rate limit during discover. Resuming in {wait}s."
                )?;
            } else {
                writeln!(
                    log,
                    "GitHub read interrupted during discover. Retrying in {wait}s."
                )?;
            }
            log.flush()?;
            operations.sleep(wait)?;
        }
    }

    fn refill(
        operations: &mut impl Operations,
        pool: &mut Pool,
        free: usize,
        occupied: &[String],
        log: &mut impl Write,
    ) -> Result<()> {
        let execution = discover(operations, free, occupied, log)?;
        let lanes = if execution.is_null() {
            0
        } else {
            execution["lanes"]
                .as_array()
                .ok_or("invalid Report lanes")?
                .len()
        };
        let action = pool
            .dispatch(free, lanes)
            .ok_or("Report batch exceeds available worker slots")?;
        let Dispatch::Submit(batch, ids) = action else {
            writeln!(
                log,
                "No additional report batch is ready. Active workers {}/{}.",
                pool.held.active.len(),
                pool.maximum
            )?;
            return Ok(());
        };
        let mut request = json!({"free":free,"occupied":occupied,"batch":batch,"active":ids});
        request["execution"] = execution;
        // The dispatch owner alone reconciles ambiguous submissions. Never
        // replay a write after a transport error or a malformed receipt.
        let receipt = operations.dispatch(request)?;
        if !receipt.is_object() {
            return Err(BAD_BATCH.into());
        }
        let started: Batch = serde_json::from_value(receipt).map_err(|_| BAD_BATCH)?;
        if !pool.record(
            lanes,
            started.batch,
            started.active,
            started.pending.into_iter().collect(),
        ) {
            return Err(BAD_BATCH.into());
        }
        Ok(())
    }

    pub(crate) fn supervise(maximum: usize, operations: &mut impl Operations) -> Result<()> {
        run(maximum, operations, &mut io::stdout())
    }

    fn run(maximum: usize, operations: &mut impl Operations, log: &mut impl Write) -> Result<()> {
        let mut pool = super::start(maximum).ok_or("invalid Report worker capacity")?;
        // A cancelled owner can leave workers behind. Drain before admitting
        // any of this attempt's work, even if its compiler is already published.
        loop {
            let waiting = operations.poll(Value::Null)?["waiting"]
                .as_u64()
                .ok_or("invalid report worker drain response from report-poll-workers")?;
            if waiting == 0 {
                break;
            }
            writeln!(
                log,
                "Waiting for {waiting} previously dispatched report workers to finish."
            )?;
            log.flush()?;
            operations.sleep(POLL)?;
        }
        loop {
            let pending: BTreeMap<_, _> = pool
                .held
                .pending
                .iter()
                .map(|(key, value)| (key, value))
                .collect();
            let request = json!({"maximum":pool.maximum,"published":pool.held.published,
                "active":pool.held.active,"pending":pending,"cooldown":pool.held.cooldown});
            let value = operations.poll(request)?;
            if !value.is_object() {
                return Err(BAD_POLL.into());
            }
            let state: Observation = serde_json::from_value(value).map_err(|_| BAD_POLL)?;
            let turn = pool
                .observe(
                    Reservations {
                        published: state.published,
                        active: state.active,
                        pending: state.pending.into_iter().collect(),
                        cooldown: state.cooldown,
                    },
                    state.free,
                    state.done,
                    state.occupied.into_iter().collect(),
                )
                .ok_or(BAD_POLL)?;
            for (worker, id) in &state.confirmed {
                writeln!(log, "Confirmed {worker} as run {id}.")?;
            }
            for (id, conclusion) in &state.completed {
                writeln!(
                    log,
                    "Report worker {id}: {conclusion}; rechecking published modules."
                )?;
            }
            log.flush()?;
            match turn {
                Turn::Handoff => {
                    if !pool.held.pending.is_empty() {
                        writeln!(
                            log,
                            "Leaving {} unconfirmed assignments to the final publisher.",
                            pool.held.pending.len()
                        )?;
                    }
                    writeln!(log, "Pinned compiler index published. Ready to complete and publish the report index.")?;
                    log.flush()?;
                    return Ok(());
                }
                Turn::Wait => {}
                Turn::Discover(free, occupied) => {
                    refill(operations, &mut pool, free, &occupied, log)?
                }
            }
            log.flush()?;
            operations.sleep(POLL)?;
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;

        type Step = (Value, Result<Value>);
        struct Script(VecDeque<Step>);

        impl Script {
            fn call(&mut self, request: Value) -> Result<Value> {
                let (expected, reply) = self.0.pop_front().expect("unexpected operation");
                assert_eq!(request, expected);
                reply
            }
        }

        impl Operations for Script {
            fn poll(&mut self, request: Value) -> Result<Value> {
                self.call(json!(["poll", request]))
            }
            fn dispatch(&mut self, request: Value) -> Result<Value> {
                self.call(json!(["dispatch", request]))
            }
            fn discover(&mut self, free: usize, occupied: &[String]) -> Result<Value> {
                self.call(json!(["discover", free, occupied]))
            }
            fn quota(&mut self) -> Value {
                self.call(json!("quota")).unwrap()
            }
            fn now(&mut self) -> u64 {
                self.call(json!("clock")).unwrap().as_u64().unwrap()
            }
            fn sleep(&mut self, seconds: u64) -> Result<()> {
                self.call(json!(["sleep", seconds])).map(|_| ())
            }
        }

        fn drive(maximum: usize, steps: Vec<Step>) -> Result<String> {
            let mut operations = Script(steps.into());
            let mut log = Vec::new();
            let result = run(maximum, &mut operations, &mut log);
            assert!(
                operations.0.is_empty(),
                "unconsumed operations: {:?}",
                operations.0
            );
            result?;
            Ok(String::from_utf8(log)?)
        }

        fn drain(waiting: Value) -> Step {
            (json!(["poll", null]), Ok(json!({"waiting":waiting})))
        }

        fn empty(maximum: usize) -> Value {
            json!({"maximum":maximum,"published":false,"active":[],"pending":{},"cooldown":{}})
        }

        fn poll(pool: &Value, published: bool, now: u64, rows: Value) -> Step {
            let mut reply = crate::archives::workers(json!([
                pool["maximum"],
                published,
                now,
                pool["active"],
                pool["pending"],
                pool["cooldown"],
                rows
            ]))
            .unwrap();
            reply["published"] = json!(published);
            (json!(["poll", pool]), Ok(reply))
        }

        fn sleep(seconds: u64) -> Step {
            (json!(["sleep", seconds]), Ok(Value::Null))
        }

        fn interrupted(message: &str) -> Result<Value> {
            Err(Box::new(Retryable(message.into())))
        }

        #[test]
        fn drains_then_refills_in_order_and_waits_for_live_runs_before_handoff() -> Result<()> {
            let start = "2026-12-31T23:58:00Z";
            let a = json!([52, [["A"], start]]);
            let b = json!([51, [["B"], start]]);
            let c = json!([["C"], start]);
            let d = json!([["D"], start]);
            let first = json!({"lanes":[{"modules":["A"]},{"modules":["B"]},{"modules":["C"]}]});
            let second = json!({"lanes":[{"modules":["D"]}]});
            let mut busy = empty(3);
            busy["active"] = json!([a, b]);
            busy["pending"] = json!({"W3":c});
            let mut open = busy.clone();
            open["active"] = json!([b]);
            open["cooldown"] = json!({"A":60_000_001_000u64});
            let mut full = open.clone();
            full["pending"]["W4"] = d.clone();
            let final_poll = json!({"maximum":3,"published":true,"active":[[53,c]],
                "pending":{"W4":d},"cooldown":{"A":60_000_001_000u64,"B":300_000_003_000u64}});
            let log = drive(
                3,
                vec![
                    drain(json!(2)),
                    sleep(30),
                    drain(json!(0)),
                    poll(&empty(3), false, 0, json!([])),
                    (json!(["discover", 3, []]), Ok(first.clone())),
                    (
                        json!(["dispatch",{"batch":0,"free":3,"occupied":[],"active":[],"execution":first}]),
                        Ok(json!({"batch":2,"active":[a,b],"pending":{"W3":c}})),
                    ),
                    sleep(30),
                    poll(&busy, false, 500, json!([[52, "", null], [51, "", null]])),
                    sleep(30),
                    poll(
                        &busy,
                        false,
                        1000,
                        json!([[52, "", "success"], [51, "", null]]),
                    ),
                    (
                        json!(["discover", 1, ["A", "B", "C"]]),
                        Ok(json!({"lanes":[]})),
                    ),
                    sleep(30),
                    poll(&open, false, 2000, json!([[51, "", null]])),
                    (json!(["discover", 1, ["A", "B", "C"]]), Ok(second.clone())),
                    (
                        json!(["dispatch",{"batch":2,"free":1,"occupied":["A","B","C"],"active":[51],"execution":second}]),
                        Ok(json!({"batch":3,"active":[],"pending":{"W4":d}})),
                    ),
                    sleep(30),
                    poll(
                        &full,
                        true,
                        3000,
                        json!([[51, "", "failure"], [53, "W3", null]]),
                    ),
                    sleep(30),
                    poll(&final_poll, true, 4000, json!([[53, "", "success"]])),
                ],
            )?;
            assert_eq!(
                log,
                concat!(
                "Waiting for 2 previously dispatched report workers to finish.\n",
                "Report worker 52: success; rechecking published modules.\n",
                "No additional report batch is ready. Active workers 1/3.\n",
                "Confirmed W3 as run 53.\n",
                "Report worker 51: failure; rechecking published modules.\n",
                "Report worker 53: success; rechecking published modules.\n",
                "Leaving 1 unconfirmed assignments to the final publisher.\n",
                "Pinned compiler index published. Ready to complete and publish the report index.\n"
            )
            );
            Ok(())
        }

        #[test]
        fn quota_and_read_retries_keep_the_same_slots_and_independent_budgets() -> Result<()> {
            let mut prior = empty(2);
            prior["cooldown"] = json!({"A":9000});
            let read = json!(["discover", 2, ["A"]]);
            let mut first = poll(&prior, false, 1, json!([]));
            first.0 = json!(["poll", empty(2)]);
            let log = drive(
                2,
                vec![
                    drain(json!(0)),
                    first,
                    (read.clone(), interrupted("API rate limit exceeded")),
                    (json!("quota"), Ok(json!({"remaining":0.0,"reset":"800"}))),
                    (json!("clock"), Ok(json!(100))),
                    sleep(701),
                    (read.clone(), interrupted("HTTP 618")),
                    sleep(5),
                    (read.clone(), interrupted("HTTP 429")),
                    (json!("quota"), Ok(Value::Null)),
                    (json!("clock"), Ok(json!(120))),
                    sleep(120),
                    (read.clone(), interrupted("GitHub connection interrupted")),
                    sleep(10),
                    (read, Ok(Value::Null)),
                    sleep(30),
                    poll(&prior, true, 10_000, json!([])),
                ],
            )?;
            assert!(log.contains("GitHub rate limit during discover. Resuming in 701s."));
            assert!(log.contains("GitHub read interrupted during discover. Retrying in 10s."));
            Ok(())
        }

        #[test]
        fn only_marked_discovery_reads_retry_at_most_five_interruptions() {
            let read = json!(["discover", 1, []]);
            let mut steps = vec![drain(json!(0)), poll(&empty(1), false, 1, json!([]))];
            for seconds in [5, 10, 20, 40, 80] {
                steps.push((read.clone(), interrupted("HTTP 408")));
                steps.push(sleep(seconds));
            }
            steps.push((read.clone(), interrupted("HTTP 503")));
            assert_eq!(drive(1, steps).unwrap_err().to_string(), "HTTP 503");
            for failure in [Err("HTTP 502".into()), interrupted("HTTP 403")] {
                let expected = failure.as_ref().unwrap_err().to_string();
                let error = drive(
                    1,
                    vec![
                        drain(json!(0)),
                        poll(&empty(1), false, 1, json!([])),
                        (read.clone(), failure),
                    ],
                )
                .unwrap_err();
                assert_eq!(error.to_string(), expected);
            }
            let error = drive(
                1,
                vec![
                    drain(json!(0)),
                    poll(&empty(1), false, 1, json!([])),
                    (read, interrupted("HTTP 503")),
                    (json!(["sleep", 5]), Err("cancelled".into())),
                ],
            )
            .unwrap_err();
            assert_eq!(error.to_string(), "cancelled");
        }

        #[test]
        fn invalid_observations_stop_before_discovery_or_dispatch() {
            for cap in [0, 65] {
                assert!(drive(cap, vec![]).is_err());
            }
            for waiting in [json!(true), json!(-1), Value::Null] {
                assert!(drive(1, vec![drain(waiting)]).is_err());
            }
            for (field, bad) in [
                ("published", json!(true)),
                ("done", json!(true)),
                ("free", json!(2)),
                ("occupied", json!([false])),
                ("active", json!([true])),
                ("cooldown", json!([])),
            ] {
                let mut broken = poll(&empty(1), false, 1, json!([]));
                broken.1.as_mut().unwrap()[field] = bad;
                assert_eq!(
                    drive(1, vec![drain(json!(0)), broken])
                        .unwrap_err()
                        .to_string(),
                    BAD_POLL
                );
            }
            assert!(drive(
                1,
                vec![
                    drain(json!(0)),
                    poll(&empty(1), false, 1, json!([])),
                    (json!(["discover", 1, []]), Ok(json!({"lanes":[{},{}]})))
                ]
            )
            .is_err());
        }

        #[test]
        fn rejected_receipts_keep_the_previous_batch_and_all_reservations() {
            let mut pool = super::super::start(4).unwrap();
            let job = (vec!["A".into()], String::from("time"));
            let active = vec![(52, job.clone())];
            let pending = vec![(String::from("W"), job.clone())];
            assert!(pool.record(2, 2, active.clone(), pending.clone()));
            for (lanes, started, titles) in [
                (1, vec![], vec![]),
                (1, vec![(0, job.clone())], vec![]),
                (1, active.clone(), vec![]),
                (2, vec![(53, job.clone()), (53, job.clone())], vec![]),
                (1, vec![], pending.clone()),
                (1, vec![], vec![(String::new(), job)]),
            ] {
                assert!(!pool.record(lanes, 3, started, titles));
                assert_eq!(pool.batch, 2);
                assert_eq!(pool.held.active, active);
                assert_eq!(pool.held.pending, pending);
            }
        }

        #[test]
        fn dispatch_failures_and_incomplete_receipts_are_never_replayed() {
            let execution = json!({"lanes":[{"modules":["A"]}]});
            let request = json!(["dispatch",{"batch":0,"free":1,"occupied":[],"active":[],"execution":execution}]);
            for (reply, expected) in [
                (interrupted("HTTP 408"), "HTTP 408"),
                (Ok(Value::Null), BAD_BATCH),
                (
                    Ok(json!({"batch":0,"active":[],"pending":{"W":[["A"],"start"]}})),
                    BAD_BATCH,
                ),
                (Ok(json!({"batch":1,"active":[],"pending":{}})), BAD_BATCH),
            ] {
                let error = drive(
                    1,
                    vec![
                        drain(json!(0)),
                        poll(&empty(1), false, 1, json!([])),
                        (json!(["discover", 1, []]), Ok(execution.clone())),
                        (request.clone(), reply),
                    ],
                )
                .unwrap_err();
                assert_eq!(error.to_string(), expected);
            }
        }
    }
}
