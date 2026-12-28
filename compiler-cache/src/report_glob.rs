//! Case-sensitive FileMap patterns for report selection, admission and deposit.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub(crate) fn matches_glob(
    pattern: &str,
    source: &str,
) -> Result<bool, Box<dyn std::error::Error>> {
    decide(pattern.as_bytes(), source.as_bytes())
        .ok_or_else(|| format!("unsafe report_modules pattern {pattern:?}").into())
}

enum Token {
    Literal(u8),
    Star { recursive: bool },
    Directories,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn safe_at(p: Seq<u8>, i: int) -> bool {
        &&& ' ' as u8 <= p[i] <= '~' as u8 && p[i] != '\\' as u8 && p[i] != '?' as u8
        &&& (i == 0 || p[i-1] == '/' as u8) ==> {
            &&& p[i] != '/' as u8
            &&& !(p[i] == '.' as u8 && (i+1 == p.len() || p[i+1] == '/' as u8))
            &&& !(i+1 < p.len() && p[i] == '.' as u8 && p[i+1] == '.' as u8 &&
                  (i+2 == p.len() || p[i+2] == '/' as u8))
        }
    }

    spec fn safe(p: Seq<u8>) -> bool {
        p.len() > 0 && p[0] != ' ' as u8 && p[p.len()-1] != ' ' as u8 && p[p.len()-1] != '/' as u8 &&
            forall|i: int| 0 <= i < p.len() ==> #[trigger] safe_at(p, i)
    }

    spec fn token(p: Seq<u8>, i: int) -> (Token, int) {
        if p[i] != '*' as u8 {
            (Token::Literal(p[i]), i + 1)
        } else if i+1 >= p.len() || p[i+1] != '*' as u8 {
            (Token::Star { recursive: false }, i + 1)
        } else if i+2 < p.len() && p[i+2] == '/' as u8 {
            (Token::Directories, i + 3)
        } else {
            (Token::Star { recursive: true }, i + 2)
        }
    }

    // Reachability of the first k bytes after one token. A directory prefix
    // may end only at a slash. Both kinds of star may consume zero bytes.
    spec fn reaches(t: Token, row: Seq<bool>, s: Seq<u8>, k: nat) -> bool
        decreases k,
    {
        match t {
            Token::Literal(b) => k > 0 && row[k-1] && b == s[k-1],
            Token::Star { recursive } => row[k as int] ||
                (k > 0 && (recursive || s[k-1] != '/' as u8) && reaches(t, row, s, (k-1) as nat)),
            Token::Directories => row[k as int] || (k > 0 && s[k-1] == '/' as u8 &&
                exists|j: int| 0 <= j < k && #[trigger] row[j]),
        }
    }

    spec fn advance(t: Token, row: Seq<bool>, s: Seq<u8>) -> Seq<bool> {
        Seq::new(s.len()+1, |k: int| reaches(t, row, s, k as nat))
    }

    spec fn matches_from(p: Seq<u8>, i: int, row: Seq<bool>, s: Seq<u8>) -> bool
        decreases p.len() - i,
    {
        if i >= p.len() {
            row[s.len() as int]
        } else {
            let (t, end) = token(p, i);
            matches_from(p, end, advance(t, row, s), s)
        }
    }

    spec fn initial(s: Seq<u8>) -> Seq<bool> {
        Seq::new(s.len()+1, |k: int| k == 0)
    }
}

// Use ASCII character casts here and in the spec because pinned Verus rejects byte literals.
// Printable ASCII leaves space as the only possible trimming character.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == safe(p@)))]
fn valid(p: &[u8]) -> bool {
    if p.is_empty()
        || p[0] == ' ' as u8
        || p[p.len() - 1] == ' ' as u8
        || p[p.len() - 1] == '/' as u8
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= p.len(), p.len() > 0, p@[0] != ' ' as u8,
            p@[p.len()-1] != ' ' as u8, p@[p.len()-1] != '/' as u8,
            forall|j: int| 0 <= j < i ==> #[trigger] safe_at(p@, j),
        decreases p.len() - i,
    ))]
    while i < p.len() {
        let b = p[i];
        if b < ' ' as u8 || b > '~' as u8 || b == '\\' as u8 || b == '?' as u8 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!safe_at(p@, i as int)); }
            return false;
        }
        if i == 0 || p[i - 1] == '/' as u8 {
            let left = p.len() - i;
            if b == '/' as u8
                || (b == '.' as u8 && (left == 1 || p[i + 1] == '/' as u8))
                || (left >= 2
                    && b == '.' as u8
                    && p[i + 1] == '.' as u8
                    && (left == 2 || p[i + 2] == '/' as u8))
            {
                #[cfg(verus_keep_ghost)]
                proof! { assert(!safe_at(p@, i as int)); }
                return false;
            }
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(pair =>
    requires i < p.len(),
    ensures pair.0 == token(p@, i as int).0, pair.1 == token(p@, i as int).1,
        i < pair.1 <= p.len(),
))]
fn read_token(p: &[u8], i: usize) -> (Token, usize) {
    if p[i] != '*' as u8 {
        (Token::Literal(p[i]), i + 1)
    } else if i + 1 == p.len() || p[i + 1] != '*' as u8 {
        (Token::Star { recursive: false }, i + 1)
    } else if i + 2 < p.len() && p[i + 2] == '/' as u8 {
        (Token::Directories, i + 3)
    } else {
        (Token::Star { recursive: true }, i + 2)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires row.len() == s.len()+1, old(next).len() == s.len()+1,
    ensures next@ == advance(t, row@, s@),
))]
fn step(t: Token, row: &[bool], s: &[u8], next: &mut Vec<bool>) {
    next[0] = !matches!(t, Token::Literal(_)) && row[0];
    let mut prefix = false;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j <= s.len(), row.len() == s.len()+1, next.len() == s.len()+1,
            forall|k: int| 0 <= k <= j ==> #[trigger] next@[k] == reaches(t, row@, s@, k as nat),
            t is Directories ==> (prefix == (exists|k: int| 0 <= k < j && #[trigger] row@[k])),
        decreases s.len()-j,
    ))]
    while j < s.len() {
        let matched = match t {
            Token::Literal(b) => row[j] && b == s[j],
            Token::Star { recursive } => {
                row[j + 1] || (next[j] && (recursive || s[j] != '/' as u8))
            }
            Token::Directories => {
                prefix = prefix || row[j];
                row[j + 1] || (prefix && s[j] == '/' as u8)
            }
        };
        next[j + 1] = matched;
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(next@ =~= advance(t, row@, s@)); }
}

// A Rust byte slice fits in isize::MAX bytes. Keep only two reachable-prefix rows.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires s.len() < usize::MAX,
    ensures result == if safe(p@) { Some(matches_from(p@, 0, initial(s@), s@)) } else { None },
))]
fn decide(p: &[u8], s: &[u8]) -> Option<bool> {
    if !valid(p) {
        return None;
    }
    let mut ends = vec![false; s.len() + 1];
    let mut next = vec![false; s.len() + 1];
    ends[0] = true;
    #[cfg(verus_keep_ghost)]
    proof! { assert(ends@ =~= initial(s@)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= p.len(), safe(p@),
            ends.len() == s.len()+1, next.len() == s.len()+1,
            matches_from(p@, i as int, ends@, s@) == matches_from(p@, 0, initial(s@), s@),
        decreases p.len()-i,
    ))]
    while i < p.len() {
        let (t, end) = read_token(p, i);
        step(t, &ends, s, &mut next);
        std::mem::swap(&mut ends, &mut next);
        i = end;
    }
    Some(ends[s.len()])
}
