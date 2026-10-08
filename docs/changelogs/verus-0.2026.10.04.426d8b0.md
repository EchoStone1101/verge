# Verus Changelog: 0.2026.09.20.aef82ed → 0.2026.10.04.426d8b0

**Official release tag**: `release/0.2026.10.04.426d8b0`
**Release publication**: 2026-10-05 04:22:59 UTC
**Candidate source commit**: `426d8b01e7ffb910a36c15e1f870ff985bb61eef`
**Previous source commit**: `aef82eda71838deef4a8cd0260fda6c9504be9b9`
**Commit range**: 36 non-merge commits, 2026-09-21 through 2026-10-04
**Platform archive**: `verus-0.2026.10.04.426d8b0-arm64-macos.zip`
**Archive SHA-256**: `83cafc50284caea07fa8762df04b00cc0af441f25cdf1631d6c30987c65af446`
**Required Rust toolchain**: `1.98.1-aarch64-apple-darwin`
**Upgrade branch**: `codex/verus-update-0.2026.10.04.426d8b0`
**Upgrade worktree**: `/Users/mi/Documents/Verus/verge-wt-verus-update-0.2026.10.04.426d8b0`

## Release Discovery and Installation

The latest official weekly stable release on 2026-10-08 is
`0.2026.10.04.426d8b0`. Newer `release/rolling/*` builds were excluded. The
previous Verge payload is `0.2026.09.20.aef82ed` at commit
`aef82eda71838deef4a8cd0260fda6c9504be9b9`.

The candidate archive passed the recorded SHA-256 check. Its binary reports
version `0.2026.10.04.426d8b0`, platform `macos_aarch64`, and toolchain
`1.98.1-aarch64-apple-darwin`. Candidate binaries and exact-tag source crates are
installed only under the ignored `verus-release-latest/` directory in the
upgrade worktree. `verus-release-latest/verus` and
`verus-release-latest/cargo-verus` are executable directly. The original
checkout's ignored `verus-release/` payload remains unchanged at
`0.2026.09.20.aef82ed`.

## Exact Dependency Pins

The versions below come from the candidate source manifests, not from an
inference based on the release tag:

| Crate | Previous | Candidate |
| --- | --- | --- |
| `vstd` | `0.0.0-2026-09-20-0158` | `0.0.0-2026-10-04-0306` |
| `verus_builtin` | `0.0.0-2026-09-16-0054` | `0.0.0-2026-09-16-0054` |
| `verus_builtin_macros` | `0.0.0-2026-09-20-0158` | `0.0.0-2026-09-20-0158` |
| `verus_state_machines_macros` | `0.0.0-2026-09-06-0133` | `0.0.0-2026-09-06-0133` |
| `verus_syn` | `0.0.0-2026-09-06-0133` | `0.0.0-2026-09-06-0133` |
| `verus_prettyplease` | `0.0.0-2026-09-06-0133` | `0.0.0-2026-09-06-0133` |

Only `vstd` changed. The exact candidate pin is applied consistently in
`verge_lib`, `verge_tests`, the nested `verge_macros` integration project, and
both tracked lockfiles. Workspace path patches continue to point to
`verus-release-latest/`. The ignored `playground/const_assertions` project was
copied into this worktree, repinned to the candidate source, and checked without
touching the user's original playground.

## Semantic-Safety Assessment

No theorem statement, invariant, mathematical model, precondition,
postcondition, or proof assumption was weakened. The migration introduces no
`admit`, trusted axiom, verification exclusion, or new external body. No public
Verge API was removed or semantically changed.

The only upstream change that directly broke Verge proofs was `16875986`, which
preserves source parameter types in `SpecFn` lambda values. Verge's repeated
prime-factorization fold lambdas were extensionally similar but no longer had a
stable source-typed function identity across higher-order proof boundaries. The
repair defines one crate-visible transparent constructor,
`factorization_fold_fn`, and reuses its returned function value. This is a
mechanical identity/typing repair; the fold function and all theorem statements
retain their previous meaning.

Other proof changes are solver-tractability or unfolding changes:

- Tuple comparison transitivity now follows the tuple fields recursively instead
  of materializing quantified sequences and `choose` witnesses. It proves the
  same fieldwise lexicographic theorem for every supported tuple arity.
- GCD multiplication/cancellation proofs select the required arithmetic lemmas
  explicitly instead of enabling broad broadcast groups. No resource limit was
  raised.
- Totient factorization reuses the named fold function and states the already
  implied nonnegativity fact required by integer division automation.
- Downstream string insertion and ASCII-trim tests use isolated provers and a
  local `rlimit(20)` where the candidate exceeds the default solver budget.
- The truncate-past-end regression is generalized to the existing public
  no-op contract and keeps an executable empty-string witness, avoiding an
  expensive string-literal proof without changing the tested specification.

No major semantic rewrite boundary was encountered.

## Upstream Change Analysis

### Changes requiring explicit review

- `16875986`: `SpecFn` lambda values now preserve source types. This is a
  soundness fix and required the named higher-order fold helper described above.
- `7013e833`, `009ab48d`, `2bbef669`, `03e89285`, `047ba89c`, and `54b37802`:
  computation/interpreter soundness fixes reject invalid conclusions based on
  syntactic differences, reversed sequence concatenation, constructor field
  order, cross-variant projections, or conditional/quantifier shape. Verge's
  compute proofs and `choose` uses were audited; none relied on the invalid
  behavior.
- `05c65399`: tracked `Map`/`IMap` union now consumes tracked ownership of its
  right operand. Verge has no caller.
- `ad64ec64` and `f319e4d9`: `BTreeSet::contains` and `FromResidual` no longer
  promise `no_unwind`. Verge has no `BTreeSet` use, and its `?` sites are not in
  no-unwind functions.
- `44e26f1f`: logically atomic updates cannot escape through captured proof
  closures. Verge has no logically atomic code.
- `11ed7501`: recursive arrays require a genuine well-founded ground case. Verge
  defines no recursive array datatype.

### Additive or operationally useful changes

- `8008cffd` expands integer `From`/`TryFrom` support and adds the blanket
  identity `FromSpecImpl<T> for T`.
- `bf9ac04e` connects `FromResidual` to the `From` specification, strengthening
  proofs about `?` conversions.
- `215404ea` relaxes unnecessary prophetic-law preconditions on iterator `map`
  and `filter` construction.
- `e4bb75f2` adds default automation connecting `Seq::as_ref()` indexing to the
  original sequence.
- `d85f7578` adds non-short-circuit Boolean `&`, `|`, `&=`, and `|=` support.
- `426d8b01` adds signed `/=` and `%=` with Rust division/remainder semantics.
- `1ae9604e` fixes standalone `reveal_strlit`, relevant to Verge string proofs.
- `6cf78ed8` adds `cargo verus fmt` and `--check` support.

## Complete Upstream Commit Ledger

The complete non-merge range is listed below in chronological order.

- `a88f5046` — Add toolchain manifest for Release `0.2026.09.20.aef82ed`.
  Release metadata only; no Verge migration.
- `c3f0aa9c` — Correct an SST Boolean-operator comment. Documentation only.
- `4d4a4800` — Repair `cargo-verus-toolchains` tests for current manifests.
  Tooling-test only.
- `b9416fad` — Add Tunable Automation to the publications list. Documentation
  only.
- `41775e62` — Enable `trivial_bounds` in generated trait-check crates. Additive
  compiler compatibility.
- `5f08cdda` — Forward mutable-reference resolution out of guarded
  `MatchIntermediate` blocks. Completeness fix.
- `3cf18325` — Handle `MatchIntermediate` blocks with multiple predecessors.
  Compiler soundness/crash fix; guarded mutable-reference matches were reverified.
- `efeb2b4c` — Add the intermediate `0.2026.09.27.3cf1832` toolchain manifest.
  Release metadata only.
- `ad64ec64` — Remove the unsound `no_unwind` promise from
  `BTreeSet::contains`. No Verge caller.
- `572c34aa` — Fix closure handling in the Rust 2018 lowering path. Verge uses
  edition 2024.
- `4ec2c0cf` — Apply verusfmt to vstd sequence-range expressions. Formatting
  only.
- `61ad2d4b` — Improve trusted-code attribution in line-count tooling. Internal
  tooling only.
- `4a9736fc` — Add Hekate Math to the projects list. Documentation only.
- `6da313a2` — Split function signature/header lowering from body lowering.
  Compiler refactor with no intended source change.
- `215404ea` — Remove unnecessary prophetic-law preconditions from iterator
  `filter`/`map` construction and fix iterator documentation. Additive.
- `d85f7578` — Support Boolean `&`, `|`, `&=`, and `|=`. Additive language
  support.
- `d63f0858` — Move `Drop` checks into well-formedness validation. Existing
  `Drop` restrictions are unchanged.
- `e4bb75f2` — Add a broadcast lemma connecting `Seq::as_ref()` indices to the
  sequence. Additive vstd automation.
- `6cf78ed8` — Add `cargo verus fmt`, workspace/package selection, and
  `--check`. Tooling feature.
- `bf9ac04e` — Connect `FromResidual` success to `From`'s specification.
  Contract strengthening.
- `8008cffd` — Add identity and additional integer conversion specifications.
  Additive vstd coverage.
- `f319e4d9` — Remove unconditional `no_unwind` from `FromResidual`. Potentially
  breaking only in no-unwind callers; no affected Verge site.
- `5e158aca` — Identify integer constants through rustc APIs instead of path
  matching. Compiler correctness fix.
- `11ed7501` — Correct recursive-array well-foundedness checks. Soundness fix;
  no affected Verge datatype.
- `7013e833` — Stop equating or distinguishing `choose` values by predicate
  syntax in compute proofs. Soundness fix.
- `009ab48d` — Preserve sequence-concatenation operand order during computation.
  Interpreter correctness fix.
- `2bbef669` — Compare constructor fields by name rather than source order.
  Interpreter soundness fix.
- `03e89285` — Reject field projection across different enum variants during
  computation. Interpreter soundness fix.
- `047ba89c` — Correct simplification of conditional expressions during
  computation. Interpreter soundness fix.
- `44e26f1f` — Prevent logically atomic updates from escaping into closures.
  Soundness restriction; no affected Verge code.
- `54b37802` — Correct equality handling for quantified expressions during
  computation. Interpreter soundness fix.
- `1ae9604e` — Fix standalone `reveal_strlit` reachability. Compiler crash fix.
- `16875986` — Preserve source types in `SpecFn` lambda values. Soundness fix and
  the direct cause of Verge's number-theory compatibility repair.
- `fc7d32e1` — Publish `vstd 0.0.0-2026-10-04-0306`. Dependency migration.
- `05c65399` — Require tracked ownership for the right input of tracked
  `Map`/`IMap` union. Breaking signature change with no Verge caller.
- `426d8b01` — Support signed `/=` and `%=` with Rust overflow/precondition
  behavior. Additive language support.

## Exhaustive `Spec`/`SpecImpl` Audit

The candidate contains 47 effective
`#[verifier::external_trait_extension(Spec via SpecImpl)]` pairs. Operator and
formatting declarations generated by macros are counted individually.

| Area | Pairs |
| --- | --- |
| Comparison (3) | `PartialEqSpec/PartialEqSpecImpl`, `PartialOrdSpec/PartialOrdSpecImpl`, `OrdSpec/OrdSpecImpl` |
| Conversion (4) | `FromSpec/FromSpecImpl`, `IntoSpec/IntoSpecImpl`, `TryFromSpec/TryFromSpecImpl`, `TryIntoSpec/TryIntoSpecImpl` |
| Indexing (2) | `IndexSpec/IndexSpecImpl`, `SliceIndexSpec/SliceIndexSpecImpl` |
| Iteration (5) | `IteratorSpec/IteratorSpecImpl`, `DoubleEndedIteratorSpec/DoubleEndedIteratorSpecImpl`, `ExactSizeIteratorSpec/ExactSizeIteratorSpecImpl`, `FromIteratorSpec/FromIteratorSpecImpl`, `StepSpec/StepSpecImpl` |
| Formatting (9) | `Binary`, `Debug`, `Display`, `LowerExp`, `LowerHex`, `Octal`, `Pointer`, `UpperExp`, and `UpperHex`, each with its corresponding `Spec` and `SpecImpl` |
| Operators (22) | `Neg`, `Not`, `Add`, `AddAssign`, `Sub`, `SubAssign`, `Mul`, `MulAssign`, `Div`, `DivAssign`, `Rem`, `RemAssign`, `BitAnd`, `BitAndAssign`, `BitOr`, `BitOrAssign`, `BitXor`, `BitXorAssign`, `Shl`, `ShlAssign`, `Shr`, and `ShrAssign`, each with its corresponding `Spec` and `SpecImpl` |
| Range/numeric (2) | `RangeBoundsSpec/RangeBoundsSpecImpl`, `ZeroablePrimitiveSpec/ZeroablePrimitiveSpecImpl` |

No pair was added or removed relative to the previous stable release. The
conversion clients expanded, most notably with blanket identity
`FromSpecImpl<T> for T` and additional integer conversions.

### Candidate client targets

Every concrete or blanket `SpecImpl` target, including macro-generated families,
was compared with Verge's extension traits, implementations, bridges, and
wrappers:

- **Comparison:** `bool`; all primitive signed and unsigned integer types;
  references; tuples of arity 1 through 12; `str`; `[T]`; cross array/slice forms
  (`[T; N]`, `&[T]`, and `[T]` against arrays or slices); `Option<T>`;
  `Vec<T, A>`; and `NonZero<T>`. `NonZero<T>` has partial equality/order clients
  but no `OrdSpecImpl` because of its `Destruct` bound.
- **Conversion:** blanket identity `FromSpecImpl<T> for T`; blanket
  `IntoSpecImpl<U> for T where U: From<T>`; blanket `TryIntoSpecImpl<U> for T
  where U: TryFrom<T>`; `NonZero<T> -> T`; all lossless integer `From` pairs
  listed in `std_specs/convert.rs`; and all generated integer `TryFrom` pairs for
  signed/unsigned and pointer-width combinations.
- **Slice/indexing:** `SliceIndexSpecImpl<[T]>` for `usize`, `Range`,
  `RangeTo`, `RangeFrom`, `RangeToInclusive`, `RangeFull`, and
  `RangeInclusive`; `SliceIndexSpecImpl<str>` for bound-pair and all six range
  forms; `IndexSpecImpl` for slices, arrays, `str`, `Vec<T, A>`, and
  `VecDeque<T, A>` (`usize`).
- **Iteration:** `IteratorSpecImpl` for `&mut I`, `Filter`, `Map`, `Rev`, `Skip`,
  `Take`, `Zip`, slice `Iter`/`IterMut`, `Vec::IntoIter`, `VecDeque::Iter`,
  `str::Chars`, `Range`, `RangeInclusive`, B-tree map `Keys`/`Values`/`Iter`,
  B-tree set `Iter`, hash-map `Keys`/`Values`/`Iter`, and hash-set `Iter`;
  `DoubleEndedIteratorSpecImpl` for `Map`, `Rev`, `Skip`, `Take`,
  `Vec::IntoIter`, and `VecDeque::Iter`; `FromIteratorSpecImpl<T>` for `Vec<T>`;
  and `StepSpecImpl` for every primitive signed and unsigned integer type.
  `ExactSizeIteratorSpecImpl` has no concrete vstd client in this release.
- **Formatting:** the nine extension pairs intentionally have no concrete vstd
  `SpecImpl` clients. Built-in callability instead comes from `fmt_req_all` axioms
  for integers, floats, `bool`, `char`, `&str`, `String`, references, and blanket
  trait support.
- **Operators:** macro-generated clients cover all primitive signed and unsigned
  integers as appropriate. `Neg` covers signed integers; `Not` covers Boolean and
  integer types; arithmetic, assignment, division/remainder, bitwise, and shift
  pairs cover the source-listed integer families with overflow, divisor, and
  shift-count preconditions. `BitXorSpecImpl` additionally covers `bool`, and
  `NonZero<T>` supplies the two `BitOrSpecImpl` forms for primitive and `NonZero`
  right operands. Floating-point operator calls use uninterpreted result
  predicates rather than concrete `SpecImpl` clients.
- **Range/numeric:** `RangeBoundsSpecImpl` targets the six standard range types,
  owned and referenced bound pairs, and the five referenced range forms;
  `ZeroablePrimitiveSpecImpl` targets `char`, `u8`, `u16`, `u32`, `u64`,
  `usize`, `i8`, `i16`, `i32`, `i64`, and `isize`.

External trait specifications that do not use the `Spec`/`SpecImpl` extension
pattern were kept separate from this count. These include `Clone`, `Copy`,
`Default`, `Deref`, `DerefMut`, `IndexMut`, `IntoIterator`, hashing traits,
`Future`, function traits, allocator/marker traits, and float casting.

### Verge shadowing decision

Verge defines only two independent extension pairs:
`ToStringSpec/ToStringSpecImpl` and `FromStrSpec/FromStrSpecImpl`. It also
implements upstream comparison and iterator `SpecImpl` traits for Verge-owned
wrapper types and user types generated through Verge macros. No concrete client
target overlaps an upstream client in a way that creates semantic shadowing.

The candidate does not replace either Verge extension:

- `FromStrSpec` specifies parse results for Verge-supported types; upstream's
  newly reviewed changes do not provide an equivalent model.
- `ToStringSpec` can specify exact returned characters for modeled and custom
  types. Upstream formatting specifies whether formatting calls are admissible,
  but not the mathematical output string.

No Verge extension trait, `assume_specification`, external-body wrapper, or public
model was removed.

## Formatting Probes

Focused probes in `/tmp/verge-verus-format-probe` used the candidate `vstd` and
covered all nine formatting traits, `format!`, `format_args!`, manual `Display`,
manual `Debug`, derived `Debug`, precondition enforcement, and output reasoning.

- The positive probe verified `4` obligations and exercised `Binary`, `Debug`,
  `Display`, `LowerExp`, `LowerHex`, `Octal`, `Pointer`, `UpperExp`, and
  `UpperHex`, plus manual `DisplaySpecImpl`/`DebugSpecImpl` clients and
  `format_args!` consumption.
- A derived `Debug` type without a `DebugSpecImpl` client failed at the formatter
  precondition, demonstrating that Rust derive does not synthesize the Verus
  specification client.
- A custom `DisplaySpecImpl` whose `fmt_req` is `false` failed as expected,
  confirming that the precondition is enforced.
- `assert(format!("{}", 42u32)@ == seq!['4', '2'])` failed as expected. The
  resulting value has no executable or mathematical character-output
  postcondition.

Conclusion: candidate formatting support is a callability/precondition model.
Verge's exact `ToStringSpec` models and intentionally uninterpreted
`debug_format` wrapper remain semantically useful and are not redundant.

## Reference Corpus Refresh

The ignored reference corpus was deleted and rebuilt with Python `3.12` before it
was used for migration analysis.

- **Verus guide:** 159 upstream Markdown files plus
  `TABLE_OF_CONTENTS.md` (160 total); 302 includes resolved. No unresolved guide
  `{{#include ...}}`, `source not available`, or missing-anchor markers remain.
- **Guide source:** candidate commit
  `426d8b01e7ffb910a36c15e1f870ff985bb61eef`. The stable guide refers to missing
  `examples/guide/vstd_example.rs`; the candidate contains
  `pervasive_example.rs`. Processing used a filename alias in a clean temporary
  candidate snapshot, leaving the candidate checkout and user files untouched.
  The upstream broken include was introduced at
  `14978533201c20cfbb227c12eb34b41e173cb448`.
- **Raw vstd corpus:** 117 hosted source pages; zero silently accepted fetch
  failures after retries.
- **Generated vstd Markdown:** 115 pages. `arithmetic/overflow.rs` and
  `prelude.rs` intentionally produce no module page. One upstream rustdoc include
  remains literal in `seq_lib.md`:
  `{{#include ../../../../examples/multiset.rs:sorted_by_leq}}`; this is a vstd
  documentation-generator limitation, not an unresolved Verus-guide include.
- **vstd source provenance:** all 117 hosted pages byte-match rolling
  `origin/main` commit `956d529b98140c68a5d6b9e2bdcdc3db215f7320`
  dated 2026-10-08 01:45:48 UTC; 111 of 117 also byte-match the stable candidate.
  Candidate source, rather than rolling reference pages, was authoritative for
  the compatibility and shadowing audit.

Generated file inventories were compared after deleting old output so obsolete
pages could not survive the refresh.

## Validation

All required candidate-tool checks passed:

| Command | Result |
| --- | --- |
| `verus-release-latest/cargo-verus verify -p verge -- --expand-errors` | `712 verified, 0 errors` |
| `verus-release-latest/cargo-verus build -p verge -- --expand-errors` | `712 verified, 0 errors` |
| `bash verge_macros/run_tests.sh` | dependency `712 verified`; macro project `444 verified`; all integration checks passed |
| `verus-release-latest/cargo-verus verify -p verge_tests -- --expand-errors` | `103 verified, 0 errors`; binary target `0 verified, 0 errors` |
| `verus-release-latest/cargo-verus build -p verge_tests -- --expand-errors` | dependency `712 verified`; tests `103 verified`; binary target `0 verified`; all with `0 errors` |
| `./target/debug/verge_tests` | `78 passed, 0 failed` |

Additional focused evidence:

- Tuple comparison module: `130 verified, 0 errors`.
- String integration module: `73 verified, 0 errors`.
- Copied `playground/const_assertions`: candidate vstd `2060 verified`; project
  `10 verified`; `0 errors`.
- Formatting positive probe: `4 verified, 0 errors`, plus three expected-failure
  negative probes described above.
- `cargo metadata --locked` succeeds for the workspace, nested macro-test
  project, and copied playground. Each resolves exactly one version of every
  Verus source crate and resolves `vstd 0.0.0-2026-10-04-0306`.

`verus-release-latest/cargo-verus fmt --check` is not clean repository-wide: it
reports rustfmt drift in 10 existing, unchanged files under `verge_macros/src/`.
None of the files changed by this upgrade appears in the formatter diff. The
upgrade deliberately does not mass-format unrelated proc-macro sources.

Public API documentation was regenerated for 42 source modules. The normal
generator reports 68 existing undocumented public items and exits nonzero;
`python3 tools/generate_verge_docs.py --no-warn` completes successfully while
reporting the same 68 warnings. Warning suppression is not treated as evidence
that every API is documented. The new crate-private fold helper is documented;
generated changes are retained in `docs/api/nt.md` and `docs/api/str/fmt.md`.

## Changed Surface and Remaining Risks

- Public Verge APIs removed or changed: **none**.
- New internal API: crate-private `factorization_fold_fn` for stable higher-order
  `SpecFn` identity.
- Proof implementations changed: tuple comparison transitivity, number-theory
  factorization/totient/GCD automation, and downstream string regressions.
- Dependency surface changed: `vstd` only; all other Verus source-crate versions
  remain unchanged.
- Documentation changed: regenerated API pages, this changelog, and the internal
  specification-pattern note for named transparent higher-order spec functions.
- Known documentation limitation: one literal vstd rustdoc include remains in
  generated `seq_lib.md`, and the API generator still reports 68 pre-existing
  undocumented items.
- Reference freshness caveat: six fetched vstd pages reflect the 2026-10-08
  rolling source rather than the stable release; candidate source was used for
  all release-specific conclusions.

No blocked semantic migration remains. The branch is ready for human review but
does not modify `verus-release/`, merge into `main`, or remove the upgrade
worktree.
