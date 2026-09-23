# Verus Changelog: 0.2026.09.13.671956e → 0.2026.09.20.aef82ed

**Release date**: 2026-09-21
**Candidate source commit**: `aef82eda71838deef4a8cd0260fda6c9504be9b9`
**Commit range**: 21 non-merge commits, 2026-09-14 through 2026-09-20
**Platform archive**: `verus-0.2026.09.20.aef82ed-arm64-macos.zip`
**Archive SHA-256**: `3f89fd250d1e9792ed6d0c7c3ad72c03c02fdbca3f0638987af6e153d69377bc`
**Rust toolchain**: `1.98.1-aarch64-apple-darwin` (`rust-toolchain.toml` channel `1.98.1`)

## Release Discovery and Installation

The official stable release `0.2026.09.20.aef82ed` supersedes Verge's installed
`0.2026.09.13.671956e`. The candidate binary reports the expected version, commit,
platform, and Rust toolchain. The candidate payload is installed only in the ignored
`verus-release-latest/` directory in this worktree; the existing `verus-release/`
directory was not modified.

The release archive contains compiled tools and metadata but does not contain the
source crate directories used by Verge's path patches. Those sources were exported
from the exact tagged commit into the ignored candidate directory. This keeps the
binary, `vstd`, builtin crates, and macro dependencies tied to one source revision.

## Exact Dependency Pins

The candidate source manifests publish these versions:

| Crate | Version |
| --- | --- |
| `vstd` | `0.0.0-2026-09-20-0158` |
| `verus_builtin` | `0.0.0-2026-09-16-0054` |
| `verus_builtin_macros` | `0.0.0-2026-09-20-0158` |
| `verus_state_machines_macros` | `0.0.0-2026-09-06-0133` |
| `verus_syn` | `0.0.0-2026-09-06-0133` |
| `verus_prettyplease` | `0.0.0-2026-09-06-0133` |

`verge_lib`, `verge_tests`, the workspace dependency constraints, and the nested
macro-test project now resolve to these exact versions. Both lockfiles were
regenerated; the unrelated crates.io proc-macro dependency updates are included in
the lockfile refresh.

## Upstream Changes Reviewed

- `4650a31e5` (2026-09-18), iterator cleanup: upstream reorganized the specifications
  for `map`, `filter`, `rev`, `skip`, `take`, `zip`, `find`, `all`, and related methods.
  Verge's current `IteratorSpec` implementations still use the unchanged core
  contract (`remaining`, `will_return_none`, `decrease`, and `peek`). Current Verge
  wrappers for `skip_while` and `take_while` remain necessary because this release
  does not specify those standard iterator types directly.
- `9c4b826c4` and `09371f1d9` (2026-09-18/19), sequence range syntax: Verus and vstd
  gained `Seq` range indexing and migrated their own proofs. Verge still uses the
  equivalent `.subrange(...)` form; no theorem statements or models require changes.
- `7325eeead` (2026-09-16), `char::is_whitespace` is now permitted in specifications.
  Verge already relies on the upstream `vstd::std_specs::char::is_white_space` model,
  and its non-ASCII category model remains distinct and useful.
- `0cd29e078` (2026-09-18), closure parameter patterns: additive compiler support;
  no Verge migration is required.
- `1aaa574eb` (2026-09-15), distinct string literals become provably distinct:
  this strengthens reasoning and does not change any Verge model.
- `a29e88827`, `1814c7d54`, and `d58b3cdfc` fix frontend/interpreter robustness issues;
  no source compatibility work was needed.
- `951667e83` and `5f0930a0b` update the published source-crate versions. These are
  the operationally significant changes for Verge and require synchronized path
  sources, manifests, and lockfiles.
- `aef82eda` updates Verita's Vest 2.0 layout and has no Verge-facing impact.

No upstream change in this range changes the mathematical meaning of a Verge model,
requires a specification rewrite, or supersedes a currently exported Verge API.

## Compatibility Changes

- Updated the three affected Verus dependency manifests and both lockfiles to the
  exact candidate source-crate versions.
- Added `#[verifier::rlimit(20)]` to the downstream `test_trim_ascii` and `test_str_get`
  executable proofs. Under the candidate, both hit the default rlimit of 10 but pass
  unchanged with command-line `--rlimit 20`; the contracts, assertions, and runtime
  behavior are unchanged. This is solver-resource control, not a semantic weakening.
- Regenerated `docs/api/str/chars.md`; the only change is generated item ordering.
- Updated `BUILD.md` and internal test guidance to document candidate archive/source
  layout and narrow resource-limit handling.

## Reference Corpus Refresh

The ignored reference material was refreshed using Python `3.12.13` and the exact
candidate source revision:

- Verus guide: 160 Markdown files including `TABLE_OF_CONTENTS.md`; 302 includes
  resolved and zero unresolved include/source/anchor markers.
- Raw vstd source crawl: 117 `.rs.html` files, with zero fetch failures.
- Generated vstd Markdown: 115 pages. Two source files did not expose extractable
  module items (`arithmetic/overflow.rs.html` and `prelude.rs.html`), matching the
  generator's documented behavior.

The tagged guide retained the old include path `examples/guide/vstd_example.rs` after
the example was renamed to `examples/guide/pervasive_example.rs` by `8707ef267`.
Processing used a temporary alias in the clean candidate snapshot only; no source
or public content was invented, and the final generated guide has no unresolved
markers.

## Validation

- `cargo-verus verify -p verge -- --expand-errors`: `712 verified, 0 errors`.
- `cargo-verus build -p verge -- --expand-errors`: `2,059` vstd obligations and
  `712` Verge obligations verified, zero errors.
- `bash verge_macros/run_tests.sh`: `444 verified, 0 errors`; all macro integration
  tests passed.
- `cargo-verus verify -p verge_tests -- --expand-errors`: `101 verified, 0 errors`.
- `cargo-verus build -p verge_tests -- --expand-errors`: completed successfully.
- `./target/debug/verge_tests`: `78 passed; 0 failed`.
- `python3 tools/generate_verge_docs.py` using Python `3.12.13`: 42 module docs
  generated, with the existing 68 undocumented-item warnings caused by known parser
  limitations.
- `git diff --check`: clean.

## Safety Decision

This upgrade is proof-safe and semantically faithful. No precondition, postcondition,
theorem statement, invariant, assumption, external body, or mathematical model was
weakened or changed. No `admit`, new trusted axiom, or verification bypass was added.
The isolated branch is ready for review; integration and synchronization of the
approved payload into `verus-release/` remain intentionally out of scope.
