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

## Follow-up Audit: Formatting and `Spec`/`SpecImpl` Support

**Audit date**: 2026-09-23

### `vstd::std_specs::fmt`

The candidate's `vstd/std_specs/fmt.rs` models the compiler's formatting-argument
plumbing rather than the text produced by formatting. It supplies external trait
extensions for the nine Rust formatting traits: `Binary`, `Debug`, `Display`,
`LowerExp`, `LowerHex`, `Octal`, `Pointer`, `UpperExp`, and `UpperHex`. Each extension
adds a `fmt_req` predicate, and the hidden `rt::Argument::new_*` specifications require
that predicate for every possible `Formatter`. The module also supplies the compiler
stand-ins for `Arguments` and `Argument`, `format_args!` construction, and
`alloc::fmt::format`.

The user-facing behavior was checked with candidate-binary playground probes:

- `playground/fmt_builtin.rs` verifies `format!` for `Display`, `Debug`, binary,
  hexadecimal, octal, exponent, pointer, width, and zero-padding formatting on
  primitive values and references.
- A transient `format_args!` probe also verifies successfully when its `Arguments`
  value is passed to `std::fmt::format`.
- `playground/fmt_custom_derive.rs` intentionally fails: `#[derive(Debug)]` gives a
  custom type Rust's `Debug` implementation but does not provide the vstd
  `DebugSpecImpl` client, so `format!("{:?}", value)` cannot discharge `fmt_req`.
- `playground/fmt_custom_debug_spec.rs` verifies after adding a manual
  `DebugSpecImpl` with a `fmt_req` definition.
- `playground/fmt_custom_spec.rs` verifies a custom `Display` implementation after
  adding `DisplaySpecImpl`; its formatting body is marked `external_body` because
  ordinary formatter-writing operations are not otherwise specified by vstd.
- A transient negative probe confirms that `format!("{}", 42u32)` does not prove the
  resulting string equals `"42"`: `alloc::fmt::format` has no output postcondition and
  the resulting `String` view remains opaque.

Therefore `format!` is usable in verified code for built-ins, and for custom types
once the relevant `SpecImpl` client establishes the `fmt_req` obligation. It is not
an exact string-formatting model: neither built-in nor custom formatting currently
gives Verus the resulting characters. Standard derive macros do not synthesize the
required formatting `SpecImpl` client. The `vstd::std_specs::fmt` namespace is also
distinct from Verge's `verge::str::fmt`; the two modules are complementary rather
than competing replacements.

### Exhaustive `Spec`/`SpecImpl` inventory

The candidate source contains 47 `external_trait_extension` pairs, including pairs
introduced through the operator and formatting macros:

| Area | `Spec`/`SpecImpl` pairs |
| --- | --- |
| Comparison | `PartialEq`, `PartialOrd`, `Ord` |
| Conversion | `From`, `Into`, `TryFrom`, `TryInto` |
| Indexing | `Index`, `SliceIndex` |
| Iteration | `Iterator`, `DoubleEndedIterator`, `ExactSizeIterator`, `FromIterator`, `Step` |
| Formatting | `Binary`, `Debug`, `Display`, `LowerExp`, `LowerHex`, `Octal`, `Pointer`, `UpperExp`, `UpperHex` |
| Operators | `Neg`, `Not`, `Add`, `AddAssign`, `Sub`, `SubAssign`, `Mul`, `MulAssign`, `Div`, `DivAssign`, `Rem`, `RemAssign`, `BitAnd`, `BitAndAssign`, `BitOr`, `BitOrAssign`, `BitXor`, `BitXorAssign`, `Shl`, `ShlAssign`, `Shr`, `ShrAssign` |
| Range and numeric support | `RangeBounds`, `ZeroablePrimitive` |

The corresponding client implementations cover primitive arithmetic and conversions,
references, tuples, arrays, slices, `Option`, `Vec`, `VecDeque`, `NonZero`, strings,
standard iterator adapters and containers, ranges, and slice/indexing forms. The
operator source uses macro-generated implementations for the integer families and
keeps floating-point operation results uninterpreted where Rust does not promise
determinism. The formatting pairs define the extension traits but intentionally have
no vstd concrete `SpecImpl` clients; their built-in support comes from the
`fmt_req_all` axioms for primitive types, `str`, `String`, and references.

The audit also separated external trait specifications that do **not** use the
`Spec`/`SpecImpl` extension pattern, including `Clone`, `Copy`, `Default`, `Deref`,
`DerefMut`, `IndexMut`, `IntoIterator`, `Hash`, `Hasher`, `BuildHasher`, `Future`,
function traits, allocator/marker traits, and the float-cast interface. The internal
`ContainsSpec` range model is likewise not an external trait extension.

### Verge shadowing result

Verge adds two distinct extension pairs, `ToStringSpec`/`ToStringSpecImpl` and
`FromStrSpec`/`FromStrSpecImpl`. Verge also consumes vstd's `IteratorSpecImpl`,
`DoubleEndedIteratorSpecImpl`, `PartialEqSpecImpl`, `PartialOrdSpecImpl`, and
`OrdSpecImpl`, but its implementations target Verge-owned iterator wrapper types or
user-defined types generated by the Verge derive macros. The candidate vstd clients
target standard-library types and standard containers/adapters; no concrete client
target overlaps were found. The full previously reported Verge, macro, and runtime
suites remain green.

The audit therefore found no trait-model shadowing to remove. Verge's exact
`ToString` character models and deliberately uninterpreted `debug_format` result
remain necessary because the new vstd formatter support proves argument admissibility,
not formatted output.
