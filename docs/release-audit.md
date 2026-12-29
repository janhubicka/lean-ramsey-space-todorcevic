# Release audit — 29 December 2026

This record distinguishes formal theorem fidelity, the trusted proof
environment, and release reproducibility. It is not a claim that every
statement in the reference book has been formalized.

## Mathematical checks

| Subject | Source-facing result / audit |
| --- | --- |
| A.1 of the one-sorted system | Level-indexed realized approximations, separated and coherent; the distinguished zero approximation and surjectivity imply the point sort is nonempty. |
| A.2 | Non-strict prefix lifting suffices. The strict book hypothesis is explicitly accepted by `Finitization.ofProperPrefix`; strictness is separately recorded by `HasProperPrefixA2`. |
| A.3 | The missing nonemptiness conjunct in the implementation variant is derived from A.3(1); the published constructor retains it. |
| A.4 | Two colours are expressed as a subset and its complement; the nonempty witness follows from depth amalgamation. |
| Abstract Ellentuck | `abstractEllentuck_textbook` uses Tychonoff closedness and nonempty basic neighbourhoods. `abstractEllentuck_characterization` supplies both converses. |
| Chapter 4 | Distinct object and reduction sorts; the reduction finitization need not be a quasi-order. `TwoSorted.abstractRamsey_textbook` gives the full packaged conclusion (both equivalences, countable closure and Souslin closure) from Tychonoff closedness of the reduction sort. |
| Projection | `NeighborhoodProjection` requires exact images and coverage of **nonempty basic neighbourhoods**; surjectivity on points alone is not sufficient. The generic transfer uses continuity and openness. |
| Sanity checks | Classical Ellentuck instance, exact reindexing / proper-prefix examples, identity projection, finite-colour corollaries and independent diagonal derivation. |

The non-strict variant in the one-sorted interface is intentional. The
previous description of A.2(3) as literally identical to the proper-prefix
axiom was inaccurate and has been corrected. Existing application
interfaces are unchanged. The two-sorted prefix-lifting convention should
also be compared against the precise notation of Chapter 4 before any
claim of literal theorem-by-theorem correspondence for the entire chapter.

## Proof assurance

- Every production source module (58 with the umbrella) is reachable from
  `RamseySpace.lean`. Optional projection and strict-prefix examples are
  now included, so the complete root is checked rather than selected files.
- The strict source scanner, module graph and 13 parser regression tests
  passed locally. Nine interface audit scripts, including the new public
  API examples, provide 59 directly named axiom reports. They all passed the
  name-by-name parser, allowing only `propext`, `Classical.choice`, and
  `Quot.sound`.
- The environment audit independently examined 1,116 declarations
  originating in Ramsey-space source modules. It found no unexpected
  axioms or unsafe declarations in that imported environment.
- The local recovered-toolchain build checked 1,783 modules in the complete
  import closure. It uses Lean 4.35.0-rc3, the pinned Mathlib source subset
  and a reduced-import recovery environment (not a clean standard Lake
  installation). Some dependency import facades and explicit recovery
  imports differ from their upstream source; the public proof statements
  are unchanged. This evidence is not a substitute for clean pinned Lake CI.

## Reproducibility and API

The committed manifest is derived from the exact pinned Mathlib manifest.
The main workflow restores only dependency packages keyed by the complete
manifest and never root-project proof outputs. It runs all previously
separate transport checks, direct name-by-name reports, and the independent
declaration environment audit. The module-specific workflows have been
consolidated into that gate. Existing theorem names and individual import
paths remain valid. No downstream repository is compelled to change pins.

Before a release tag, require successful clean Lake CI at the release
revision, then perform downstream clean builds (Milliken, successors,
dual trees and boring Milliken) with that immutable pin. Confirm software
citation authorship and archive the exact release with the paper. The
CITATION file uses a collective contributor credit pending author approval.
