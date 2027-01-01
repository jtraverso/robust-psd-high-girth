# Attribution and source notices

## Original work

Juan Pablo Traverso Gianini is the author of the manuscript and its original
mathematical developments. Original text and figures are licensed under
CC BY 4.0, and original code is licensed under Apache 2.0, as specified in
LICENSE.md. Acknowledgments and the use of artificial intelligence and
computational tools are stated in the manuscript.

The package contains the Preprint 1.0 manuscript and formal companion. A declaration count is not a count of independent new results or a claim
of common authorship of all included source.

## OpenAI Math

The formal source reuses and adapts selected modules from
[OpenAI Math](https://github.com/openai/math), pinned to commit
`a2bbc6fd79ca59f967fa6599169d1e688ca75185`.

The upstream repository's LICENSE at that revision is the Apache License,
Version 2.0 (Git blob `261eeb9e9f8b2b4b0d119366dda99c6fd7d35c64`).
No root NOTICE file was present at that revision. The original sources,
mathematical reference sections, and source documentation are preserved under
`05_formalization/source-rank/`. The active compatibility copies are under
`05_formalization/formal/upstream-compat/`.

The file-level original and compatibility hashes are recorded in
`05_formalization/formal/UPSTREAM_COMPAT_MANIFEST.json`; the corresponding
patch records the modifications. All eleven adapted OpenAI source files and the three import-adapted Paper II files now carry prominent file-level modification notices. Original attribution and license information
must remain with those sources. The new internal proof at shift 1/2 does not
turn the upstream mathematical source into an unproved Lean assumption.

The foundational mathematical result on positively shifted matching matrices
is attributed to its source in the manuscript's references. The author's
graph construction and transfer are distinguished from that result.

## Paper II

The reused matching-polytope and powered-PSD development is pinned to
`jtraverso/edmonds-matching-polytope` commit
`77e713e7bc10c748ca9b82ef9815560de33c54c6`.
Its original source and Apache 2.0 license are preserved under
`05_formalization/source-paperii/`. The active compatibility copies and their
file-level changes are identified by
`05_formalization/formal/PAPERII_COMPAT_MANIFEST.json`.

## Lean, Mathlib, and other packages

Lean, Mathlib, and the other packages listed in the pinned Lake manifest retain
their upstream licenses. Their source repositories are dependencies of the
build. Installed compilers, dependency caches, and local compiled objects are
not part of this source distribution.

The compiler pin and all package revisions are preserved in
`05_formalization/formal/lean-toolchain` and
`05_formalization/formal/lake-manifest.json`.
The ordinary logical axioms permitted by the project's audits are
`propext`, `Classical.choice`, and `Quot.sound`.

## Layout and computational records

The layout follows the author's published PSD series, using the Paper II
English layout from `jtraverso/lovasz-theta` commit
`482f0f238829eb2985c1104780abe004c216d920`.
That layout credits the author's earlier Erdős Paper IV series template.

R04's Certo feedback remains in the separate private feedback branch.
The present package links the recorded evidence and does not claim a new
Certo run. No Certo output is trusted as a Lean proof premise.

