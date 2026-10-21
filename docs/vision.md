# Vision

Quince is a library of univalent mathematics in Rocq. It re-proves
results from existing formalizations onto a single hierarchy, makes each
theorem's assumptions explicit, and records where each result came from.
It aims to do better than its sources on coherence, on assumption
tracking, and on the provenance record; it does not aim to match their
size.

## Why re-prove instead of import

Each existing univalent library has strengths the others lack and a
weakness the others avoid. Coq-HoTT keeps universe checking on (its
universe-polymorphic library builds without `-type-in-type`), provides
higher inductive types, tracks axioms as hypotheses, and has synthetic
homotopy theory, but its set-level mathematics is thin and
split across three partly overlapping hierarchies. UniMath has breadth
in category theory, algebra, and constructive reals, but builds with
`-type-in-type`, has no higher inductive types, and repeats several
notions in parallel developments. TypeTopology and agda-unimath are
better organized than either, but they are written in Agda. No Rocq
library combines a sound kernel, univalence, set-level breadth, and one
organization; Quince aims to be that library. The literature behind
this assessment is reviewed in [literature.md](literature.md).

Importing would carry the sources' overlapping hierarchies into Quince.
Re-proving each result onto one hierarchy avoids that. The work consists
of faithful translation, comparison of alternative proofs, and uniform
restatement, and the agent result described below suggests that coding
agents can do it.

Quince chooses homotopy type theory for three properties it gives a
library that agents grow. Equivalent structures are equal, so one
theorem serves every presentation of a structure. Proofs carry programs
an agent can run, up to the axioms: Rocq takes univalence and function
extensionality as axioms, so computation stops wherever a term uses
them. Transport along an equivalence replaces re-proving a result for
each presentation. These properties are meant to keep an
agent-built library from filling with duplicates. The choice does not
assume that the foundation makes an agent a better prover.

There is recent, direct evidence that a coding agent can work in this
foundation. Carranza, Liu, Riehl, and Rijke report that an agent
formalized π_3(S^2) ≅ ℤ in agda-unimath over three weeks of prompting,
with no human-written code, and they credit the existing libraries the
agent could read. Section 10 of the
[literature review](literature.md) has the reference.

## Four commitments

Quince commits to four properties. The
[measures of progress](#measures-of-progress) say how each is counted.

1. **One hierarchy.** Every mathematical structure is defined exactly
   once, in one style, as a refinement of one tower that runs from the
   kernel up. There are no parallel developments of the same notion.
   The rule is [standards/hierarchy.md](standards/hierarchy.md).
2. **Audited assumptions.** Every theorem's assumption set is
   reproducible with `Print Assumptions` and published in a generated
   table. The assumptions fall into three groups:
   - hypotheses explicit at the statement: function extensionality,
     univalence, propositional resizing, excluded middle and choice;
   - global axioms in the files allow-listed by
     `scripts/check_standards.py`: the axiomatic reals of `Reals/` and
     the functions of `Analysis/`;
   - the axioms behind Coq-HoTT's higher inductive types, such as the
     path constructor `gqglue` under `Colimits.Quotient`, which
     `Print Assumptions` lists for every theorem that uses quotients.

   `R`'s structure axiom includes decidable trichotomy, which for the
   reals implies LPO, a weak form of excluded middle. A file over `R`
   that takes no `ExcludedMiddle` is constructive relative to that
   axiom, not outright; the same trichotomy is why the Dedekind cuts
   model `R` only under `ExcludedMiddle` (`Numbers/CutsField`).

   The table records which assumptions a theorem uses, not whether
   they are consistent together. Consistency comes from a model of the
   type theory, so the table also names, for each combination, the
   model that justifies it, or says none is known. Coq-HoTT tracks
   axioms but publishes no such table. UniMath turns universe checking
   off for the whole library, so `Print Assumptions` there reports
   every theorem as relying on a collapsed type hierarchy and cannot
   tell which theorems need it.
3. **Provenance as content.** Every result names the sources it was
   proved from. Where two sources prove the same thing, Quince records
   the comparison and which proof it kept, so the record also maps which
   formal libraries prove what. The record is `sources/ledger.md`.
4. **Computational content.** Definitions compute up to the axioms
   of commitment 2. Data ends in `Defined`, propositions in `Qed`, and
   every definition that uses no axiom carries an example that
   reduces. Definitions over the axiomatic reals, and anything
   transported along univalence, cannot reduce, so the measure counts
   axiom-free definitions only. Computing definitions let the library
   serve extraction and applied work as well as proof checking.

## Large, efficient, flexible, coherent

These four words name the library's design goals. Each rests on one or
more of the commitments above:

- **Large** means the concept map, not the file count. The map is
  written ahead of the content and coverage is counted against it.
- **Efficient** means build cost stays flat as the tree grows: opaque
  proofs for propositions, acyclic layers so `make -j` scales, a
  per-file time budget, and no instance chains whose resolution cost
  depends on unrelated imports. Commitment 4 and `standards/portability.md`.
- **Flexible** means a theorem proved once applies everywhere it
  should: unbundled classes over an explicit carrier, so a result about
  `IsLattice A` reaches every lattice-shaped thing in the tree, and
  transport along equivalences for the rest. Commitment 1.
- **Coherent** means one definition per concept, one tower, one record
  of where everything came from. Commitments 1 and 3.

Two further aims are methods rather than commitments. The first is
uniformity that helps agents work in the library: a concrete example for
every definition, canonical statement forms, a machine-readable index,
and a continuous pass that refactors existing files toward the
hierarchy. The second is reach into applied mathematics (probability,
statistics, optimization), the direction the library grows toward in the
long run.

## The trusted base

Quince does not re-prove everything. Higher inductive types need
Coq-HoTT's private-inductive construction and the universe machinery
needs its settings, so a fixed lower part of Coq-HoTT is imported and
trusted. Everything above that line is Quince's to re-prove into its own
hierarchy. The line is drawn in [standards/kernel.md](standards/kernel.md),
and `scripts/check_standards.py` rejects imports from above it.

The standards call that imported part the kernel. It is a trusted
library base, distinct from Rocq's kernel, which checks every proof.
A Quince theorem is trusted in four layers:

1. Rocq's kernel, which checks the proof;
2. Coq-HoTT's private-inductive encodings of higher inductive types,
   whose safe use Rocq's kernel does not check: only the defining module
   may match on a private inductive type;
3. the axioms of commitment 2;
4. the models, on paper, that make those axioms consistent together.

## How work is chosen

The library's table of contents is written before its content. The
[concept map](concept-map.md) lists the subjects Quince intends to cover,
the state of each, and the sources each draws on. Each unit of work
fills a gap in the map. A source is reference material for filling a
gap, not a reason to start work: choosing by source rewards whatever is
cheapest to translate next. The procedure is
[process/selecting-sources.md](process/selecting-sources.md).

## Measures of progress

A session has made progress when one of these numbers moved, and not
otherwise:

| Measure | Method |
| --- | --- |
| Concept-map coverage | Nodes marked present, over nodes listed |
| Single definitions | Structures with exactly one definition in the tree, over structures; the target is all of them |
| Assumption audit coverage | Theorems whose `Print Assumptions` output is in the generated table |
| Computing examples | Axiom-free definitions with an `Example` that reduces, over axiom-free definitions |
| Build cost | Seconds per file and per subject under `make -j`, against the budget in `standards/portability.md` |

The number of files added is not a measure. On 2026-10-16 the automated
batches optimized for it and added about fifty order-theory files (the
2026-10-16 port commits `43c15a5` to `6121963`) on a lattice definition
that the hierarchy rule required to be refounded, which happened on
2026-10-17.

## Non-goals

- Being a drop-in replacement for Coq-HoTT or UniMath. Quince shares
  the kernel with Coq-HoTT and nothing else; results do not transfer
  back.
- Classical mathematics by default. Excluded middle and choice are
  hypotheses, named where used, never global.
- Tactic engineering beyond what the ring and field bridge needs. A
  decision procedure for the ordered field is a gap in the map, not a
  side project.

## Status

On 2026-10-16 the library held about ninety files
(`find theories -name '*.v'` that day): an axiomatic Archimedean ordered
field, twenty-seven statistics theorems, and an order-theory development
translated from UniMath, including DCPOs, bases, Scott topology, and
fixpoint theorems. The order-theory files were correct, but their
lattice layer duplicated a structure the hierarchy rule says to define
once, and their monotone maps kept the source's sigma-type packaging.
Both were refounded by 2026-10-17. The [concept map](concept-map.md)
holds the current state of every subject.
