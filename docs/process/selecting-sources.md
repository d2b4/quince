# Selecting work

**Choose work by finding a gap in the [concept map](../concept-map.md),
not by picking a source.** A session picks the next node of the map to
fill, reads the sources that node names, and ports or re-proves onto
Quince's hierarchy. A source is reference material for filling a gap;
it does not decide which gap comes next.

## Choosing the next gap

Take the highest item in this order that is not blocked:

0. **The citation sweep, until its high-risk files are swept.** By the
   owner's decision of 2026-11-07, no new porting starts until the
   library's formal statements have been checked against the numbered
   results they cite. The check is the one in
   [review-checklist.md](review-checklist.md): a cited theorem, lemma,
   proposition or equation is stated as cited, or the docstring, header
   and ledger row name each difference (a hypothesis added or a proof
   step assumed, a weaker conclusion, a special case, one step of a
   proof), read in the source, not recalled. The sweep's steps:
   (1) fix the case that prompted it, `Differential/DifferentiableDependence`,
   and give it a nonlinear example; (2) write the check into the review
   checklist and [reviewing.md](reviewing.md); (3) sweep the high-risk
   files, first those behind present map rows that were split, then those
   whose ledger row mentions a hypothesis, recording one verdict per file
   (matches; differs and says so; overstated, fixed by rewording; wrong
   result or page; source unread) in the section's file under
   [citation-sweep/](../sources/citation-sweep.md), and timing the first
   batch; (4) report the counts per verdict to the owner. A sweep batch
   is one map section's high-risk files, or as many as one session lands.
   Reviews and known defects wait until the high-risk files are swept;
   after that the rest of the sweep goes by section, one sweep batch
   between every two other batches. By the owner's decision of
   2026-11-07, relayed by another session, each sweep batch also records
   what the literature it reads holds that the library lacks: (i) where a
   verdict is "differs, says so" or "overstated, reworded", the parts of
   the cited result the file does not prove become an absent map row next
   to the row they belong to, or a split of it (for Teschl's Theorem 2.10:
   continuity of the derivative, dependence on the initial time, joint
   `Cᵏ`, and `k > 1`); (ii) results near a cited one, in the section
   already read for the citation and nowhere else, go one line each
   (locator, one-line statement, the map node it would extend) into the
   candidates of the section's file under
   [citation-sweep/](../sources/citation-sweep.md),
   unranked and without a library search. Candidates are not map rows.
   After the high-risk files are swept, one batch sorts them: it searches
   the library for each, drops what is out of scope, and proposes map
   rows; the owner approves rows that open new topics, and extensions of
   existing rows follow the map's usual rules. That sort landed in batch
   106 (2026-11-11); its proposed rows are listed in
   [citation-sweep.md](../sources/citation-sweep.md), and candidates
   recorded after it wait, unmarked, for a later sort. The verdicts recorded
   before batch 22 got their remainders under (i) in the back-fill batch
   of 2026-11-11 (batch 101); step (4)'s report is the Report section of
   [citation-sweep.md](../sources/citation-sweep.md) (2026-11-11).
   The audit of [reviewing.md](reviewing.md) is not held back with the
   reviews: from `4c197fbb` on, one file is audited per five qualifying
   commits, sweep batches included, in whichever batch comes next.
   Since batch 209 (2026-11-13) every file has a verdict, so the check
   that held porting back is done; what remains of the sweep is the
   later sort of the candidates recorded after batch 106 (453 on that
   day), as one sweep batch, or several if one session cannot land it,
   each still between two other batches. Remove this item when the
   sort lands.
1. **A review, when one is due** ([reviewing.md](reviewing.md)). It
   reads one landed section of the map and records its findings as
   known defects; it edits no `.v` file.
2. **A coherence defect.** A structure defined twice, a bundled
   definition where the [hierarchy standard](../standards/hierarchy.md)
   wants an unbundled one, a file naming a declaration from above the
   [kernel line](../standards/kernel.md), or any other finding a review
   recorded. These come first because every file added on top of a
   defect makes it costlier to fix. The concept map lists them under
   "Known defects".
3. **A foundation gap that blocks several map nodes.** The concept
   map lists the open ones under "Open foundation gaps". The operation
   classes, the rationals' order, finite sums and the transcendental
   stubs all landed on 2026-10-17.
4. **The next unfilled node of the map in its listed order**, where
   the node's prerequisites are present.
   Since 2026-10-21, by the owner's decision of that day, the absent
   nodes that [the Coq-HoTT inventory](../sources/coq-hott-inventory.md)
   lists come before every other absent node, in the inventory's order
   (its prerequisites first). Reviews, defects and foundation gaps still
   come before them. Remove this clause when the last of them lands.
   The rows marked "owner decision 2026-10-22" and then those marked
   "synthetic homotopy decision 2026-10-22" (section 31) came next, by
   the owner's decisions of that day; the last of section 31's landed
   on 2026-10-23.
   Since 2026-10-23, by the owner's decision of that day on the kernel
   line (the closed core, [kernel.md](../standards/kernel.md)), the
   absent rows marked "closed-core decision 2026-10-23" (section 32,
   [32-coq-hott-outside-core.md](../concept-map/32-coq-hott-outside-core.md))
   come after the inventory's nodes and before every other absent node, in
   their listed order. Remove this part of the clause when the last of
   them lands.

When the chosen node's map row links a hint in [docs/hints/](../hints/README.md), read the hint before writing the plan.

A node is blocked when a prerequisite node is absent or when the backlog
records a tooling obstacle for it. Record a newly found blocker as a
dated backlog line and take the next node instead.

## Using a source for a gap

Before porting from a source for the first time:

1. Pass the license gate in `docs/standards/licensing.md`: identify
   the license, save its text under `docs/sources/licenses/`, confirm
   it permits derivative work, list its obligations, and give a
   share-alike source its own directory and `LICENSE`. Record all of
   it in the source's own file under `docs/sources/ledger/`, with the
   date and the URL checked, and list the file in the index
   `docs/sources/ledger.md`.
   A source that fails the gate is not ported.
2. Pin the upstream commit the port reads from. Record it in the ledger.
   Later ports from the same source may use a newer commit; each file's
   row says which.
3. Read the whole upstream module before writing, and read the
   corresponding Quince files, so the port lands on the existing
   definitions rather than beside them.

When two sources cover the same node, port the one whose definitions
are closest to Quince's hierarchy, then prove agreement with the other
where the notions differ. Record which was kept and why in the ledger
section for the node.

**Prefer re-proving over importing.** Quince carries its own copy of
every result above the kernel line so the library has one hierarchy and
one build. The exception is the kernel itself, which is imported and
trusted.

## Sizing a batch

A batch is one map node, one coherence defect class (fixed across
the whole library, [reviewing.md](reviewing.md)) or one review,
whichever the order above selects. It is not a count of files. A node
that needs more than about ten files is split into sub-nodes in the map
before work starts, so each session lands a whole node.

## Why

Selecting by source, which this document did until 2026-10-16, rewards
whatever is cheapest to translate next. On 2026-10-16 the automated
batches under that rule added about fifty order-theory files (the
2026-10-16 port commits `43c15a5` to `6121963`). The files were correct
and well-formed, but they were built on a lattice definition that the
hierarchy standard required to be refounded (done 2026-10-17), and the
foundation gaps that block the statistics line were not started.
Selecting by map means the concept map decides the library's shape in
advance, instead of the order in which sources happen to be cheap.
