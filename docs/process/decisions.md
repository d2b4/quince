# Owner decisions

Requests and decisions from the owner that change what the process
takes next, recorded on the day they arrive, so that a later session
finds them in the repository. The work they ask for is listed where
selection finds it (the concept map's open gaps, or
[selecting-sources.md](selecting-sources.md)); this file keeps the
request as it was made.

## 2026-11-17: a `positivity` tactic

Relayed by another session, with the owner's approval of the proposal
as written: "add the two files, register a hint beside each sign lemma,
and use the tactic in new proofs"; rewriting old proofs is optional.

- `positivity` proves `0 < e`, `0 ≤ e` and `e <> 0` over `R`, in place
  of hand-built chains of `Rmult_lt_0_compat`, `Rinv_pos` and
  `Rmult_le_pos`. The proposal counted, at `5d455e60`, 6,089 of 173,253
  tactic sentences naming a sign or nonzero lemma, 1,483 of them nesting
  two or more.
- Two files, written and tested outside the repository at `5d455e60`:
  `theories/Reals/Positivity.v` (the tactic, four lemmas, hints for
  `Rabs`, `INR`, `pow`, `Rmin`) and `theories/Analysis/PositivityFunctions.v`
  (hints for `exp`, `sqrt`, `Rpower`, `sum_fin`, `fsum`, and `linarith`
  as the last resort). They import no Stdlib module and use no
  `Prop`-valued equality. Their header, the credit to Mathlib's
  `positivity` and the ledger row are checked against Quince's rules
  when they are copied in.
- The tactic applies `Rlt_neq` and `Rlt_neq_neg` of `Reals/Order`: keep
  both when step (4) of "No proof through Rocq Stdlib's `Prop`" deletes
  that file's `Prop` parts.
- A hint is registered beside each sign lemma, in the lemma's file,
  which then imports `Reals/Positivity`: `#[export] Hint Resolve
  exp_pos : positivity.` for a lemma without premises, and `#[export]
  Hint Extern 1 (lt zero (pow _ _)) => simple apply pow_lt; positivity
  : positivity.` for one with sign premises. The trial met these without
  a hint: `pi_pos` (`Analysis/Pi`), `rind_nonneg`
  (`Measure/IndicatorReal`), `expectation_nonneg`
  (`Probability/LebesgueExpectation`), `std_normal_pos`
  (`Probability/NormalDensity`), `softmax_Z_pos` and `softmax_nonneg`
  (`MDP/SoftmaxPolicy`), `grid_mesh_pos` (`Differential/DiffeoGrid`),
  `sum_range_nonneg` (`Hierarchy/RangeSum`).
- New proofs use `positivity` for a sign goal; a paragraph in
  `docs/standards/proofs.md` beside the one on `linarith` says so. An
  old proof's hand-built sign fact is replaced when that proof is
  rewritten.
- Limits, from the proposal: it fails on a goal with an unresolved
  term (assert the fact first; no `ltac:(positivity)` inside `refine`);
  it unfolds a `set` variable and no other definition; its `linarith`
  does not instantiate hypotheses.
- Evidence offered: in 40 sampled files it closed 160 of 199 hand-built
  sign facts, compile time unchanged (104.9 s against 105.0 s of CPU).
- Correction of the same day, also approved by the owner: the
  finite-sum hints of `PositivityFunctions` use `apply sum_fin_nonneg`
  and `apply fsum_nonneg` in place of `simple apply`, because a goal's
  sum may reach its monoid by another chain of instances than the
  lemma's, and `simple apply` then fails on a true goal (`0 ≤ fsum (fun
  s => μ s * μ s)` in `MDP/SoftmaxVanish`). The replaced file has the
  fix; with it the trial still closes 160 of 199 sites.

Taken as the open foundation gap "A `positivity` tactic" in the
concept map, before the remaining layers of the `Prop` migration, since
`positivity` closes the `t <> 0` goals `cfield_paths` leaves.

## 2026-11-18: the cut operations opaque, with paths

Relayed by another session, on the question of the backlog line of
2026-11-18 about elaboration over the Dedekind-cut reals: take the
second option. `R0` … `Rinv` become opaque constants, each with a path
to the cut operation it stands for, and the structure is carried along
those paths, as `Rlt` already is. `R` stays `Cut`.

- Why this does not reopen the sealing. The owner's words: "What I
  didn't want was hiding the assumptions behind axioms." On 2026-11-16
  he rejected the cuts sealed behind a module with today's axiom
  signature and a global `ExcludedMiddle`. An opaque constant with a
  path to its definition hides no assumption: it declares no axiom, the
  path states what the constant is, and excluded middle stays a
  hypothesis wherever it is needed.
- What to keep. `audit/allowed-axioms.txt` gains nothing. A file that
  needs the cut operation's definition rewrites along the path, and
  says so.
- Excluded middle is never a global hypothesis (owner, 2026-11-18:
  "Let's make sure also that it's not a global hypothesis"). There is
  no global instance of `ExcludedMiddle`. No `Context` or `Hypothesis`
  binds it across a whole file or library, and no opaque constant or
  path depends on it. Each theorem that needs it takes it as its own
  hypothesis; one that does not, does not. If a section binds it, the
  section holds only theorems that use it.
- Measure as you go. Record the effect on memory and compile time in
  the step's commit message, in particular for `Analysis/PowLimit`. If
  opacity breaks more proofs than giving the unknowns by hand would
  fix, say so in the backlog and wait for the owner.
- Anything that conflicts with the repository, or with a decision
  still standing, is said in the commit message.

Two conflicts, found on the day it arrived (step (11) of the gap's
commit message says how each was met):

- `Rinv` with `Rinv 0 = 0` decides the order, so the cuts' inverse
  takes excluded middle and univalence. An opaque `Rinv` would be an
  opaque constant that depends on excluded middle. `Rinv` stays as it
  was, a transparent definition taking both as hypotheses.
- Steps (1)–(10) of the gap put each file's statements in a
  `Section Classical` with `` Context `{lem : ExcludedMiddle}
  `{ua : Univalence} ``. Rocq gives a section variable only to the
  declarations that use it, so after the section each theorem takes
  excluded middle exactly when it uses it, as the decision asks; but the
  section binds it across the whole file and holds theorems that do not
  use it, which the decision's wording forbids. The backlog has the
  question for the owner; until it is answered, `Fourier/` is not put in
  such a section.

The answer to the second conflict, relayed by another session on
2026-11-18 (the copy of 17:30 was lost when its session ended): the rule
applies to the work already landed. The owner's words, asked again after
steps (6) to (10): "Per theorem, strictly". The `Section Classical` of
steps (1)–(10), which binds `ExcludedMiddle` and `Univalence`, is
replaced by a binding on each theorem that needs excluded middle,
directory by directory, as further steps of the foundation gap, ordered
against the remaining steps as the session judges best. A theorem that
needs only `Univalence` takes only that. New files bind per theorem from
the start (first: `Analysis/ImproperComplex` and
`Complex/CImproperDerivative`, 2026-11-18).

## 2026-11-18: split the reals' structure, so excluded middle is taken only where used

Relayed by another session, with the owner's words: "I don't like what
quince is doing by adding Univalence and ExcludedMiddle everywhere, I
thought this would be only on theorems that needed them." The request,
in summary (the order of its parts approved by the owner the same day):

1. **The problem.** `Reals/Dedekind` (at `497792bc`) projects every law
   of `R` from one structure, `R_structure : IsArchimedeanField R …`,
   built under `` `{ExcludedMiddle} `{Univalence} ``, so even
   `Rplus_comm` takes both; per-theorem binding cannot help while that
   holds. Yet `Numbers/CutsRing`, `CutsOrder`, `CutsOrderAlg`,
   `CutsApartRing` and the other cut files that build the operations and
   their laws name no `ExcludedMiddle`.
2. **The split.** Two layers over the same `R := Cut`. Constructive,
   each lemma taking at most `Univalence` and only where the cuts'
   equality needs it: the commutative ring laws and instances; the
   strict order `Rlt`, its laws and the ordered-ring instances that need
   no decision; apartness and the inverse of an apart element; the
   Archimedean property; limits of Cauchy approximations
   (`Numbers/CutsConstructiveReals`). Classical, taking `ExcludedMiddle`:
   deciding the order (trichotomy, `Rle_lt_dec`, `R_ordered_field`); the
   total `Rinv` with `Rinv 0 = 0`, and `R_decfield`; `completeness` for
   arbitrary bounded sets; `R_archimedean_field`. The classical
   structure is built over the constructive instances, so that the ring
   instances stay convertible.
3. **A check that excluded middle is used.** `scripts/check_assumptions.py`
   fails a headline theorem whose assumptions name
   `ExcludedMiddle.ExcludedMiddle` but not `ExcludedMiddle.LEM`; a
   genuine exception gets an allow-list entry with its reason; tested in
   `test_check_assumptions.py`.
4. **Order**, batched as the session judges: (i) finish the switch:
   `Measure/ShearedPlaneLimit`; `Fourier/`, binding per theorem from the
   start; `Reals/Model`; `Reals/Axioms` and `Completeness` re-exporting
   `Dedekind`; the ten `R` entries leaving `audit/allowed-axioms.txt` and
   the checks. (ii) The split of item 2. (iii) The check of item 3, with
   a backlog line giving how many theorems take excluded middle before
   and after the split and the command that counted them. (iv) Before
   the `Section Classical` blocks of steps (1)–(10) are removed, one
   question to the owner in the backlog, with those counts: many files
   have inner sections whose `Context` names classical definitions
   (`Rabs`, `Rinv`, `IsMeasurableMap` …), so they need excluded middle in
   scope; should every such inner section be dissolved into per-theorem
   bindings, or may one stay when the check of item 3 shows every
   theorem in it uses excluded middle? Until the owner answers, the
   `Section Classical` blocks stay where they are. This changes the
   order of "Per theorem, strictly" above; the rule stands, but the
   rework of the landed sections waits for the split, the counts and the
   answer.
5. **Unchanged:** the opaque operations of step (11), with `Rinv`
   transparent; no axiom; no global instance of `ExcludedMiddle` or
   `Univalence`. If the split leaves excluded middle on nearly as many
   theorems as today, a backlog line says so and the work waits for the
   owner.
6. **Optional.** The out-of-memory instance searches of
   `Statistics/MLENormal`, `BetaLaw` and `GammaLaw` may come from search
   unfolding the transparent `Rinv`; `#[export] Typeclasses Opaque Rinv`
   in `Reals/Dedekind` may stop them, to try when a batch touches them.

## 2026-11-18 (late): the route for the reals, and four process items

Relayed by another session after a review of Quince's status checked
against the repository at `b8ab883e`. It answers the stop clause and the
`Section Classical` question of the split request above; everything not
named here stands (opaque operations, no axioms, no global instances,
the selection order).

1. **The universe pins.** If `Fourier/GaussL2`'s and
   `Measure/ShearedPlaneLimit`'s pins still resist after three more
   batches, stop work on them, record the diagnosis and the options in
   the backlog, and ask the owner. (Both compiled on the cuts in steps
   (15) and (16), the same day.)
2. **The split goes ahead, whatever the count.** The review estimates
   excluded middle will stay on about 93–98% of the theorems over the
   reals (through `linarith`, `Rabs`/`Rmax`/`Rmin`, `Rle` as "less or
   equal", the total `Rinv`); do not stop for that. Try the split in a
   scratch copy first, then land it with the check of item 3 of the split
   request, and record in the backlog, with the command, how many
   theorems take `ExcludedMiddle` and how many take `Univalence`, before
   and after.
3. **Then the constructive route**: excluded middle off the theorems
   over the reals that do not need it, not only off the ring laws. Plan
   it first in `docs/plans/`, piece by piece with a rough cost: a
   constructive `Rle` (the negation of `Rlt` the other way, or inclusion
   of cuts); constructive `Rabs`, `Rmax`, `Rmin`; division by an apart
   element where a statement can take it, the total `Rinv` kept in the
   classical layer; a `linarith` that proves what it can without
   trichotomy. Order the pieces by how many theorems each frees,
   measured as you go; after each lands, record the counts of item 2
   again; if a piece costs far more than planned, say so in the backlog
   and ask the owner before the next.
4. **Dissolve every `Section Classical` block**, answering the split
   request's question: each theorem binds `` `{ExcludedMiddle} `` and
   `` `{Univalence} `` itself, including in inner sections whose
   `Context` names classical definitions. "Per theorem, strictly"
   stands. Do it file by file as the constructive route reaches a file,
   so each file is reworked once, and finish the rest after the route;
   the check of item 3 of the split request guards every binder.
5. **The audit's run time** (`verify.py` at about 520–560 s of 570 s):
   a plain `make build` skips the audit (`@@theories/default`); each
   shard gets its own rule, still built one at a time (`audit/dune`
   explains the 5.9 GB limit), so a timeout keeps the shards that
   finished; shards are cut on a stable key, so a new theorem file does
   not shift every boundary.
6. **One checks batch**: `check_standards.py` catches
   `Monomorphic Axiom`, `Parameter`, `Conjecture` and multi-line Stdlib
   imports; `check_assumptions.py` also audits `Corollary` and
   `Proposition`; the concept map's State cells are validated (the review
   found 13 malformed rows in section 17); try removing `Stdlib` from
   `theories/dune`; each with a fixture in the checks' tests.
7. **Reword the stale statements over `R`**: the map rows that say "no
   `ExcludedMiddle`" for results over `R` (the review counted 41) and
   `README.md` lines 36–39, stating what each theorem takes today,
   within the gap's batches.
8. **The import rule** (pending since 2026-11-06): an import names a
   module the file uses. Remove an import only when nothing in the file
   uses it; no more pruning of imports that are used.

## 2026-11-18 (late): addendum, stable goals before rewrites

An addendum to item 3 above, suggested by the monitoring session and
approved by the owner; it changes what the route's plan assesses first.

1. **The idea.** (a) `¬¬(P + ¬P)` holds without axioms, so a proof of a
   stable goal (`¬¬G -> G`; negations are stable) may case-split on
   `P + ¬P` with no `ExcludedMiddle`. (b) The reals' `≤` and `=` can be
   stable: today `Rle x y := (Rlt x y) + (x = y)` (`Reals/Dedekind`),
   which is not; `Numbers/CutsOrder.cut_le` (inclusion of lower cuts) is,
   for located cuts, equivalent to `¬(y < x)`; equality of cuts is tight
   (`¬(x < y)` and `¬(y < x)` give `x = y` by locatedness, univalence
   only for the cuts' equality). With `≤` as `cut_le` or `¬(y < x)`, a
   theorem concluding an inequality or an equality may use trichotomy,
   `Rabs` by cases and a `linarith` that negates its goal without
   `ExcludedMiddle`, through a lemma such as
   `stable_trichotomy : Stable G -> ((x < y) + (x = y) + (y < x) -> G) -> G`
   or a tactic around it.
2. **What the plan assesses first**, before the rewrites of `Rabs`,
   `Rmax`, `Rmin`, division and `linarith`: count, with the command, how
   many theorems taking `ExcludedMiddle` conclude `≤`, `=` or another
   stable statement, and how many conclude something positive (`<`,
   apartness, a disjunction, an existence); trial, in a scratch copy, a
   stable `Rle`, the tightness lemma, a stable trichotomy lemma or
   tactic, and `linarith` under it on a stable goal; convert a handful of
   theorems of a file that uses the reals heavily and record whether they
   drop `ExcludedMiddle`. Then order the pieces of item 3 by these
   counts; the rewrites are needed only where positive conclusions use
   them.
3. **Changing `Rle`'s definition is part of the split**, tried in the
   split's scratch trial. If a stable `Rle` breaks more than a mechanical
   rewrite can fix, record what breaks and how much in the backlog, keep
   `Rle` as it is, and ask the owner.
4. **Not asked now:** naming weaker principles (LPO, for example) for
   the positive theorems that remain; note candidates in the plan.

## 2026-11-19: pause the constructive route; dissolve the sections; a `PropExt` trial

Relayed by another session on 2026-11-19, with the owner's words,
answering the backlog's two questions of that day on the constructive
route ([the plan](../plans/reals-constructive-route.md), "Piece 0: the
trial" and "Piece 3, the measurement"):

1. **Pause the constructive route after piece 1.** The measured gains are small:
   - `Rabs` and `Rinv` together free at most 94 theorems directly;
   - division by a positive element frees at most 7 of the 407 statements that apply `R_inv`;
   - `linarith` on stable goals frees at most 9;
   - the stable `Rle` frees none by itself.

   Analysis stays classical, with excluded middle stated per theorem. `Rle` stays `lt_or_eq`, so the three questions of the stable-`Rle` trial need no answer.
   - Record the final counts in the plan.
   - Mark the plan paused, with its measurements, so it can be taken up again.
   - Keep the check that excluded middle is used (step (19)).
2. **Dissolve the remaining `Section Classical` blocks now,** not "after the route": each theorem binds `` `{ExcludedMiddle} `` and `` `{Univalence} `` itself, per theorem, as decided on 2026-11-18 (late), item 4.
   - You judge the batching.
   - The check of step (19) guards every binder.
3. **A scratch trial: `PropExt` and `Funext` in place of `Univalence`.** `Univalence` is on 2,820 theorems only because equality of cuts uses `path_iff_hprop`, which Coq-HoTT proves only under `Univalence` (`HoTT/Universes/TruncType.v`, line 156), together with `path_forall`.
   - Try a hypothesis class for propositional extensionality, say `PropExt`, with an instance from `Univalence` so that Coq-HoTT's results still connect.
   - Have `path_cut` (`Numbers/Cuts.v`) take `PropExt` and `Funext` instead of `Univalence`, and let the change spread by inference.
   - Count, with the command, the theorems that take `Univalence`, `PropExt` and `Funext`, before and after.
   - If the change is mechanical, land it. If not, record what breaks in the backlog and ask the owner.
   - It is a hypothesis class, not an axiom, and no global instance.
4. **Unchanged:**
   - no axioms;
   - no global instances;
   - opaque operations;
   - the selection order;
   - the audit fix, the checks batch, the stale wording and the import rule of 2026-11-18 (late), items 5–8.

Recorded on landing: the plan is marked paused with the counts at
`6d1d2a26`; the gap's entry in the concept map lists what is left; the
two backlog lines of 2026-11-19 for the owner are answered and removed.

## 2026-11-19: write so that a change elsewhere needs no edit

Relayed by another session on 2026-11-19 to Quince and Loquat alike,
and checked against the saved full text. The owner's words: "I'm
noticing a lot of effort spent on trivial bookkeeping updates and I'd
like to encourage favoring ways of writing things that do not require
maintenance as other parts of the codebase change." The relayed evidence
for Quince: 93 of 1,849 file edits since 2026-11-18 12:00 changed four
lines or fewer, mostly concept-map step lines and ledger rows.

1. **The rule, standing from the next batch.** Write things so that a
   change elsewhere does not require editing them.
   - A file states facts about itself, not about other files. A header
     says what the file proves, where its content comes from (source
     and license), and its layer; not which files import or re-export
     it, which file it was folded from beyond provenance, where else the
     same content lives, or which check reads it.
   - A derivable fact (who imports a file; counts of entries, lines or
     theorems; lists of paths the tree determines) is computed by a
     script, not written by hand. A check that needs such a list derives
     it; a human who needs one has a script print it.
   - No counts in hand-kept lists or headings. If a count matters, a
     script reports it.
   - Reviews raise no defect for a stale derivable reference: they
     delete it in the batch at hand, and a review whose only finding was
     that counts as empty.
2. **Existing references are removed when touched, with no sweep.** A
   batch that edits a file removes that file's derivable
   cross-references and hand-kept counts.
3. **The source ledger, generated rather than kept by hand.** Each
   file's header becomes the single source of its provenance (source,
   pinned commit, license and kind), and a script in `make verify`
   generates the ledger from the headers or checks it against them.
   Planned and trialled first in a scratch copy: can every ledger row be
   read from, or moved into, its file's header, and which rows carry
   information with no place in a header? Landed if mechanical;
   otherwise what does not fit goes to the backlog for the owner. No row
   of the ledger's licensing content is lost. One or two batches, when a
   session judges.
4. **Not changed:** the licensing rule, the audit, the checks'
   strictness, and the order of work.

Recorded in [file-layout.md](../standards/file-layout.md) (headers),
[reviewing.md](reviewing.md) and
[review-checklist.md](review-checklist.md). No conflict found with a
standing decision.

## 2026-11-19: unwind the `PropExt` trial

Relayed by another session on 2026-11-19, with the owner's words,
answering the backlog's question of that day on the `PropExt` trial
(step (26) of the gap "The Dedekind cuts as the reals", `bde7d5eb`):
unwind it.

1. **Why.** The trial's result is useful, but carrying it costs more than it gives.
   - It narrows 20 internal theorems about cuts. With `Reals/Dedekind` on `Univalence`, none of the theorems over `R` gain.
   - It leaves a hypothesis class used by one layer; a second convention, with the cut files on `PropExt` and `Funext` and everything above them on `Univalence`; and a re-export that a downstream file must not miss, with its pitfall entry. That is upkeep, against the owner's rule of today.
   - Taking the narrow hypothesis up to the reals (choices (a) and (b)) would be a workaround for the clash of two `Funext` instances, and would only relabel the hypothesis. So the reals keep `Univalence`: choice (c).
2. **What to do, in one batch:**
   - return `Numbers/Cuts*.v` to `Univalence` as before step (26); `ishset_cut` may keep its new proof if it needs no extra hypothesis;
   - remove `theories/Hierarchy/PropExt.v`, the re-export from `Numbers/Cuts`, and the pitfall about instances found only where their module is imported, if it exists only for `PropExt`;
   - restore the headers.
3. **Record the finding once,** in `docs/plans/reals-constructive-route.md` (or the foundation gap's entry), not as a standing item: propositional and function extensionality suffice for the cuts, so `path_cut` and the cuts carry them cleanly. On the reals they clash with a file's own `Funext`, and the strict order needs them one universe up. Revisit only as part of a redesign of the reals, not as a retrofit.
   - Remove the backlog's question for the owner on the trial, since it is answered.
4. **Unchanged:** the pause of the constructive route; the dissolving of `Section Classical` blocks, with theorems binding `Univalence` by name as before; the no-upkeep rule; the ledger trial; the order of work.

Recorded on 2026-11-19, while step (27) (the dissolved sections outside
`Analysis/`, `Reals/` and `Measure/`) was in progress; the unwind is the
batch after it.

## 2026-11-19: the blocked StatsBook rows, and the Gamma function's complex rows

Relayed by another session on 2026-11-19, answering two questions for
the owner in `docs/process/backlog.md`.

1. **The blocked StatsBook rows** (backlog, 2026-11-13: the first seven
   absent rows of `docs/concept-map/06-probability.md`, and the rows
   blocked by the same rule since, such as The mean as minimiser (b) and
   Goodness of fit and maximum log-likelihood (b)). The second choice:
   each result goes in `Probability/`, proved there, with its statement
   taken from Mathlib (statements only, as `licensing.md` allows) or
   written as original. `StatsBook/` keeps its import rule: it may not
   import `Measure/` or `Probability/`.
   - Each blocked row's map line points at the `Probability/` theorem,
     and says the StatProofBook page is not adapted.
   - The rows are taken in the map's order, when selection reaches them,
     not as a batch of their own.
   - If a row's StatProofBook statement has no Mathlib counterpart and
     cannot be written originally without adapting the page, record it
     in the backlog and skip it.
2. **The Gamma function's complex rows** (backlog, 2026-11-12 and
   2026-11-13: (b4b), (d3), (c2c)). The prerequisite row on the first
   route is approved: `Γ` holomorphic on `Re s > 0`, by writing
   `tˢ = Cexp (s ln t)` with `Complex/CExpAdd.Cexp_add` and bounding
   `|eʷ - 1 - w| ≤ |w|² e^|w|` under the integral, as the row before
   (b4b) in `docs/concept-map/05-analysis.md`, taken when selection
   reaches it. (d3) and (c2c) stay blocked until (b4b) lands; their own
   routes are rows for the owner then, if still needed.
   - When this was recorded the map already held that row: (b4a2), with
     (b4a1a) and (b4a1b) under it, split from (b4a) on 2026-11-18 and
     following the hint's lemmas on this route, so no row was added.
3. **Unchanged:** `StatsBook/`'s import rule and `licensing.md`; the
   selection order; everything decided earlier that day.

Recorded on 2026-11-19, in the batch of step (33) of the gap "The
Dedekind cuts as the reals".


## 2026-11-19 (later): narrow the dissolving of sections to the classical block

Relayed by another session on 2026-11-19. Narrowing the dissolving of sections in steps (33) and (34) of the foundation gap "The Dedekind cuts as the reals". The decisions of 2026-11-18 (late), item 4, and of 2026-11-19, item 2, asked for one thing: each theorem binds `` `{ExcludedMiddle} `` and `` `{Univalence} `` itself. They did not ask to move other section variables. Moving every inner section's `Context` onto each declaration, so that `About` stays unchanged, was not asked for and is to be undone.

1. **The rule from now on:**
   - **Remove only the classical block:** the `Section Classical` block, its `Context` over `lem` and `ua`, and its introductory comment.
   - **Bind per declaration:** each declaration that the section gave `lem` or `ua` binds them itself, as now, read from `About` in the build before the change.
   - **Inner sections stay:** inner sections and their `Context`s stay where they are.
   - **The exception:** a `Context` moves onto its declarations only when it names a definition that takes `ExcludedMiddle` or `Univalence` (`Rinv`, completeness, the structure, `IsMeasurableMap` and the like). Then only the classical binders and that `Context` move, not the whole section.
   - **`About` may change in argument order.** `lem` and `ua` may come after the section variables, since they are implicit. The build is the check; fix explicit `@name` uses that break.
   - **The guard:** the check of step (19) still guards every binder.
2. **Revert the moves of steps (33) and (34)** (`1866a540`, `30e26dd6`) in their files:
   - restore each inner section's `Context` that they moved onto declarations, removing those variables from the declarations;
   - restore the call sites inside sections that they made explicit;
   - keep the `Section Classical` block removed, and keep `lem` and `ua` bound per declaration;
   - where a later commit touched a file, keep its change.

   Count with a command, before and after:
   - files;
   - declarations that bind section variables;
   - call sites made explicit.

   Batch it as you judge, and say in each commit message how many files are reverted and how many remain.
3. **Unchanged:**
   - the pause of the constructive route;
   - the unwind of `PropExt`;
   - the no-upkeep rule;
   - the StatsBook and Gamma decisions;
   - the order of work.

Instructions given with it: if anything conflicts with the repository or
with a decision that still stands, the commit message says so; a batch
of steps like (33) or (34) in progress is stopped, what agrees with item
1 kept and the rest reverted.

Recorded on 2026-11-19, in the batch of step (35) of the gap "The
Dedekind cuts as the reals". The batch of step (35) then in progress
(the method of steps (33) and (34) on 199 more files) was stopped
before it landed and reverted whole, since every file of it moved inner
`Context`s.

## 2026-11-19 (later): reviews detect history in the concept map's shared entries

Relayed by another session on 2026-11-19, with the owner's words.

1. **What happened.** The entry for the gap "The Dedekind cuts as the
   reals" has become a log of its steps, now most of
   `docs/concept-map.md`, which planning reads every session.
   - **The rule it breaks:** the map's preamble says the map holds
     current state only, with what changed recorded in commit messages;
     the decision of 2026-11-19 said the gap's entry "lists what is
     left".
   - **Why nothing caught it:** a review reads one section of the map,
     so the shared entries under "Open foundation gaps" and "Known
     defects" are in no review's scope, and the standards check looks
     only at table rows and three phrases.
2. **The review rule,** in [reviewing.md](reviewing.md):
   - **How to look:** every review also reads the map's "Open
     foundation gaps" and "Known defects", whichever section it covers.
   - **What counts as a finding:** an entry there that records past
     steps, counts of work done or dated progress, rather than its goal,
     its current state and what is left.
   - **The fix:** rewrite the entry to that state, in one batch. The
     history stays in the commit messages; it is not moved to another
     file. A pitfall a later session needs goes to the pitfalls or
     standards file where it applies.
3. **The current entry** is a finding of the next review, under this
   rule.
4. **No new script check.** This stays a review rule.
5. **Unchanged:** the gap and its order of work; the narrowing of
   2026-11-19; the review cadence; the no-upkeep rule.

Recorded on 2026-11-19, in the batch of step (54) of the gap. That
batch adds no step to the gap's entry, so as not to lengthen the log
the next review rewrites.


## 2026-11-19 (evening): mechanical refactors, and finishing the classical blocks

Relayed by another session on 2026-11-19, as the owner's decision on mechanical refactors, with how to finish the classical blocks.

1. **Finish the classical blocks in at most two batches.**
   - **The work:** the files that still have a `Section Classical` (`git ls-files 'theories/*.v' | xargs grep -l '^Section Classical\.'`) and the five `Fourier/` sections of the gap's item 2.
   - **The rules:** the narrowing of 2026-11-19 and its exception, unchanged.
   - **A file that resists:** one that cannot be rewritten in those batches keeps its block. List it in the second batch's commit message with the reason, and leave it for one later batch.
   - **The gap's item 3**, the map rows' wording, follows as one batch.
2. **The rule for any later mechanical refactor across many files.**
   - **Do it with a script** committed under `scripts/`. Apply it in a few large batches, not a few files per batch.
   - **Each commit message** gives the files changed and the files skipped, with the reasons.
   - **Hand fixes** for the skipped files follow in one batch.
   - **The commit history** records the steps. The map and the plans record only what is left.
3. **A script from another session.** Another session is drafting a script for the same rewrite, without building Quince. If it arrives before the work is finished, it may be used where it helps; the build is the check. Nobody waits for it.
4. **Unchanged:**
   - the narrowing of 2026-11-19 and its exception;
   - the review rule of 2026-11-19 on the map's shared entries;
   - the order of work after the gap.

Recorded on 2026-11-19, after step (74) of the gap (`f1760bbb`), the last
batch taken a file at a time.


## 2026-11-19 (night): inner sections bind the hypotheses themselves

Relayed by another session on 2026-11-19, as the owner's decision replacing the exception in item 1 of the narrowing of 2026-11-19 (later).

1. **The exception is withdrawn.** No binder of an inner `Context` moves onto declarations any more.
   - **Why:** under `hierarchy_scope`, R's `0`, minus, `Rabs` and its order come through `R_structure`, which takes `ExcludedMiddle` and `Univalence`. So nearly every inner `Context` of the analysis files named such a definition, and the exception took the sections apart, as in `f1760bbb`.
2. **The rule from now on.**
   - **The classical block goes:** remove the `Section Classical` block, its `Context` over `lem` and `ua`, and its comment, as before.
   - **Declarations outside any inner section** bind `lem` and `ua` themselves, as now.
   - **An inner section whose `Context` needs `lem` or `ua`** binds them in its own `Context`, by adding `` `{lem : ExcludedMiddle} `{ua : Univalence} `` (only those it needs) at its start. Its other binders stay where they are, and nothing else in the section changes. Rocq adds a section variable only to the declarations that use it.
   - **The check:** the build is the check. `About` may change only by `lem` and `ua`.
3. **The batch in progress:** redo its files by item 2 before committing. Keep what agrees with item 2; put back any inner binder it moved.
4. **Files already done are left as they are.** Do not revert the moves of the steps before this decision.
5. **Unchanged:**
   - finishing the classical blocks in at most two batches;
   - the rule for mechanical refactors;
   - the order of work.

Recorded on 2026-11-19, in the batch of step (75) of the gap, which it
redid before committing.


## 2026-11-19 (night, later): the classical-block script is deleted

Relayed by another session on 2026-11-19, as the owner's decision.

1. **Delete `scripts/dissolve_classical.py`.** No `Section Classical`
   is left (step (75), `dd6f5a09`), so it has no further use; git
   history keeps it.
2. **Remove its references** in `docs/concept-map.md` (the gap's
   *State*) and `docs/process/pitfalls/builds.md`, keeping the pitfall
   where it helps without the script.
3. **Unchanged:** the rule for mechanical refactors of 2026-11-19
   (evening). A later refactor commits its own script while it runs,
   and deletes it when the refactor is done.

Recorded on 2026-11-19, in the batch that fixes S2-19.

## 2026-11-20: merge the revised guidelines on branch `guidelines`

Relayed by the monitoring session as an owner decision of 2026-11-20:
"merge the revised guidelines on branch `guidelines` (`origin/guidelines`,
commit `bd9d50ae` on main's `09d8ce30`) as your next batch, after the
batch in progress lands." The branch is one commit revising the
development documents and agent guidelines; its message records the
owner's answers to the open questions, which are owner decisions of
2026-11-20 (among them: `decisions.md` becomes open-only, and an owner's
message is recorded first, committed alone as `Decision:`). The budget
rule for refactors was dropped and is not in it.

Steps asked: merge `origin/guidelines` into `main`; where it conflicts
with anything main recorded after `09d8ce30`, keep main's decision or
rule and fold it in under the new structure, dropping neither side; run
`make verify` and push; delete the remote branch `guidelines`; from the
next batch on, start from the reading order in `AGENTS.md`. If a
conflict cannot be resolved without dropping a decision, or the checks
fail for a reason in the merge, abort the merge, push nothing of it, and
write one backlog line under the owner's questions saying what blocked
it.

Conflicts with the repository: main recorded after `09d8ce30` only
`3e8e9345` (S15-18 in `Analysis/`), which edits the concept map's S15-18
entry and a pitfall; a trial merge applied without textual conflict.
