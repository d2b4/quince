# Selecting sources

**Pick a source for the capability it adds, not for its size.** Good
candidates are libraries whose statements are set-level (hSet-valued)
and whose proofs are algebraic, because those port mechanically; and
libraries already in a univalent foundation (UniMath, the HoTT Book),
because those port by translation of vocabulary alone.

**Before porting anything from a new source:**

1. Pass the license gate in `docs/standards/licensing.md`: identify
   the license, save its text under `docs/sources/licenses/`, confirm
   it permits derivative work, list its obligations, and give a
   share-alike source its own directory and `LICENSE`. Record all of
   it in `docs/sources/ledger.md` with the date and the URL checked.
   A source that fails the gate is not ported.
2. Pin the upstream commit the port reads from. Record it in the ledger.
   Later ports from the same source may use a newer commit; each file's
   row says which.
3. Choose a batch of 5 to 10 files that span the source's proof styles,
   port them, and write down what was mechanical and what was not. Use
   that to estimate the rest before committing to it.

**Prefer re-proving over importing.** Quince carries its own copy of each
result so the library has one foundation and one build. Only Coq-HoTT
itself is a build dependency.

**Order of preference for the next batch**, by how much each unlocks:

1. Foundation gaps that block many ports (today: transcendental
   functions, finite sums over lists, the constructive rationals' order).
2. Sources in HoTT vocabulary (UniMath, HoTT Book exercises).
3. Set-level sources with ring/field proofs (StatProofBook remainder).
4. Sources needing new tactic support (anything leaning on `lra`,
   `nra`, or measure theory).
