# Pitfalls: rocq-mcp

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `rocq_start` succeeding but a name unbound, "The reference ... was not
  found", or `Locate` finding nothing. Four causes: the preamble swallows
  errors, so an import of a module not in that directory, or not built,
  drops that line's names silently, and "Compiled library ... makes
  inconsistent assumptions" shows only when `rocq_check` runs the last
  `Require` line; a preamble state is cached by the preamble's text, so
  it misses a lemma rebuilt since; a running server does not see a new
  directory; and a file-and-position start, even with `force_restart`,
  may miss an import just added. `dune build` every module imported,
  start again with `force_restart`, and where the state still lags, test
  the step by editing and building with dune (2026-11-13).
- "The reference ... was not found" for a `Definition` given in
  `rocq_start`'s preamble: the returned state does not keep it. Put only
  imports, scopes, `Section` and `Context` in the preamble, and run
  definitions with `rocq_check` (2026-11-01).
- `rocq_start` by theorem name on a lemma using `Context` variables, "The
  reference th0 was not found", or no goals by position: start from a
  preamble with the variables as explicit arguments (2026-11-02).
- `rocq_start` on a file timing out, `memory_exhausted` or "Stack
  overflow": it checks the whole file, so a slow or broken proof anywhere
  in it, or an `Example ... := idpath` on numbers near `16⁸` in unary
  `nat`, stops it. Start from a preamble with the file's text up to the
  target, and run the statement with `rocq_check`. The server refuses
  paths outside the repository; a scratch copy goes in `_scratch/`,
  which dune skips, and is deleted before committing (2026-11-13).
- `memory_exhausted`, or a compile over 4 GB, on a `Drel` built by
  `drel_and` from `Defined` parts and checked against a named
  `Definition` of the relation: `Qed` parts, an unfolded statement and
  `drel_equiv` with an `idmap` iff bring it to 2 GB, which a 2 GB cap
  still kills (2026-10-31).
- `rocq_query` with several commands returning only one error: it stops
  at the first that fails. Query unsure names in a call of their own;
  where `About` prints hundreds of universe names (25,000 characters for
  one lemma), use `Check`, or read the `Context` and the variables the
  lemma uses (2026-10-31).
- `rocq_step_multi` or `rocq_check` output of tens of thousands of
  tokens: `rocq_step_multi` prints all goals with the whole context per
  success, and each `rocq_check` success that finishes a proof prints
  every command since `rocq_start`. Try candidates one at a time with
  `rocq_check`, as `first [ tac | fail 0 "tag" ]`, and after a dozen
  definitions write them to a copy and start from its end (2026-10-29).
- `rocq_check` failing after part of its body ran: its
  `last_valid_state_id` may sit inside a `{` the body opened. Restart
  from the state before the body (2026-10-21).
- The `rocq-search` skill: `Search (Rabs (_ _ - _ _) <= _)`, "Unknown
  interpretation for notation "_ - _"", or "The reference
  Quince.Reals.Axioms.Rabs was not found": the search opens no Quince
  scope, and names need their defining module (`Locate Rabs` gives
  `Quince.Reals.Abs.Rabs`). Search by constants instead, `Search
  Quince.Analysis.Derivatives.derivable_pt_lim Quince.Reals.Abs.Rabs`, and
  pass `--lines 3000` with a grep for `^Module.name:` to list only names
  (2026-11-13).
