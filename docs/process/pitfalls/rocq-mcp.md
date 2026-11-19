# Pitfalls: rocq-mcp

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `rocq_start` succeeding but a name unbound, "The reference ... was not
  found" (for a lemma, a `Definition` or a section variable such as
  `th0`), or `Locate` finding nothing. The causes, and what to do:
  - The preamble swallows errors: an import of a module not in that
    directory, or not built, drops that line's names silently, and
    "Compiled library ... makes inconsistent assumptions" shows only when
    `rocq_check` runs the last `Require` line. `dune build` every module
    imported.
  - A state is stale: a preamble state is cached by the preamble's text,
    so it misses a lemma rebuilt since; a running server does not see a
    new directory; and a file-and-position start, even with
    `force_restart`, may miss an import just added. Start again with
    `force_restart`, and where the state still lags, test the step by
    editing and building with dune.
  - A `Definition` in the preamble: the returned state does not keep it.
    Put only imports, scopes, `Section` and `Context` there, and run
    definitions with `rocq_check`.
  - A start by theorem name, or by position, on a lemma using `Context`
    variables: they are unbound, or there are no goals. Start from a
    preamble with the variables as explicit arguments.
  (2026-11-13)
- `rocq_start` or `rocq_check` timing out, `memory_exhausted` or "Stack
  overflow". The causes, and what to do:
  - A start on a file checks the whole file, so a slow or broken proof
    anywhere in it, or an `Example ... := idpath` on numbers near `16⁸`
    in unary `nat`, stops every call on that file. Start from a preamble
    with the file's text up to the target, and run the statement with
    `rocq_check`. The server refuses paths outside the repository; a
    scratch copy goes in `_scratch/`, which dune skips, and is deleted
    before committing (2026-11-13).
  - The step itself runs out of memory, as a compile killed with status
    137 does: do not retry it unchanged. A `Drel` built by `drel_and`
    from `Defined` parts and checked against a named `Definition` of the
    relation took over 4 GB; `Qed` parts, an unfolded statement and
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
