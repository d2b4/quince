# Pitfalls: linarith

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `linarith`, "no certificate" (or "no certificate from the order
  hypotheses"), on a fact or goal that is an order fact only up to
  conversion. It does not read these as `<` or `≤`: `na : Rlt a 0` from a
  `destruct` on `a ≤ 0`, and a goal such as `lower cut_zero q`, take
  `change (a < 0) in na` or `change (q < 0)`; the beta-redex `pose proof
  t.2` gives for `t : Qpos` takes a cast, `pose proof (t.2 : 0 < t.1)`;
  `c.2 : 0 ≤ c.1` for `c : nonneg_real` goes in a term,
  `Rplus_le_0_compat _ _ c.2 IH`; a goal holding beta-redexes `(fun s =>
  …) y`, as one built from `Riemann_integrable_minus` does, takes `cbn
  beta` first. Over `R`, `Rle` is `Rlt x y + (x = y)`, and the goal that
  `left` (or `apply inl`) leaves on `x ≤ y` is not one it reads: `assert
  (h : x < y) by linarith` and give `exact (inl h)` (2026-11-17).
- `linarith`, "no certificate", with one term spelled two ways (atoms).
  Atoms are compared up to beta and conversion only when their heads are
  the same, so these are two atoms each: a `set` variable and the term it
  names (a hypothesis proved or destructed after `set (y := e)` still
  names `e`, and `fold y in h` can miss it); one term with binder types
  `fp_outcome (sign_space n)` and `Fin n -> Bool`; `fun j : Fin n` and the
  `fun j : (fix Fin ...) n` that `cbn` leaves in a `dot` or `sum_fin`
  (`cring_paths` too); a sum over `R` whose monoid instance differs
  between the `set` variable and the hypothesis. `set (x := ...) in *`
  after the `destruct`, or `unfold x in h` on the hypothesis that names
  it, then `change (... x ...) in h` on the other spelling (`change (/ c
  x ≤ S) in q`), and `change` instead of `cbn` (2026-11-19).
- `linarith`, "no certificate", on an inverse: `/ (x * y)` is not `/ x * /
  y`, and `x * / x` is not `1`, since an inverse of a term with atoms is one
  atom. Products are distributed over sums. Give such facts as hypotheses,
  equations proved first by `cfield_paths`, or by `cfield_lra` when each
  nonzero condition is a hypothesis `t <> 0` or `0 < t` (2026-10-22).
- `linarith`, or any `ltac:(tac)` in a term, "no certificate", "Not
  convertible", "No matching clauses for match", on a goal that still holds
  evars. `ltac:` runs before the term around it is unified, so its goal has
  evars (`0 ≤ ?y`, `b <> ?j`) and may not see the surrounding hypotheses:
  `hz a (inl ltac:(linarith))` fails where `assert (l : a ≤ - pi) by
  linarith` then `hz a (inl l)` succeeds. Give the arguments, `assert` the
  fact first, cast the goal (`(ltac:(linarith) : 0 < 1 - v)`), or `apply
  lemma; [.. | linarith]`. The same in a function written inside `refine
  (tr (fun x => ...; ...))`: its `Plus`, `Mult` and `One` are shelved evars
  that print as the usual operations; `pose (h := (fun x => ...) : X -> R)`
  first, then `refine (tr (h; ...)); unfold h` (2026-11-07).
- `linarith` running out of memory or timing out, status 137, in a proof
  with fifty or so order facts: it reads every hypothesis. Before the
  closing steps, `clear - h1 h2 ...` to the dozen needed; in a large context
  prefer `Rle_trans` chains to `ltac:(linarith)` (2026-10-30).
- `linarith` builds a term that `Qed` rejects, "Illegal application", after
  `generalize t h`: `h` stays in the context with `t` in its type. `revert
  h. generalize t.` instead (2026-10-22).
- `linarith` (also `lra`, `cfield_lra`) and a section's hypotheses, two
  ways. "Attempt to save an incomplete proof" once a section's `Let H : 0
  < x := ...` binds `` `{ua : Univalence} `` itself: the `Let` is now a
  function of `ua`, not a hypothesis the tactic reads. Add `pose proof H.`
  at the proof's start, for only the `Let`s the proof needs: a `pose
  proof` of one it does not need makes the lemma take that `Let`'s section
  variables, and callers break. Conversely, a lemma whose `About` binds a
  section hypothesis its proof never names (`0 < n` binding two unrelated
  order hypotheses): the proof term `linarith` builds names every order
  hypothesis in the context, so the section gave the lemma each of them.
  When such a hypothesis leaves a `Context`, bind it on the lemma as well,
  or the lemma loses a binder its callers pass (2026-11-19).
- `linarith: no certificate` on a goal that is plainly linear, where a
  vector difference appears both in a hypothesis from a lemma about
  `fvec n` and in one built from a matrix row (`matrix n n` is
  `Fin n -> fvec n`, so its rows elaborate `plus` at `forall _ : Fin n, R`):
  the two `dot (u - v) (u - v)` are different atoms, though convertible.
  `Set Printing All` shows the type arguments. Close the step with
  `exact`/`refine` on the lemma, which unifies up to conversion, as
  `LipschitzC1.rows_bounded_near` does (2026-11-20).
- **`linarith` hangs, or a build is killed for memory, on a hypothesis
  with `of_Q q` for a variable `q`.** `linarith` reads `of_Q c` as the
  rational constant `c` and computes with it, so an opaque `q` runs
  away; even `of_Q q < x + y ⊢ of_Q q - y < x` timed out, and the file's
  build was killed. Generalize first: `revert l; generalize (of_Q (F :=
  F) q); intros a l; linarith`, as `Numbers/ArchimedeanRationals`'
  `of_Q_lt_plus_iff` does (2026-11-20).
- `linarith`, "no certificate", on products spelled two ways: a
  monomial is an atom up to its syntax, so `t * (t * A)` and `t * t * A`,
  or `- (t * X) - - C` against `C - 2 * t * X`, are different. State the
  wanted form, `assert (e : <hypothesis's side> = <goal's form>) by
  cring_paths`, `rewrite e in h`, then `linarith` (2026-11-20).
