# Pitfalls: linarith

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- 2026-11-07: `linarith`, "no certificate", inside a `ltac:(...)` argument of
  `RiemannInt_le` whose function comes from `Riemann_integrable_minus`: the goal holds
  beta-redexes `(fun s => …) y`, and a `set` name (`G := integrand …`) in a hypothesis is
  another atom than its body in the goal. `cbn beta; unfold G in hb` first
  (`Differential/DependenceRemainder`).
- `linarith`, "no certificate", on a fact or goal that is an order fact only
  up to conversion. It does not read these as `<` or `≤`: `na : Rlt a 0` from a
  `destruct` on `a ≤ 0`, and a goal such as `lower cut_zero q`, take `change (a
  < 0) in na` or `change (q < 0)`; the beta-redex `pose proof t.2` gives for `t
  : Qpos` takes a cast, `pose proof (t.2 : 0 < t.1)`; `c.2 : 0 ≤ c.1` for `c :
  nonneg_real` goes in a term, `Rplus_le_0_compat _ _ c.2 IH` (2026-11-05).
- `linarith`, "no certificate", with one term spelled two ways. Atoms are
  compared up to beta and conversion only when their heads are the same, so
  these are two atoms each: a `set` variable and the term it names (a
  hypothesis proved or destructed after `set (y := e)` still names `e`, and
  `fold y in h` can miss it); one term with binder types `fp_outcome
  (sign_space n)` and `Fin n -> Bool`; `fun j : Fin n` and the `fun j : (fix
  Fin ...) n` that `cbn` leaves in a `dot` or `sum_fin` (`cring_paths` too).
  `set (x := ...) in *` after the `destruct`, then `change (... x ...) in h`
  on the other spelling, and `change` instead of `cbn` (2026-11-01).
- `linarith`, "no certificate", on an inverse: `/ (x * y)` is not `/ x * /
  y`, and `x * / x` is not `1`, since an inverse of a term with atoms is one
  atom. Products are distributed over sums. Give such facts as hypotheses,
  `field_paths` equations proved first (2026-10-22).
- `linarith`, "no certificate", on a function written inside `refine (tr
  (fun x => ...; ...))`: its `Plus`, `Mult` and `One` are shelved evars that
  print as the usual operations. `pose (h := (fun x => ...) : X -> R)`
  first, then `refine (tr (h; ...)); unfold h` (2026-10-24).
- `ltac:(linarith)` or any `ltac:(tac)` in a term, "no certificate", "Not
  convertible", "No matching clauses for match": `ltac:` runs before the
  term around it is unified, so its goal still has evars (`0 ≤ ?y`, `b <>
  ?j`) and may not see the surrounding hypotheses. Give the arguments,
  `assert` the fact first, cast the goal (`(ltac:(linarith) : 0 < 1 - v)`),
  or `apply lemma; [.. | linarith]` (2026-10-31).
- `linarith` running out of memory or timing out, status 137, in a proof
  with fifty or so order facts: it reads every hypothesis. Before the
  closing steps, `clear - h1 h2 ...` to the dozen needed; in a large context
  prefer `Rle_trans` chains to `ltac:(linarith)` (2026-10-30).
- `linarith` builds a term that `Qed` rejects, "Illegal application", after
  `generalize t h`: `h` stays in the context with `t` in its type. `revert
  h. generalize t.` instead (2026-10-22).
- 2026-11-06: `linarith` fails as `ltac:(linarith)` in an argument, as in `hz a (inl
  ltac:(linarith))`, where `assert (l : a ≤ - pi) by linarith` then `hz a (inl l)` succeeds
  in the same context (`Fourier/PeriodicExtend`). Assert the bound first.
