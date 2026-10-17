# Proofs

**Prove it interactively, then write it down.** Develop proofs by
stepping through goals with coq-lsp (or an MCP client over it), not by
editing and recompiling. Write the final script to the file once it
closes the goal.

**Keep scripts short.** A proof over about fifteen tactics gets a helper
lemma. One step per lemma makes the next port of the same result cheap.

**`Defined` for data, `Qed` for propositions.** A definition or
equivalence that later code computes with ends in `Defined`. A proof of
an `hProp` ends in `Qed` unless something must reduce through it.

**Equality goals over the reals** use `ring_paths` and `field_paths`
from `theories/Reals/Ring.v`; inequalities use the lemmas in
`theories/Reals/Order.v` and `theories/Reals/Inequalities.v`. Do not
call Stdlib's `lra`; it cannot see the axiomatic `R`.

**Axioms** are allowed only in files named in the allow-list in
`scripts/check_standards.sh`, today `Reals/Axioms.v` (the type of
reals, its seven operations and the one structure axiom
`R_archimedean_field : IsArchimedeanField R`, nine axioms; the laws
are projections), `Reals/Ring.v` (`Req_paths`, one axiom),
`Reals/Construction/QOrder.v` (two deferred quotient-respect proofs),
`Analysis/Exp.v` (the exponential and three of its laws, four axioms)
and `Analysis/Ln.v` (the logarithm and its inversion of the
exponential, two axioms).
Adding an axiom anywhere means editing that list and the docstring that
counts them. Every theorem's assumption set should be reproducible with
`Print Assumptions`.

**`Admitted`** does not ship on `main` unless the proof carries the
comment `(* TODO: stuck — <what was tried> *)`, which the script looks
for. The marker makes the gap searchable and the handoff honest.

**Test before proving.** For a new definition, add an `Example` or
`Compute` that pins a concrete value before stating the general lemma.

**When stuck after several attempts,** mark the proof, record what was
tried in the file, and move on. The process document on review says who
picks it up.
