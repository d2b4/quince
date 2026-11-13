# Citation sweep, section 1: Hierarchy

The sweep's verdicts for the files of section 1 of the concept map
([../../concept-map/01-hierarchy.md](../../concept-map/01-hierarchy.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

None of these files cites a numbered result of a work; the check read
the upstream modules and declarations their headers and ledger rows
name, at the ledger's pins: Coq-HoTT at `fd312335`, UniMath at
`5ed6c6b7` (with its history for the authors) and Mathlib at
`56a00585`. The `theories/Hierarchy/` files that section 1's map file
does not name are named by other sections' map files, and their
verdicts are there.

## Candidates

Coq-HoTT at `fd312335`, `Classes.interfaces.abstract_algebra` (batch 112):

- `IsBoundedSemiLattice`, line 104: a commutative monoid whose operation
  is idempotent; section 1, Semilattice and lattice predicates. Sort: row (Semilattice and lattice predicates (b)) added.

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Hierarchy/AlgebraStructures.v` | matches | none | records over the predicates; cites no work |
| `theories/Hierarchy/OrderStructures.v` | matches | none | records over the predicates; cites no work |
| `theories/Hierarchy/ClassicalOrderedField.v` | matches | none | original; cites no work |
| `theories/Hierarchy/DecField.v` | matches | Coq-HoTT at `fd312335`, `theory/dec_fields` (`dec_recip_ne_0_iff`, line 64); Mathlib at `56a00585`, `inv_inv`, `eq_inv_of_mul_eq_one_left`, `mul_self_eq_one_iff`, 2026-11-11 | the names exist as cited, as a statement list only |
| `theories/Hierarchy/Apartness.v` | differs, says so | Coq-HoTT at `fd312335`, `interfaces/abstract_algebra` (`IsApart`, lines 31-36), 2026-11-11 | upstream's class holds set-ness and tightness; the header names both differences |
| `theories/Hierarchy/Operations.v` | differs, says so | Coq-HoTT at `fd312335`, `interfaces/canonical_names` (`Bottom`, `Negate`, `DecRecip`, `ApartZero`), 2026-11-11 | the renamings and `Recip`'s currying are named |
| `theories/Hierarchy/Notations.v` | differs, says so | the same module, `mc_scope`, 2026-11-11 | the numerals and argument scopes are named as Quince's own |
| `theories/Hierarchy/Orders.v` | differs, says so | Coq-HoTT at `fd312335`, `interfaces/orders` (`PartialOrder`, `TotalOrder`, `StrictOrder`, lines 22-60), `canonical_names` (`EquivRel`, `TotalRelation`, lines 340-356), 2026-11-11 | totality merely where upstream's is a sum; set-ness derived where upstream assumes it |
| `theories/Hierarchy/Monoid.v` | differs, says so | Coq-HoTT at `fd312335`, `interfaces/abstract_algebra`, `upper_classes` (lines 71-112), 2026-11-11 | explicit operations where upstream has `SgOp`, `MonUnit`, `Inverse` |
| `theories/Hierarchy/Group.v` | differs, says so | Coq-HoTT at `fd312335`, `theory/groups`, 2026-11-11 | explicit operations; the trivial group original |
| `theories/Hierarchy/Field.v` | differs, says so | Coq-HoTT at `fd312335`, `interfaces/abstract_algebra` (`IsField`, `IsDecField`, lines 153-168), 2026-11-11 | `Recip` curried; strong extensionality through `IsApartRing`; `/ 0 = 0` as upstream |
| `theories/Hierarchy/Ring.v` | wrong result or page | Coq-HoTT at `fd312335`, `interfaces/abstract_algebra` (`IsSemiCRing`, `IsRing`, `IsCRing`, `IsIntegralDomain`, lines 116-149), 2026-11-11 | named a noncommutative ring as a difference; upstream's `IsRing` is noncommutative with both distributive laws, as Quince's is. Header corrected; only the semiring differs |
| `theories/Hierarchy/OrderedRing.v` | wrong result or page | Coq-HoTT at `fd312335`, `interfaces/orders` (lines 143-199), `interfaces/archimedean` (line 20); Mathlib at `56a00585`, `Algebra/Order/Ring/Defs.lean` (lines 64-76), 2026-11-11 | named Mathlib's `LinearOrderedField`, which Mathlib at the pin does not declare; now its `Field`, `LinearOrder` and `IsStrictOrderedRing`. Header and note 15 corrected |
| `theories/Hierarchy/DecidablePseudoOrder.v` | overstated, reworded | Coq-HoTT at `fd312335`, `orders/orders`, `orders/lattices` (the five cited names), 2026-11-11 | called its conclusion a constructive ordered field of HoTT Book chapter 11; it is `IsConstructiveOrderedField`, which is not the Book's Definition 11.2.7 list (batch 109). Header and map row reworded; remainder Constructive algebra (b) |
| `theories/Hierarchy/Lattice.v` | differs, says so | UniMath at `5ed6c6b7`, `OrderTheory/Lattice/Lattice.v` (`islatticeop`, line 48), 2026-11-11 | upstream omits idempotence, as the header says |
| `theories/Hierarchy/LatticeOrder.v` | differs, says so | the same file, `Lle` (line 128), 2026-11-11 | the order as a low-priority `Le` instance |
| `theories/Hierarchy/BoundedLattice.v` | differs, says so | UniMath at `5ed6c6b7`, `Bounded.v`, and its history: split from Lelay's `Lattice.v` in `289323f5`, 2026-11-11 | a class; the Bool instance added; the credit to Lelay holds |
| `theories/Hierarchy/HPropLattice.v` | differs, says so | UniMath at `5ed6c6b7`, `hProp_lattice` (`Lattice.v`, line 1598), `hProp_bounded_lattice` (`Bounded.v`, line 46), 2026-11-11 | instances of the classes, under Univalence |
| `theories/Hierarchy/Complement.v` | wrong result or page | UniMath at `5ed6c6b7`, `Complement.v` and its history, 2026-11-11 | credited Catherine Lelay, 2016; Langston Barrett added the module in 2019, over Lelay's lattices. Header corrected |
| `theories/Hierarchy/DistributiveLattice.v` | wrong result or page | UniMath at `5ed6c6b7`, `Distributive.v` and its history, 2026-11-11 | the same credit, corrected |
| `theories/Hierarchy/BooleanAlgebra.v` | wrong result or page | UniMath at `5ed6c6b7`, `Boolean.v` (the `Abort`, line 82) and its history, 2026-11-11 | the same credit, corrected; the aborted final lemma is as the header says |
| `theories/Hierarchy/Exponential.v` | differs, says so | UniMath at `5ed6c6b7`, `Heyting.v` (30 lines), 2026-11-11 | upstream defines the structure only; uniqueness added, as said |
| `theories/Hierarchy/Heyting.v` | differs, says so | the same, 2026-11-11 | the class and both instances added, as said |
