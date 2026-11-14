# Pitfalls: Wild categories

Part of the [pitfalls](../pitfalls.md), whose index says how an entry
is written and when to add one.

- `Hom` and `DHom` are definitional classes (`Hom A` is `A -> A ->
  Type`), so unification solves a hidden one from the wrong argument,
  with an error far from the cause: a defined `GpdHom f g := hom f g`
  becomes the hom-type's own graph, `@Hom_path (hom a b) _ _ f g`
  elaborates at `fun _ _ => A`, `(t : cat_comp f g $== h)` elaborates as
  a 1-cell hom (`$==` is `hom` at any level), and `DHom p f' g'` or `DId
  x.2` fail. Write 2-cells with `$==` and the type argument `_`, or in
  full, `@hom (@hom A _ a b) (is2graph_hom a b) f g`; write `DHom (D :=
  fun k : hom a b => DHom k a' b') p f' g'`, build pairs of the total
  category with `exist`, and composites of displayed 2-cells from the
  last factor back. After writing such a class, `Set Printing All` and
  look for a constant function as a `Hom` (2026-10-22).
- Over `wild_op A`, `Is2Graph`, `CatId`, `Is1Cat`, `HasEquivs`, or `Hom
  (wild_op A)` not found, or over 120 s: pass by name, `@opyoneda_isinj
  (wild_op A) _ (is2graph_op (A := A)) (catid_op (A := A)) ...`, give
  `NatEquiv`'s instances and build with `snapply Build_NatEquiv` in a proof.
  Give `(x := x)` and a lemma's objects; leave a `Definition` mentioning
  `wild_op (wild_op A)` and `A` untyped; write `gpd_comp (A := F a) p q` for
  `p $@ q` in a 0-groupoid; pass `isnat`'s instance. `wild_op (wild_op A)` has
  `A`'s `Is1Cat` up to conversion but not its `HasEquivs`: rebuild natural
  equivalences with `Build_NatEquiv'` (2026-10-22).
- An instance stated over `B : wild_op A`, as `Is0Functor (F B)` for a
  bifunctor `F : wild_op A -> A' -> C`, is not found for `B : A`: "no type
  class instance found" for `Is0Functor (F B)`, though `Check` of the
  instance at `B` has that type. State it over `B : A`, and give it to
  `Build_Is0Bifunctor''` and `Build_Is1Bifunctor''` by name,
  `@Build_Is0Bifunctor'' _ _ _ _ _ _ _ F (fun B => inst B) (fun a => inst' a)`
  (`Algebra/AbSESBifunctor`, 2026-11-14).
- `pose (p := (t : T))` hanging, on a 2-cell of `wild_op A` cast inline: `pose
  (p := t)`, then a second `pose` casting `p`. Likewise an equivalence named
  at `A`'s `CatEquiv` (2026-10-22).
- `cat_comp (wild_associator a b c) f` in a class field, instances unsolved:
  write `cate_fun` out (2026-10-22).
- `Search` missing lemmas whose statements use a definition standing for
  a hom-type, as `elt P B := hom P B`: make it a notation (2026-10-22).
- An `Example` about `cat_pb_pr1` over `Type`, over 2 GB and killed: name
  the `CatPullback` and `IsHSet` instances (2026-10-22).
- `refine` with holes at each position in a long composite, inside `first`,
  timing out: a failed attempt unfolds `cate_fun`, and a postponed
  constraint escapes `first` without `solve_constraints`. Match the
  composite in Ltac and give the law's arguments, as
  `WildBinProductsMonoidal`'s `redex` does (2026-10-22).
- A field projection with one explicit argument too many, as `cmo_comm F I`,
  hanging instead of failing: under `Timeout`, `Check` reports the illegal
  application; read a law's arguments with `About` (2026-10-22).
- `fmap_tensor_assoc x x x`, failing on `p` against `tensorA (fst p) (snd
  p)`: pass `(F := G)`, and run `cbn [fst snd]` after `fmap_tensor_nat_l`
  and `_r` (2026-10-22).
- `pointed_reduce` and `pelim` leaving base-point paths, on `X $-> Y` or `f
  $== g` in `pType`: state them as `X ->* Y`, `f ==* g`, `o*` (2026-10-23).
- `cat_comp` over a `PreCategory`: "Unable to unify cat_compm C ..." on
  `cat_comp (fst f) h` in `prod_precategory (opposite C) C`, where it takes the
  opposite's `CatComp`, and "Wrong argument name C" on `cat_comp (C :=
  hset_precategory) f g`, since it is a Hierarchy operation over `CatComp`.
  Write `@cat_comp C (cat_hom C) (cat_compm C) a b c f g`, or `@cat_comp
  hset_precategory _ _ A B Z f g`, and prove each law over `C`, applied by
  `exact` (2026-10-30).
