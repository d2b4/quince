# Hints: 32. Coq-HoTT outside the closed core

Hints for the absent original nodes of section 32 of the [concept
map](../concept-map/32-coq-hott-outside-core.md); [README.md](README.md)
says what a hint holds. The statements below typecheck, with their proofs
`Admitted` unless a proof is shown, against Quince `f34319d0`.

The rows follow the HoTT Book, first edition (printed page = PDF page − 12
in the runner library's copy), and four arXiv papers whose printed page is
the PDF page: Buchholtz, Christensen, Taxerås Flaten and Rijke
(2301.02636v1); Christensen, Opie, Rijke and Scoccola (1807.04155v4); Rijke,
Shulman and Spitters (1706.07526v6); and Christensen (2109.06670v3).

## H-spaces (b3)

Ready, with one sub-node the row does not name: `HSpace(S³)` needs an
H-space structure on `S³`, which Quince lacks. Building it uses section
32's H-spaces (b2) (Cayley–Dickson), present, and an imaginaroid
structure on `S⁰`, which no row holds; sub-node (b3-x2) below.

**Statements.** BCFR.

- (F1) Example 2.28, p. 9: `HSpace(S¹) ≃ 1`.
- (F2) Example 2.28, p. 9: `HSpace(S³) ≃ Ω⁶S³`.
- (F3) Lemma 2.30, p. 9: if `HSpace(A)` is contractible, its element `μ`
  is coherently abelian, meaning `μ = μᵀ` in `HSpace(A)` (Def. 2.3(2),
  p. 4), where the twist is `μᵀ(a₀, a₁) :≡ μ(a₁, a₀)` (Def. 2.1(5), p. 4).
- BCFR derive (F1), (F2) from Thm. 2.27, p. 9: for a left-invertible
  H-space `A`, `HSpace(A) ≃ (A ∧ A →* A)`. `HSpace(A)` is the type of
  coherent structures (Def. 2.1(3), p. 4). Ex. 2.26, p. 9, takes the
  `S³` structure from Buchholtz and Rijke [BR18].

**Route.** Written here; it departs from BCFR at one step.

1. (F3) is BCFR's one-line proof: define the twist of a coherent
   structure (left and right unit laws exchanged, coherence inverted),
   and apply `path_contr`. This part can follow the source as written.
2. Departure: Quince's `equiv_cohhspace_ppmap` stops at
   `A →* (A →** A)`, before BCFR's smash–hom step (its header says so),
   and Quince has no smash–hom adjunction. For spheres use instead
   `pmap_from_psphere_iterated_loops`:
   `HSpace(Sⁿ) ≃ (Sⁿ →* (Sⁿ →** Sⁿ)) ≃ Ωⁿ(Sⁿ →** Sⁿ) ≃ Ωⁿ(ΩⁿSⁿ) ≃ Ω²ⁿSⁿ`,
   for `Sⁿ` carrying a coherent left-invertible structure.
3. (F1): at `n = 1`, `hspace_s1` and `iscoherent_s1` supply the
   structure; left-invertibility is `isequiv_hspace_left_op`, with the
   0-connectedness of `psphere 1` written out (instance search does not
   find it; transport the kernel's for `Circle` along
   `pequiv_S1_Circle`). Then `S¹ →** S¹` is a set, since `istrunc_s1`
   makes `S¹` a 1-type under `Univalence`; its loop space is contractible
   (`contr_loops_hset`, proved in a scratch file).
4. (F2): at `n = 3`, with (b3-x2)'s structure upgraded to a coherent one
   by `iscohhspace_hspace` (which keeps the operation) and
   left-invertible by connectedness (`isequiv_mult_s3` below). Then
   `pequiv_iloops_fun 3` of `pmap_from_psphere_iterated_loops 3`, and
   (L3) at `3, 3`.
5. (b3-x2): give `S⁰` the negation `susp_neg (Sphere (-1))`, which swaps
   the poles, and prove the four imaginaroid laws of
   `IsCayleyDicksonImaginaroid` for the circle's `mult_s1`. Each law is
   an equation in the 1-type `S¹`; induct on the circle: the point cases
   hold by computation (`mult_s1 North y` and `mult_s1 South y` are both
   `y` by `idpath`), and the loop case is path algebra on
   `merid North @ (merid South)^`. Then `ishspace_cd_join` with
   `assoc_s1` gives an H-space on `pjoin (psusp S⁰) (psusp S⁰)`, which is
   `pjoin (psphere 1) (Sphere 1)` by `idpath`, and
   `ishspace_equiv_hspace` moves it along `pequiv_pjoin_sphere 1 1` to
   `psphere 3`. That `S⁰` with the swap is an imaginaroid whose doubling
   gives `S³` is Buchholtz and Rijke's example, from memory; the work is
   not stored, and the laws were not proved here.

**Lemmas in build order.** All names proposed; all in
`a scratch file`.

(L1) The twist (a complete definition, with two tests).

```coq
Definition cohhspace_twist {A : pType} (mu : IsCohHSpace A) : IsCohHSpace A.
Proof.
  snapply Build_IsCohHSpace.
  - snapply Build_IsHSpace.
    + exact (fun a b => @mult A (@hspace_op A (ishspace_cohhspace A mu)) b a).
    + exact (@hspace_right_identity A (ishspace_cohhspace A mu)).
    + exact (@hspace_left_identity A (ishspace_cohhspace A mu)).
  - unfold IsCoherent; cbn.
    exact (@iscoherent A _ (iscoherent_cohhspace A mu))^.
Defined.

Example cohhspace_twist_mult {A : pType} (mu : IsCohHSpace A) (a b : A)
  : @mult A (@hspace_op A (ishspace_cohhspace A (cohhspace_twist mu))) a b
    = @mult A (@hspace_op A (ishspace_cohhspace A mu)) b a
  := idpath.

Example cohhspace_twist_twist_mult {A : pType} (mu : IsCohHSpace A) (a b : A)
  : @mult A (@hspace_op A (ishspace_cohhspace A (cohhspace_twist (cohhspace_twist mu)))) a b
    = @mult A (@hspace_op A (ishspace_cohhspace A mu)) a b
  := idpath.
```

(L2) (F3), Lemma 2.30 (proved).

```coq
Lemma cohhspace_contr_twist {A : pType} `{Contr (IsCohHSpace A)} (mu : IsCohHSpace A)
  : mu = cohhspace_twist mu.
Proof. apply path_contr. Defined.
```

(L3) Coherent structures on a sphere that carries a coherent
left-invertible one, as iterated loops (proved, over
`equiv_cohhspace_ppmap`).

```coq
Definition equiv_cohhspace_sphere_iloops `{Funext} (n : nat)
  `{IsHSpace (psphere n)} `{!IsCoherent (psphere n)}
  `{forall a : psphere n, IsEquiv (mult a)}
  : IsCohHSpace (psphere n)
    <~> iterated_loops n (psphere n ->** psphere n).
Proof.
  refine (_ oE equiv_cohhspace_ppmap).
  exact (pmap_from_psphere_iterated_loops n _).
Defined.
```

(L4) `Ωⁿ(Ωᵐ X) ≃* Ω^{n+m} X`, by induction on `m` with
`pequiv_iloops_unfold`.

```coq
Definition pequiv_iloops_iloops (n m : nat) (X : pType)
  : iterated_loops n (iterated_loops m X) <~>* iterated_loops (nat_add n m) X.
```

(L5) Loops of a set are contractible (the first proved).

```coq
Lemma contr_loops_hset (X : pType) `{IsHSet X} : Contr (loops X).
Proof. exact (contr_inhabited_hprop _ idpath). Defined.

Lemma contr_iloops_hset (n : nat) (X : pType) `{IsHSet X}
  : Contr (iterated_loops n.+1 X).
```

(L6) (F1).

```coq
Theorem contr_cohhspace_s1 `{Univalence} : Contr (IsCohHSpace (psphere 1)).
```

(L7) (b3-x2): the negation of `S⁰` (a definition, tested) and the
imaginaroid laws.

```coq
Definition neg_s0 : Sphere 0 -> Sphere 0 := susp_neg (Sphere (-1)).

Example neg_s0_north : neg_s0 North = South := idpath.

Definition iscdi_s0 `{Univalence}
  : IsCayleyDicksonImaginaroid (Sphere 0) neg_s0.
```

(L8) (b3-x2): the H-space on `S³` (a complete definition over (L7)) and
its left-invertibility (complete).

```coq
Definition ishspace_s3 `{Univalence} : IsHSpace (psphere 3).
Proof.
  refine (ishspace_equiv_hspace (pequiv_pjoin_sphere 1 1)^-1*).
  exact (@ishspace_cd_join (Sphere 0) neg_s0 _ iscdi_s0 assoc_s1).
Defined.

Definition isequiv_mult_s3 `{Univalence} (a : psphere 3)
  : IsEquiv (@mult (psphere 3) (@hspace_op _ ishspace_s3) a)
  := @isequiv_hspace_left_op _ (psphere 3) ishspace_s3
       (is0connected_isconnected 0%trunc (psphere 3)) a.
```

(L9) (F2).

```coq
Theorem equiv_cohhspace_s3 `{Univalence}
  : IsCohHSpace (psphere 3) <~> iterated_loops 6 (psphere 3).
```

Tests in a scratch file: `psusp (Sphere 0) = psphere 1`,
`psusp (Sphere n) = psphere n.+1` and `pjoin (psusp (Sphere 0)) (psusp
(Sphere 0)) = pjoin (psphere 1) (Sphere 1)`, all `idpath`. (F2) agrees
with the classical count of homotopy classes of H-structures on `S³`,
`π₆(S³) ≅ ℤ/12` components (from memory).

**Already in Quince.**

- `SyntheticHomotopy/HSpaceCoherent.v`: `IsCoherent` (left and right
  units agree at the base point), `IsCohHSpace`,
  `iscohhspace_equiv_cohhspace`.
- `SyntheticHomotopy/HSpaceModuli.v`: `equiv_cohhspace_ppmap :
  IsCohHSpace A <~> (A ->* (A ->** A))` for `IsCoherent A` and
  left-invertible `A` (BCFR Thm. 2.27 without the smash step);
  `equiv_iscohhspace_psect` (Cor. 2.19); `hspace_ev_trivialization`
  (Prop. 2.24); `equiv_path_ishspace`.
- `SyntheticHomotopy/HSpaceUpgrade.v`: `iscohhspace_hspace` (keeps the
  operation and the left unit).
- `SyntheticHomotopy/HSpace.v`: `IsHSpace`, `isequiv_hspace_left_op`
  (connected H-spaces are left-invertible, under `Univalence`).
  `HSpaceHomotopy.v`: `ishspace_equiv_hspace`.
- `SyntheticHomotopy/HSpaceS1.v`: `hspace_s1`, `iscoherent_s1`
  (`idpath`), `assoc_s1`, `comm_s1` (both under `Univalence`), `s1_turn`.
- `SyntheticHomotopy/Spheres.v`: `psphere`, `istrunc_s1`,
  `pequiv_S1_Circle`. `SphereLoops.v`: `pmap_from_psphere_iterated_loops`.
  `EMSpace.v`: `pequiv_iloops_fun`. `LoopsFunctor.v`:
  `pequiv_iloops_unfold`. `PointedFiberLoops.v`: `pequiv_ploops_fun`.
- `SyntheticHomotopy/CayleyDickson.v`: `IsCayleyDicksonImaginaroid`,
  `conjugate_susp` (`functor_susp neg`), `negate_susp` (`susp_neg A o
  functor_susp neg`). `CayleyDicksonJoin.v`: `ishspace_cd_join`, which
  takes the associativity of the H-space on `psusp A` as an argument.
  `SuspensionNeg.v`: `susp_neg`. `JoinSusp.v`: `pequiv_pjoin_sphere`.
- Missing: the twist, (L4)–(L9), any H-space structure on `S³`
  (`git grep` for an `IsHSpace (psphere 3)` finds none, and
  `CayleyDickson` ports its whole upstream module, so upstream has no
  `S³` instance either).

**Obstacles.** Constructive throughout; `Univalence` enters through
`istrunc_s1`, `assoc_s1` and connectedness. `IsConnected 0 (psphere 1)`
and `IsConnected 0 (psphere 3)` are not found by instance search
(checked); give them as `is0connected_isconnected 0%trunc (psphere 3)`
and through `pequiv_S1_Circle`. Do not read the twist as Quince's
`Hierarchy` `Mult` swapped by instance: build the record directly, as
(L1) does, so that the operation computes.

**Split.**

- (b3-x1) (L1)–(L6): (F3), Lemma 2.30, p. 9, and (F1), Example 2.28,
  p. 9, with the twist from Def. 2.1(5), p. 4, and Def. 2.3(2), p. 4.
- (b3-x2) (L7), (L8): the H-space on `S³`, after BCFR Ex. 2.26, p. 9
  ([BR18], not stored). Homotopy groups (d3d-x2) also needs it.
- (b3-x3) (L9): (F2), Example 2.28, p. 9.

**Faults in the source.** None found. Example 2.28 calls Theorem 2.27
"the proposition"; that is wording, not a fault.

**Checked against.** BCFR pp. 3–4, 8–9 (rendered p. 9); scratch
`a scratch file` at `f34319d0`.

**Checked against.** Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv
2301.02636v1, p. 9 (rendered pages), pp. 3–4 (page text). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## H-spaces (b4)

Blocked on section 31's Homotopy groups (d3c), as the row says, and also
on (d3d-x1)'s Prop. 2.12 (`equiv_pextension_whitehead`), which the row
does not name. Whichever of (b4) and (d3d) comes first builds (d3d-x1).

**Statements.** BCFR.

- (F1) Prop. 2.29, p. 9 (after [Han74, Lemma 2.2]): for `n, m ≥ 2` and
  `α : πₘ(Sⁿ)`, the evaluation fibration `ev_α : (Sᵐ → Sⁿ)_(α) → Sⁿ`
  merely has a section iff `[α, ιₙ] : π_{n+m−1}(Sⁿ)` vanishes.
  Departure: Quince states it for a representative
  `α : psphere m.+2 ->* psphere n.+2`, as BCFR's proof does, with the
  section unpointed, as in the statement.
- The evaluation fibration is Def. 2.22, p. 8, on the path component of
  Def. 2.21, p. 8; Quince's `pevfib` on `pcomp`.
- (F2) Prop. 2.18, p. 7: for `f : B →* A`, `g : C →* A`, the
  `(f, g)`-extensions are equivalent to the pointed lifts of `g` through
  `ev : (B → A, f) →* A`, the domain being unpointed maps pointed by `f`.

**Route.** BCFR's proof, p. 9.

1. (F2) by reshuffling, as `HSpaceModuli`'s `equiv_iscohhspace_psect`
   reshuffles its case `f = g = id`.
2. With (d3d-x1)'s `equiv_pextension_whitehead`: `[α, ι] ==* pconst` iff
   there is a pointed section of `ev` on all of `Sᵐ → Sⁿ`; a pointed
   section of a map out of the connected `Sⁿ` lands in the component of
   `α`, so it is a pointed section of `pevfib α`.
3. The forgetful map from pointed to unpointed sections of `pevfib α` is
   surjective: its fibre over `(s, h)` is BCFR's Σ-type over paths
   `k : s(pt, −) = α`, which is (−1)-connected because `k` merely exists
   (component) and the remaining type is a path type between two paths
   in `Sⁿ`, (−1)-connected for `n ≥ 2` (`isconnected_sn`).
4. Conclude under `merely`.

**Lemmas in build order.** All names proposed; in `a scratch file`.

(L1) Evaluation on the whole mapping space, pointed by `f` (a complete
definition; `EvaluationFibration`'s `ev` is its case `f = id`).

```coq
Definition ev_at {A B : pType} (f : B ->* A) : [B -> A, pointed_fun f] ->* A
  := Build_pMap (fun g : B -> A => g pt) (point_eq f).
```

(L2) (F2).

```coq
Definition equiv_pextension_plift `{Funext} {A B C : pType} (f : B ->* A) (g : C ->* A)
  : pextension f g <~> { s : C ->* [B -> A, pointed_fun f] & ev_at f o* s ==* g }.
```

(L3) (F1).

```coq
Theorem merely_sect_pevfib_iff_whitehead `{Univalence} (n m : nat)
  (a : psphere m.+2 ->* psphere n.+2)
  : merely { s : psphere n.+2 -> pcomp (psphere m.+2 -> psphere n.+2) a
           & pevfib a o s == idmap }
    <-> merely (whitehead_pmap a (@pmap_idmap (psphere n.+2)) ==* pconst).
```

The index check: `whitehead_pmap a ι` lands in
`psphere (nat_add m.+1 n.+2)`, BCFR's `π_{n+m−1}` with `n + 2`, `m + 2`.

**Already in Quince.** `SyntheticHomotopy/EvaluationFibration.v`: `ev`,
`pevfib` (on `pcomp (X -> A) f`), `selfmaps`. `SyntheticHomotopy/Cover.v`:
`pcomp`. `PointedSection.v`: `pSect`. `HSpaceModuli.v`:
`equiv_iscohhspace_psect`. Missing: (d3c), (d3d-x1), (L1)–(L3).

**Obstacles.** None classical. The surjectivity in step 3 is the only
step with content; state it as `IsSurjection` of the forgetful map and
use the kernel's connectedness of path types of `Sⁿ`. BCFR's proof uses
`n ≥ 2` only; `m ≥ 2` is not used there (observed, not investigated).

**Split.**

- (b4-x1) (L1)–(L3): Prop. 2.18, p. 7, and Prop. 2.29, p. 9. After
  (d3c) and (d3d-x1). One file.

**Faults in the source.** None found.

**Checked against.** BCFR pp. 6–9 (rendered pp. 7, 9); scratch
`a scratch file` at `f34319d0`.

**Checked against.** Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv
2301.02636v1, pp. 7, 9 (rendered pages), p. 8 (page text). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Modalities (a2)

Ready in the accessible case, which is the case Quince's localizations
are. The general statement is blocked on Rijke's join construction,
which no row holds (Modalities (a) records that upstream's admitted
join construction was not ported).

**Statements.** CORS.

- (F1) Lemma 2.19, p. 9: every family `P : X → U_L` of `L`-local types
  extends uniquely along any `L′`-localization `X → L′X`; equivalently,
  every map `Y → X` with `L`-local fibres is the pullback along
  `X → L′X` of a unique map `Y′ → L′X` with `L`-local fibres. `L′` is
  the subuniverse of `L`-separated types (Def. 2.13, p. 8).
- (F2) Remark 2.20, p. 10: when `L` is localization at a family `f`,
  `L′` is localization at `Σf` (Lemma 2.15, p. 8), whose higher
  inductive type eliminates into local types that are not small, so
  (F1) follows without the join construction. The remark says
  "`f`-local"; see Faults.
- Used: Lemma 2.17, p. 9 (the unit of `L′` is surjective); Prop. 2.18,
  p. 9 (identity types of `U_L` are equivalent to `L`-local types).

**Route.** Written here, following Remark 2.20.

1. Let `f := acc_lgen O` and `O′ := Loc (susp_localgen f)`.
   `isaccrsu_sep` shows `Sep O` is generated by `susp_localgen f`
   (Lemma 2.15); use `O′` as the separated reflection.
2. (L1): `Type_ O`, a type in the next universe, is local for each
   suspended generator. Unfold extendability along `functor_susp (f i)`
   by suspension recursion into conditions on path types of `Type_ O`;
   those are equivalent to small `O`-modal types by
   `almost_inSepO_typeO` (Prop. 2.18), which are `f`-local.
3. (L2): `Localize_ind` (kernel), universe polymorphic in its target,
   eliminates into the constant family `Type_ O`, so `Type_ O` is
   `ooExtendableAlong (to O′ X)`.
4. (F1) in the accessible case: `ExtendableAlong 2` from (L2) gives
   existence and uniqueness, so the type of extensions is contractible.
   The second form of (F1) follows through Quince's object classifier
   (`Hierarchy/ObjectClassifier`), maps with `O`-local fibres being
   families into `Type_ O`.

The paper's own route (p. 10) factors `P` through its image, which is
small by the join construction because `U_L` is locally small. Coq-HoTT
takes that route: `About` shows `Modalities.Separated.SepO_lex_leq :
Descends (Sep O) O X`, and `Print Assumptions` lists admitted
join-construction axioms (`jc_image`, `jc_factor1`, `jc_factor2`,
`jc_factors`, `jc_factor2_isemb`) under it. Do not port it.

**Lemmas in build order.** All names proposed; in `a scratch file`,
inside `Section Accessible` with `Context \`{Univalence}
(O : ReflectiveSubuniverse) \`{IsAccRSU O}` and
`Let O' := Loc (susp_localgen (acc_lgen O)).`

(L1) `Type_ O` is local for the suspended generators.

```coq
Definition islocal_typeO_susp
  : forall i, ooExtendableAlong (lgenerator (susp_localgen (acc_lgen O)) i)
                (fun _ => Type_ O).
```

(L2) `Type_ O` extends along the unit of `O′`.

```coq
Definition ooextendable_typeO_toSepO (X : Type)
  : ooExtendableAlong (to O' X) (fun _ => Type_ O).
```

(L3) (F1), accessible case.

```coq
Definition contr_extension_typeO_toSepO_acc (X : Type) (P : X -> Type_ O)
  : Contr {P' : O' X -> Type_ O & P' o to O' X == P}.
```

(F1) for an arbitrary reflective subuniverse, typechecked but blocked:

```coq
Definition contr_extension_typeO_toSepO `{Univalence} (O : ReflectiveSubuniverse)
  (X : Type) `{Reflects (Sep O) X} (P : X -> Type_ O)
  : Contr {P' : O_reflector (Sep O) X -> Type_ O & P' o to (Sep O) X == P}.
```

No cheap `Example` exists; a test by hand: at `O = Tr (-1)`, `Sep O` is
`Tr 0` (CORS Example 2.14, p. 8), and (F1) says a family of
propositions over `X` extends uniquely along `X → ‖X‖₀`, true because
`Type_ (Tr (-1))` is a set under univalence.

**Already in Quince.**

- `SyntheticHomotopy/SeparatedTypes.v`: `susp_localgen` (generators
  `functor_susp (f i)`), `isaccrsu_sep`, `O_leq_SepO`.
- `SyntheticHomotopy/SeparatedReflection.v`: `issurjective_to_SepO`
  (Lemma 2.17), `almost_inSepO_typeO` (Prop. 2.18: for `A B : Type_ O`, a
  small `O`-modal `Z` with `Z <~> (A = B)`), `reflectsD_SepO` (Prop.
  2.22).
- `SyntheticHomotopy/Nullification.v`: `lift_accmodality`.
- Kernel: `Localize_ind` (`Modalities.Localization`), `Loc`,
  `IsAccRSU` with `acc_lgen`.
- Missing: (L1)–(L3); the join construction.

**Obstacles.** Universes are the risk: `Type_ O` lives one level up,
and (L1) must not force it down (`pitfalls.md`, Universes: diagnosis
and sections). The statements above typecheck, so the levels allow
them; keep `X` and `P` as binders of each lemma, not section variables.
State the general (F1) only with its blocking dependency named.

**Split.**

- (a2-x1) (L1)–(L3): CORS Lemma 2.19, p. 9, by Remark 2.20, p. 10, with
  Lemma 2.15, p. 8, and Prop. 2.18, p. 9. One file.
- (a2-x2) General `L`: after a join-construction row, not proposed here.

**Faults in the source.** CORS p. 10, Remark 2.20: it says the
higher inductive type for `L′` can eliminate into any `f`-local type.
The type it must eliminate into is `U_L`, which is `Σf`-local (Lemma
2.15 with Prop. 2.18) but in general not `f`-local: at `L = Tr (-1)`,
`U_L` is the type of propositions, a set and not a proposition.
Corrected: "any `Σf`-local type". This is an inference from the
rendered p. 10, not checked against the cited [13, Lemma 2.17], which
is not stored; route step 2 uses the corrected form.

**Checked against.** CORS pp. 8–10 (rendered pp. 9, 10); Coq-HoTT by
`About` and `Print Assumptions` in a scratch file; scratch
`a scratch file` at `f34319d0`.

**Checked against.** Christensen, Opie, Rijke and Scoccola, arXiv
1807.04155v4, pp. 9–10 (rendered pages), p. 8 (page text). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.

## Modalities (b2)

Ready. Short hint: RSS gives complete proofs (Thm. 3.1, pp. 44–47; Cor.
3.9, p. 47), and each missing item reduces in a few lines to an item
Quince has. This section gives the locators, the reductions, the
Quince starting points and the typechecked statements.

**Statements.** RSS, for a modality `○`.

- (F1) Cor. 3.9, p. 47: a lex modality preserves `n`-truncated maps for
  all `n`.
- (F2) Thm. 3.1 (ii), p. 44: if `A` and `Σ_{x:A} B(x)` are connected,
  so is every `B(x)`.
- (F3) Thm. 3.1 (v), p. 44: if `f : A → B` is connected and
  `total(g)` is connected for `g : Π_a P(a) → Q(f a)`, every `g_a` is
  connected.
- (F4)–(F10): each of (ii), (v), (vi), (viii), (ix), (x) and (xii) of
  Thm. 3.1, pp. 44–45, implies lexness.

**Route.** RSS's proofs, p. 45–47, with shortcuts to Quince's
`LexCharacterize`.

1. (F1): RSS's second paragraph on p. 47. `IsTruncMap n (O_functor O f)`
   is modal as a proposition about modal types, so `O`-induction reduces
   to fibres over `to O B b`; `equiv_O_functor_hfiber` makes such a fibre
   `O (hfiber f b)`, truncated by `istrunc_O_lex`.
2. (F2): the fibre of `pr1 : Σ B → A` is `B x` (`hfiber_fibration`), and
   `conn_map_lex` makes `pr1` connected.
3. (F3): `conn_map_functor_hfiber` at the square of `total(g)`, `pr1`,
   `pr1` and `f`, with `hfiber_fibration` on both sides. RSS's own route
   is the 3 × 3 lemma for fibre sequences (p. 45).
4. Converses, each to `lex_from_conn_map_lex` (iii) or
   `lex_from_isconnected_paths` (i). Departure: shorter than RSS's chain
   (ii)⇔(iii), (v)⇒(vi)⇒(vii)⇒(iv), (viii)⇒(ix)⇒(i), (x)⇒(ix),
   (xii)⇒(xi):
   - (ii)⇒(iii): for `φ : X → Y` between connected types, apply (ii) to
     `hfiber φ` over `Y`, whose total space is `X`.
   - (v)⇒(iii): apply (v) to `Y → 1`, `P := hfiber φ`, `Q := 1`.
   - (vi)⇒(iii): apply (vi) to the square `φ : X → Y`, `X → 1`, `Y → 1`,
     `idmap : 1 → 1`; the target fibre is contractible.
   - (viii)⇒(i): apply (viii) to `x : 1 → A` at `y`; the target fibre is
     a path type of the contractible `O A`.
   - (ix)⇒(i): `O (x = y) ≃ (η x = η y)`, contractible when `O A` is.
   - (x)⇒(i): apply (x) to the cospan `x, y : 1 → A`; its pullback is
     `x = y` and the reflected cospan's is contractible.
   - (xii)⇒(iii): `O φ` is a map between contractible types.

**Lemmas in build order.** All names proposed; in `a scratch file`.
(F1)–(F3) sit in `Section Lex` with `Context (O : Modality) \`{Lex O}`,
(F4)–(F10) in `Section ImpliesLex` with `Context {O : Modality}`; the
file imports `SeparatedTypes`, whose `O_leq_SepO` instance `path_OO`
needs.

```coq
(* (F1) *)
Theorem istruncmap_O_functor_lex `{Funext} (n : trunc_index) {A B : Type}
  (f : A -> B) `{IsTruncMap n _ _ f}
  : IsTruncMap n (O_functor O f).
(* (F2) *)
Definition isconnected_fiber_lex {A : Type} (B : A -> Type)
  `{IsConnected O A} `{IsConnected O (sig B)} (x : A)
  : IsConnected O (B x).
(* (F3) *)
Definition conn_map_fiberwise_lex {A B : Type} {P : A -> Type} {Q : B -> Type}
  (f : A -> B) (g : forall a, P a -> Q (f a))
  `{IsConnMap O _ _ f} `{IsConnMap O _ _ (functor_sigma f g)} (a : A)
  : IsConnMap O (g a).
(* (F4), from (ii) *)
Definition lex_from_isconnected_fiber
  (H : forall (A : Type) (B : A -> Type), IsConnected O A ->
       IsConnected O (sig B) -> forall x, IsConnected O (B x))
  : Lex O.
(* (F5), from (v) *)
Definition lex_from_conn_map_fiberwise
  (H : forall (A B : Type) (P : A -> Type) (Q : B -> Type)
         (f : A -> B) (g : forall a, P a -> Q (f a)),
       IsConnMap O f -> IsConnMap O (functor_sigma f g) ->
       forall a, IsConnMap O (g a))
  : Lex O.
(* (F6), from (vi), the square as in LexModality's conn_map_functor_hfiber *)
Definition lex_from_conn_map_functor_hfiber
  (H : forall (A B C D : Type) (f : A -> B) (g : C -> D) (h : A -> C) (k : B -> D),
       IsConnMap O h -> IsConnMap O k ->
       forall (p : k o f == g o h) (b : B), IsConnMap O (functor_hfiber p b))
  : Lex O.
(* (F7), from (viii) *)
Definition lex_from_conn_map_functor_hfiber_to_O
  (H : forall (Y X : Type) (f : Y -> X) (x : X),
       IsConnMap O (functor_hfiber (fun y => (to_O_natural O f y)^) x))
  : Lex O.
(* (F8), from (ix) *)
Definition lex_from_isequiv_path_O
  (H : forall (X : Type) (x y : X), IsEquiv (path_OO O O x y))
  : Lex O.
(* (F9), from (x) *)
Definition lex_from_O_inverts_functor_pullback
  (H : forall (A B C : Type) (f : B -> A) (g : C -> A),
       O_inverts O (functor_pullback f g (O_functor O f) (O_functor O g)
                      (to O A) (to O B) (to O C)
                      (to_O_natural O f) (to_O_natural O g)))
  : Lex O.
(* (F10), from (xii) *)
Definition lex_from_conn_map_O_inverts
  (H : forall (A B : Type) (f : A -> B), O_inverts O f -> IsConnMap O f)
  : Lex O.
```

The hypotheses of (F6), (F7), (F9) are copied from the conclusions of
`LexModality`'s `conn_map_functor_hfiber`,
`conn_map_functor_hfiber_to_O` and `O_inverts_functor_pullback_to_O`, so
each converse is literally the converse of a present lemma.

**Already in Quince.** `SyntheticHomotopy/LexModality.v`: `conn_map_lex`
(iii), `conn_map_functor_hfiber` (vi), `equiv_O_functor_hfiber`,
`equiv_path_O` (ix), `istrunc_O_lex` (the `n`-types half of Cor. 3.9);
`LexCharacterize.v`: `lex_from_conn_map_lex`, `lex_from_isconnected_paths`.
Kernel: `hfiber_fibration`, `conn_map_fiber`, `functor_hfiber`. Missing:
(F1)–(F10); the row's list matches what the two headers say is missing.

**Obstacles.** None classical. (F1) needs `Funext`, as `istrunc_O_lex`
does. Where a statement names `O` both as a `Modality` and through
`Lex O` (`O <<< O`), instance search for `Descends` can be slow; give
the hypothesis by name.

**Split.** One sub-node, (b2-x1): all of (F1)–(F10). RSS Thm. 3.1, pp.
44–45 (proofs pp. 45–47), Cor. 3.9, p. 47.

**Faults in the source.** None found.

**Checked against.** RSS pp. 44–47 (page text; the statements are in
words, with no formulas to misread); scratch `a scratch file` at
`f34319d0`.

**Checked against.** Rijke, Shulman and Spitters, arXiv 1706.07526v6, pp.
44, 47 (page text). The Quince declarations named were found by `git grep`
at `5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Modalities (b3)

Ready. The lex clause does not need (b2): it goes through Thm. 3.1 (i)
and Quince's `lex_from_isconnected_paths`.

**Statements.** RSS.

- (F1) Thm. 3.30, p. 55: if `○` and `◇` are reflective subuniverses and
  `○` preserves `◇`-modal types, they have a canonical meet in `RSU`
  (the first sentence; Quince's `ModalityMeet` has it as
  `reflects_plus_inO`, with reflector `○ ∘ ◇`). The second sentence: the
  meet is a modality, accessible, lex or topological when `○` and `◇`
  are.
- Used: Thm. 3.25 (i), p. 53 (an intersection of modalities' modal types
  that is reflective is a modality: Σ-closure is inherited); Thm. 3.29,
  p. 55 (the meet of accessible ones is generated by the union of the
  generating families; topological generators stay topological).
- Departure: Quince's `Topological O` is `forall i, IsHProp (acc_ngen O i)`
  for an accessible modality (`TopologicalModality`), so "topological"
  is stated about the meet's null generators.

**Route.** Written here, following RSS's proof of Thm. 3.30.

1. Package the meet: `MeetRSU` with `prereflects_plus_inO` and
   `reflects_plus_inO`, the hypothesis `In O (L (O X))` coming from the
   preservation assumption ((L1), proved).
2. Modality: Σ-closure of the intersection from `inO_sigma` for each;
   build with the kernel's `Build_Modality'` from the reflection and
   `ReflectsD`, or from Σ-closure.
3. Accessible: the generators of the meet are the sum of the two
   generating families (index `lgen_indices f + lgen_indices g`); a
   type is local for the sum iff it is local for each.
4. Lex, departure from RSS's composite-functor sentence: for
   `A` connected for the meet, `L (O A)` is contractible. By `Lex O`,
   `O (x = y) ≃ (η x = η y)` in `O A` (`equiv_path_O`); by `Lex L`, the
   `L`-reflection of that is a path type of `L (O A)`, hence
   contractible. So `x = y` is connected for the meet, and
   `lex_from_isconnected_paths` concludes.
5. Topological: the sum of two families of propositions is one.

**Lemmas in build order.** All names proposed; in `a scratch file`.

(L1) The meet as a reflective subuniverse (complete, with two tests).

```coq
Definition meet_rsu (L O : ReflectiveSubuniverse)
  (pres : forall X, In O X -> In O (L X)) : ReflectiveSubuniverse.
Proof.
  snapply (Build_ReflectiveSubuniverse (MeetRSU L O)).
  - intro X.
    pose proof (pres (O X) _).
    exact (prereflects_plus_inO L O X).
  - intro X.
    pose proof (pres (O X) _).
    exact (reflects_plus_inO L O X).
Defined.

Example meet_rsu_in (L O : ReflectiveSubuniverse) pres (X : Type)
  : In (meet_rsu L O pres) X = (In L X * In O X) := idpath.

Example meet_rsu_reflector (L O : ReflectiveSubuniverse) pres (X : Type)
  : O_reflector (meet_rsu L O pres) X = L (O X) := idpath.
```

(L2) Modality, with its modal types.

```coq
Definition meet_modality (L O : Modality)
  (pres : forall X, In O X -> In O (L X)) : Modality.

Example meet_modality_in (L O : Modality) pres (X : Type)
  : In (meet_modality L O pres) X <-> (In L X * In O X).
```

(L3) Accessible.

```coq
Definition isaccrsu_meet (L O : ReflectiveSubuniverse) `{IsAccRSU L} `{IsAccRSU O}
  (pres : forall X, In O X -> In O (L X))
  : IsAccRSU (meet_rsu L O pres).

Definition isaccmodality_meet (L O : Modality) `{IsAccModality L} `{IsAccModality O}
  (pres : forall X, In O X -> In O (L X))
  : IsAccModality (meet_modality L O pres).
```

(L4) Lex.

```coq
Definition lex_meet_modality (L O : Modality) `{Lex L} `{Lex O}
  (pres : forall X, In O X -> In O (L X))
  : Lex (meet_modality L O pres).
```

(L5) Topological, written out because `Topological` needs the
accessibility instance by name.

```coq
Definition topological_meet (L O : Modality) `{IsAccModality L} `{IsAccModality O}
  `{Topological L} `{Topological O}
  (pres : forall X, In O X -> In O (L X))
  : forall i, IsHProp (@acc_ngen _ (isaccmodality_meet L O pres) i).
```

`meet_modality_in` is stated as `<->`, not `=`, because a modality built
by `Build_Modality'` may not keep `MeetRSU`'s predicate definitionally;
if (L2) is built on `meet_rsu`'s subuniverse, make it `idpath`.

**Already in Quince.** `SyntheticHomotopy/ModalityMeet.v`: `MeetRSU`,
`PlusRSU` (`L (O X)`), `prereflects_plus_inO`, `reflects_plus_inO` (for
`In O (PlusRSU X)`). `LexModality.v`: `equiv_path_O`. `LexCharacterize.v`:
`lex_from_isconnected_paths`. `TopologicalModality.v`: `Topological`,
`lex_topological`. Kernel: `Build_ReflectiveSubuniverse`,
`Build_Modality'`, `inO_sigma`, `IsAccRSU`, `IsAccModality`. Missing:
(L1)–(L5); `ModalityMeet` never builds the meet as a
`ReflectiveSubuniverse`.

**Obstacles.** None classical. Accessibility is stated for the
subuniverse in one universe; generators of the sum family must live in
the same universe as both families (`LocalGenerators@{a}`).

**Split.** One sub-node, (b3-x1): (L1)–(L5). RSS Thm. 3.30, p. 55, Thm.
3.25 (i), p. 53, Thm. 3.29, p. 55.

**Faults in the source.** None. RSS's lex case is one sentence (p. 55:
the composite of two lex functors is lex); route step 4 supplies the
detail.

**Checked against.** RSS pp. 53–55 (page text); scratch
`a scratch file` at `f34319d0`.

**Checked against.** Rijke, Shulman and Spitters, arXiv 1706.07526v6, pp.
53, 55 (page text). The Quince declarations named were found by `git grep`
at `5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Universes (a2)

Ready. Every prerequisite is present: `Hierarchy/Smallness` (Universes
(a)), section 31's homotopy groups and Eilenberg–Mac Lane uniqueness.

**Statements.** Christensen.

- (F1) Prop. 2.8, p. 5: for `n ≥ 0` and an `n`-truncated `X`, `X` is
  small iff `π₀(X)` is small and `πᵢ(X, x)` is small for every `i : ℕ`
  and `x : X`. Small means equivalent to a type of the smaller universe
  (p. 3), Quince's `IsSmall@{i j}`.
- The proof (p. 5) inducts on `n` through `X ≃ Σ_{y : ‖X‖ₘ} fib_{|−|}(y)`
  and uses, for the fibre `F` over `|x′|`, that a pointed, `m`-connected,
  `(m+1)`-truncated type is an Eilenberg–Mac Lane space [BDR, Thm. 5.1],
  with `G ≃ π_{m+1}(X, x′)`, and that the construction of `K(G, m+1)`
  [LF] keeps it small.

**Route.** Written here, following the proof on p. 5. Christensen's
proof is complete given the two cited facts, both of which Quince has
in some form, so a session can follow it; the universe step (L6) is
not in the source.

1. "Only if": (L1) and (L2), then iterate (L2) and apply (L1) at `0`
   for `π_k`.
2. "If", by induction on `n`. At `0`, `X ≃ Tr 0 X`
   (`issmall_equiv_issmall`).
3. At `m + 1`: `X ≃ Σ_{y : Tr m X} hfiber tr y`; by the induction
   hypothesis `Tr m X` is small (its `π₀` is `X`'s, its `πᵢ` are `X`'s
   for `i ≤ m` and contractible above, `issmall_contr`; reduce to points
   `tr x` with `ishprop_issmall`). Then `sigma_closed_issmall`.
4. For the fibre, smallness is a proposition, so take `y = tr x′`:
   `ptrfib m X x′` is `m`-connected (L4) and `(m+1)`-truncated (L4),
   so `pequiv_em_connected_truncated` gives
   `K(pi_group m (ptrfib m X x′), m+1) ≃* ptrfib m X x′`, and (L5) gives
   `pi_group m (ptrfib m X x′) ≅ pi_group m [X, x′]`, small by
   hypothesis.
5. (L6): transfer the group structure along `equiv_smalltype` to a group
   in the small universe, and `pequiv_em_fmap` of the isomorphism.

**Lemmas in build order.** All names proposed; in `a scratch file`,
inside `Section Pi` with `Universes i j.` and `Context \`{Univalence}.`

(F1) Prop. 2.8.

```coq
Theorem issmall_iff_issmall_pi (n : nat) (X : Type@{j}) `{IsTrunc n X}
  : IsSmall@{i j} X
    <-> IsSmall@{i j} (Tr 0 X)
        * (forall (k : nat) (x : X), IsSmall@{i j} (pi_pset k [X, x])).
```

(L1) Truncations of small types are small.

```coq
Definition issmall_tr (m : trunc_index) (X : Type@{j}) (s : IsSmall@{i j} X)
  : IsSmall@{i j} (Tr m X).
```

(L2) Path types of small types are small.

```coq
Definition issmall_paths (X : Type@{j}) (s : IsSmall@{i j} X) (x y : X)
  : IsSmall@{i j} (x = y).
```

(L3) The pointed fibre of `tr : X → Tr m X` over `tr x′` (a definition).

```coq
Definition ptrfib (m : trunc_index) (X : Type@{j}) (x' : X) : pType
  := [hfiber (@tr m X) (tr x'), (x'; idpath)].
```

(L4) It is `m`-connected, and `(m+1)`-truncated when `X` is.

```coq
Definition isconnected_ptrfib (m : nat) (X : Type@{j}) (x' : X)
  : IsConnected m (ptrfib m X x').

Definition istrunc_ptrfib (m : nat) (X : Type@{j}) `{IsTrunc m.+1 X} (x' : X)
  : IsTrunc m.+1 (ptrfib m X x').
```

(L5) Its `π_{m+1}` is `X`'s, from the long exact sequence, `Tr m X`
having trivial `π_{m+1}` and `π_{m+2}` (`contr_pi_succ_istrunc`).

```coq
Definition grp_iso_pi_ptrfib (m : nat) (X : Type@{j}) (x' : X)
  : GroupIso (pi_group m (ptrfib m X x')) (pi_group m [X, x']).
```

(L6) An Eilenberg–Mac Lane space of a group with small carrier is small.

```coq
Definition issmall_em (G : Group@{j}) (n : nat) (s : IsSmall@{i j} G)
  : IsSmall@{i j} (K(G, n)).
```

Index test, in a scratch file:

```coq
Example pi_pset_zero (X : pType) : pi_pset 0 X = pTr 0 X := idpath.
```

A test by hand: at `n = 0` (F1) says a set is small iff its set of
components is, true since `X ≃ Tr 0 X`; and Christensen notes (p. 5)
that `πᵢ` for `i > n` is contractible, hence small, so the hypothesis
binds only for `i ≤ n`.

**Already in Quince.**

- `Hierarchy/Smallness.v`: `IsSmall` (kernel's, with `smalltype`,
  `equiv_smalltype`), `ishprop_issmall`, `issmall_equiv_issmall`,
  `sigma_closed_issmall`, `issmall_contr`. Its header cites
  Christensen's Lemma 2.3 and Remark 2.9.
- `SyntheticHomotopy/EMSpaceUnique.v`: `pequiv_em_connected_truncated :
  K(pi_group n X, n.+1) <~>* X` for `IsConnected n X`, `IsTrunc n.+1 X`
  (Christensen's [BDR, Thm. 5.1]). `EMSpace.v`: `EilenbergMacLane`.
  `EMSpaceFunctor.v`: `pequiv_em_fmap` (of a `GroupIso`).
- `SyntheticHomotopy/HomotopyGroup.v`: `pi_pset`, `pi_group`;
  `HomotopyGroupConnMap.v`: `contr_pi_succ_istrunc`; `HomotopyLESGroups`
  for (L5).
- Missing: (F1), (L1), (L2), (L4)–(L6).

**Obstacles.** Universes. `IsSmall@{i j}` needs `i < j`-style
constraints (Smallness's header: `i < k < u`, `j <= k`), and (L6) maps a
group of universe `i` to one of `j`; `pequiv_em_fmap` takes
`GroupIso G H` with both groups in one universe unless its polymorphism
allows two, which was not checked. If it does not, compare the two
Eilenberg–Mac Lane spaces through `pequiv_em_connected_truncated` at the
smaller one. (`pitfalls.md`, Universes: diagnosis and sections.) No
propositional resizing is needed: the proof uses only Σ-closure and
the Eilenberg–Mac Lane facts, as Christensen's does.

**Split.**

- (a2-x1) (L1)–(L5): Christensen p. 5, the proof's fibre analysis.
- (a2-x2) (L6) and (F1): Prop. 2.8, p. 5.

**Faults in the source.** None found.

**Checked against.** Christensen pp. 3–5 (rendered p. 5); scratch
`a scratch file` at `f34319d0`.

**Checked against.** Christensen, arXiv 2109.06670v3, p. 5 (rendered pages),
p. 4 (page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Finite types (b2)

Short hint: the Book's proofs of Lemma 10.2.9 and Corollaries 10.2.11
and 10.2.13 are complete, given Schröder–Bernstein (Theorem 10.2.10)
and Cantor (Theorem 10.2.12), which Quince has. This row continues
Finite types (b), `OrderTheory/Cardinal` and `Injection`.

**Statements.** HoTT Book, first edition, section 10.2.

- F1. Lemma 10.2.9, p. 354: for (i) an injection `A → B` and (ii) a
  surjection `B → A`, under excluded middle: given `a₀ : A`,
  (i) → (ii); so if `A` is merely inhabited, (i) → merely (ii); under
  the axiom of choice, (ii) → merely (i).
- F2. Corollary 10.2.11, p. 355: under excluded middle,
  `(α ≤ β) → (β ≤ α) → (α = β)` for cardinals.
- F3. Corollary 10.2.13, p. 355: under excluded middle, for every
  cardinal `α` there is `β` with `α ≤ β` and `α ≠ β`; the proof takes
  `β = 2^α`.
- F4. Compatibility of `≤` with the semiring operations: the sentence
  "We may likewise show that cardinal inequality is compatible with the
  semiring operations." (p. 354, just before Lemma 10.2.9), with no
  proof.

Departures, on purpose: F1's sets are `IsHSet` types (`HSet` in the
choice bullet, since `AxiomOfChoice` quantifies over `HSet`); F3's `β`
is data; F4 is stated on the right factor (`a + c`, `a * c`); the left
forms follow by `card_plus_comm` and `card_mult_comm`.

**Route.** The Book's. F1: decide the fibre of `f` at `b`, a
proposition since `f` is injective into a set (p. 354). F2: strip
truncations and apply `schroeder_bernstein_hset`, then `path_hset`
(p. 355). F3: `a ↦ (a' ↦ decide (a = a'))` is injective, and an
injection `(A → 2) → A` with the constant map as point would give, by
F1, a surjection `A → (A → 2)`, which `cantor_bool` refutes (p. 355).
F4: `functor_sum f idmap` and `functor_prod f idmap` are injective.

**Lemmas in build order.**

L1. F1, first bullet, as a retraction, then as the Book states it.

```coq
Lemma injection_retraction `{ExcludedMiddle} (a0 : A) (f : A -> B) `{!IsInjective f}
  : {g : B -> A & forall a, g (f a) = a}.
Lemma injection_surjection `{ExcludedMiddle} (a0 : A) (f : A -> B) `{!IsInjective f}
  : {g : B -> A & IsSurjection g}.
```

L2. F1, second bullet. L1 and L2 sit in a section with
``Context {A B : Type} `{IsHSet A} `{IsHSet B}.``

```coq
Lemma injection_surjection_merely `{ExcludedMiddle} (ha : merely A)
  : merely {f : A -> B & IsInjective f} -> merely {g : B -> A & IsSurjection g}.
```

L3. F1, third bullet.

```coq
Lemma surjection_injection_merely (ac : AxiomOfChoice) (A B : HSet) (g : B -> A)
  `{!IsSurjection g} : merely {f : A -> B & IsInjective f}.
```

L4, L5. F4. L4 to L7 sit in a section with `` Context `{Univalence}. ``

```coq
Lemma leq_card_plus_r (a b c : Card) : leq_card a b -> leq_card (a + c) (b + c).
Lemma leq_card_mult_r (a b c : Card) : leq_card a b -> leq_card (a * c) (b * c).
```

L6. F2.

```coq
Theorem leq_card_antisym `{ExcludedMiddle} (a b : Card)
  : leq_card a b -> leq_card b a -> a = b.
```

L7. F3.

```coq
Theorem card_lt_power `{ExcludedMiddle} (a : Card)
  : {b : Card & prod (leq_card a b) (a <> b)}.
```

A test, proved by `idpath`: the witness `2^α` is `exp_card α 2`, whose
argument order is (exponent, base).

```coq
Example exp_card_bool_unit `{Funext}
  : exp_card (card Unit) (card Bool) = tr (Build_HSet (Unit -> Bool)) := idpath.
```

**Already in Quince.** `OrderTheory/Cardinal`: `Card`, `card`,
`leq_card` (merely an injection), `exp_card`, `leq_card_refl`,
`leq_card_trans`, `card_plus_comm`, `card_mult_comm`.
`OrderTheory/Choice`: `AxiomOfChoice`. `OrderTheory/Injection`:
`Injection`, `InjectsInto`. `Combinatorics/SchroederBernstein`:
`schroeder_bernstein_hset` (Theorem 10.2.10, under `ExcludedMiddle` and
`Funext`). `Combinatorics/Cantor`: `cantor_bool` (no surjection
`A → (A → Bool)`, Theorem 10.2.12). `Cardinal`'s header says Lemma
10.2.9 to Corollary 10.2.13 are not there; nothing else states them.

**Obstacles.** `ExcludedMiddle` is a hypothesis of F1's first two
bullets, F2 and F3, as in the Book; F1's third bullet takes
`AxiomOfChoice` as an argument. Layer: L6 and L7 need
`Combinatorics/SchroederBernstein` and `Cantor`, which `OrderTheory/`
may not import (preamble), so they go to `Algebra/` unless the owner
changes the layer table. Re-proving Cantor's diagonal locally would
avoid `Cantor` for L7, but not Schröder–Bernstein for L6.

**Split.** Sub-nodes Finite types (b2a) and (b2b).

- (b2a) L1 to L5, F1 and F4: `OrderTheory/CardinalOrder.v`. Locators
  p. 354.
- (b2b) L6, L7 and the test, F2 and F3: `Algebra/CardinalAntisym.v`,
  after (b2a). Locators p. 355.

**Faults in the source.** None found on pp. 354–355.

**Checked against.** The HoTT Book, first edition, pp. 354–355 (rendered
pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
