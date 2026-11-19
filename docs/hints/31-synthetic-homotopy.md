# Hints: 31. Synthetic homotopy theory

Hints for the absent original nodes of section 31 of the [concept
map](../concept-map/31-synthetic-homotopy.md); [README.md](README.md) says
what a hint holds. The statements below typecheck, with their proofs
`Admitted` unless a proof is shown, against Quince `f34319d0`.

The homotopy-groups rows follow Brunerie, *On the homotopy groups of
spheres in homotopy type theory*, arXiv 1606.05916v1 (printed page = PDF
page − 8), and Buchholtz, Christensen, Taxerås Flaten and Rijke,
*Central H-spaces and banded types*, arXiv 2301.02636v1 (printed page =
PDF page). The descent row follows agda-unimath at commit `75518656`, by
file and line.

## Homotopy groups (d3c)

Ready. Every prerequisite is present: section 32's Joins (b) and (c)
give `equiv_join_sphere`, the wedge and `wedge_incl`. One piece no row
holds, the 3 × 3 lemma for pushouts, is sub-node (x1) below.

**Statements.** Brunerie, Section 3.3.

- (F1) Prop. 3.3.2, p. 82: for types `A`, `B` there is
  `W_{A,B} : A ∗ B → ΣA ∨ ΣB` with `ΣA × ΣB ≃ 1 ⊔^{A∗B} (ΣA ∨ ΣB)`, the
  induced map `ΣA ∨ ΣB → ΣA × ΣB` being the wedge inclusion `i^∨`
  (defined p. 34). The proof (p. 82) defines `W(inl a) := inr(north)`,
  `W(inr b) := inl(north)`, and sends `push(a, b)` to a composite of
  `ap_inr(φ_B(b))`, `push(⋆₁)` and `ap_inl(φ_A(a))`, where
  `φ_A(a) := merid(a) · merid(⋆_A)⁻¹` (p. 33). Departure: stated here for
  pointed `A`, `B` (see Faults).
- (F2) Prop. 3.3.1, p. 81: for `n, m ≥ 1` there is
  `W_{n,m} : S^{n+m−1} → Sⁿ ∨ Sᵐ` with `Sⁿ × Sᵐ ≃ 1 ⊔^{S^{n+m−1}} (Sⁿ ∨ Sᵐ)`,
  the induced map being `i^∨`. Proof p. 82: (F1) at `A = S^{n−1}`,
  `B = S^{m−1}`, with `S^{n−1} ∗ S^{m−1} ≃ S^{n+m−1}` (Prop. 1.8.8,
  p. 38). Departure: Quince indexes by `n, m ≥ 0`, so its
  `whitehead_sphere n m` is Brunerie's `W_{n+1,m+1}`, from
  `S^{n+m+1}`.
- (F3) Def. 3.3.3, p. 83: for a pointed `X` and `n, m ≥ 1`, the
  Whitehead product `[−, −] : πₙ(X) × πₘ(X) → π_{n+m−1}(X)`, composing
  `α ∨ β : Sⁿ ∨ Sᵐ → X` with `W_{n,m}`, elements of homotopy groups
  being represented by maps from spheres.
- (F4) The 3 × 3 lemma, Lemma 1.8.3, p. 34 (sketch of proof pp. 35–36,
  Agda proof cited there as [Bru15]): for a 3 × 3 diagram of spans with
  four filled squares, the pushout of the pushouts of the columns is
  equivalent to the pushout of the pushouts of the rows. Prop. 1.8.4,
  p. 36: the pushout of `A ← A → B` (identity and `f`) is `B`. Prop.
  1.8.5, pp. 36–37: pushouts commute with `− × X`.

**Route.** Written here, following Brunerie's proof of Prop. 3.3.2.

1. Build the 3 × 3 lemma (F4), at least for diagrams whose corner types
   and maps are given; Brunerie (p. 38) warns that Prop. 3.3.2 uses an
   instance whose filler `H11` is not constant, so the degenerate
   special cases are not enough.
2. Apply it to Brunerie's diagram on p. 82: rows `ΣA ← B → 1`,
   `B ← A × B → A`, `B ← B → 1`, with the filler
   `α(x, y) := merid(x) : north = south`. Identify the row pushouts: the
   top row with `ΣA ∨ ΣB`, the middle with `A ∗ B`, the bottom with `1`.
   Identify the column pushouts: the outer two with `ΣA`, the middle
   with `ΣA × B`, and the two horizontal maps with `fst`, the left one
   by suspension induction using `α`. Brunerie states these
   identifications without citing; that Props. 1.8.4 and 1.8.5 supply
   the bottom row and the middle column is inferred here.
3. The pushout of the column pushouts is then `ΣA × ΣB` (p. 82). Read
   off `W` as the induced map from the middle row to the top row, and
   compute it on `push(a, b)`; this is where the corrected composite
   (Faults) appears.
4. Check that the induced map `ΣA ∨ ΣB → ΣA × ΣB` is `wedge_incl`; by
   `wedge_up` it is enough to compare the two restrictions and the
   pointing.
5. Spheres: precompose `whitehead_map (psphere n) (psphere m)` with the
   inverse of `pequiv_pjoin_sphere n m`. The Whitehead product of pointed
   maps is `wedge_rec a b o* whitehead_sphere n m`; on homotopy groups it
   is induced through `pmap_from_psphere_iterated_loops` and `Trunc`
   functoriality, being well defined because pointed homotopic maps give
   pointed homotopic composites.

An alternative to steps 1–3, not in the source: prove that
`ΣA × ΣB` has the universal property of the pushout directly, mapping
out of `ΣA × ΣB` by currying and suspension recursion twice. It avoids
the general 3 × 3 lemma but needs the same coherence in the `push`
case.

**Lemmas in build order.** All names proposed.

(L1) Brunerie's `W_{A,B}` for pointed `A`, `B`, made pointed.

```coq
Definition whitehead_map (A B : pType) : pjoin A B ->* psusp A \/ psusp B.
```

(L2) (F1): `ΣA × ΣB` is the cofibre of `W`, compatibly with `i^∨`.

```coq
Theorem equiv_prod_susp_cofiber_whitehead (A B : pType)
  : { e : Pushout (fun _ : pjoin A B => tt) (whitehead_map A B) <~> psusp A * psusp B
    & e o pushr == wedge_incl (psusp A) (psusp B) }.
```

(L3) (F2): the sphere version, `W_{n+1,m+1} : S^{n+m+1} → S^{n+1} ∨ S^{m+1}`
(typechecked as a definition, not admitted, over (L1)).

```coq
Definition whitehead_sphere (n m : nat)
  : psphere (nat_add n m.+1) ->* psphere n.+1 \/ psphere m.+1
  := whitehead_map (psphere n) (psphere m) o* (pequiv_pjoin_sphere n m)^-1*.
```

(L4) The Whitehead product of pointed maps out of spheres (a definition).

```coq
Definition whitehead_pmap {X : pType} {n m : nat}
  (a : psphere n.+1 ->* X) (b : psphere m.+1 ->* X)
  : psphere (nat_add n m.+1) ->* X
  := wedge_rec a b o* whitehead_sphere n m.
```

(L5) (F3) on homotopy groups, `π_{n+1} X × π_{m+1} X → π_{n+m+1} X`.

```coq
Definition whitehead_product `{Funext} (X : pType) (n m : nat)
  : pi_pset n.+1 X -> pi_pset m.+1 X -> pi_pset (nat_add n m.+1) X.
```

Index test, in a scratch file: `whitehead_sphere 1 1` has domain `S³`.

```coq
Example whitehead_sphere_dom_11 : psphere (nat_add 1 2) = psphere 3 := idpath.
```

A test by hand, from memory: at `A = B = S⁰`, `W_{1,1} : S¹ → S¹ ∨ S¹`
should be the commutator loop, and (L2) the torus as the cofibre of
the commutator, which Quince's `TorusCircles` could confirm.

The 3 × 3 lemma (sub-node (x1)) was not written as a Rocq statement: its
data are nine types, twelve maps and four fillers, and the shape is a
design choice for the session. Model the fillers as homotopies in the
style of the kernel's `Colimits.Pushout` (`functor_pushout` takes two
commuting homotopies).

**Already in Quince.**

- `SyntheticHomotopy/JoinCore.v`: `JoinT`, `pjoin` (pointed at
  `joinl pt`). `SyntheticHomotopy/JoinSusp.v`: `equiv_join_sphere n m :
  JoinT (Sphere n.-1) (Sphere m.-1) <~> Sphere (n + m).-1`, and
  `pequiv_pjoin_sphere n m : pjoin (psphere n) (Sphere m) <~>* psphere
  (n + m.+1)`, pointed by `1` (Brunerie's Prop. 1.8.8).
- `SyntheticHomotopy/Wedge.v`: `Wedge` (the kernel's `Pushout` of the
  two base points, `pushl` on the left), `wedge_rec`, `wedge_incl :
  X \/ Y ->* X * Y`, and `wedge_up` (a pointed map out of a wedge is
  determined by its restrictions).
- `SyntheticHomotopy/PointedSusp.v`: `psusp`, `loop_susp_unit` (Brunerie's
  `φ`).
- `SyntheticHomotopy/SphereLoops.v`: `pmap_from_psphere_iterated_loops n
  X : (psphere n ->** X) <~>* iterated_loops n X`.
- `SyntheticHomotopy/HomotopyGroup.v`: `pi_pset`, `pi_fmap`.
- Missing: the 3 × 3 lemma for pushouts (searched: `git grep -i`
  for `3x3`, `3 × 3`, `three_by_three`, `pushout_assoc` finds only
  `Categories/WildThreeByThree`, Mac Lane's lemma for abelian
  categories, which is unrelated), Brunerie's Props. 1.8.4 and 1.8.5,
  and everything in (L1)–(L5).

**Obstacles.** None classical: every step is constructive, and only
`Funext` is needed (for `pmap_from_psphere_iterated_loops`). The work
is path algebra in the `push` case of the 3 × 3 lemma and of (L2).
`pjoin A B` takes `B : Type`; `pjoin (psphere n) (psphere m)` works
by coercion. The `+` on `nat` needs `nat_add` or a file without
`hierarchy_scope` (`pitfalls.md`, Notations).

**Split.**

- (d3c-x1) The 3 × 3 lemma (F4) and Props. 1.8.4, 1.8.5. Brunerie
  pp. 34–37. One file, perhaps `SyntheticHomotopy/PushoutThreeByThree`.
- (d3c-x2) (L1), (L2): Prop. 3.3.2, p. 82, over (x1), corrected as in
  Faults.
- (d3c-x3) (L3)–(L5): Prop. 3.3.1, p. 81, and Def. 3.3.3, p. 83, with
  the index test.

**Faults in the source.**

- Brunerie p. 82, the definition of `ap_{W_{A,B}}(push(a, b))`: the
  printed composite `ap_inr(φ_B(b)) · push(⋆₁) · ap_inl(φ_A(a))` does
  not compose. The path must run from `W(inl(a)) = inr(north)` to
  `W(inr(b)) = inl(north)`, but `push(⋆₁)` runs from `inl` to `inr`
  (pushout convention p. 32, wedge p. 33). Corrected:
  `ap_inr(φ_B(b)) · push(⋆₁)⁻¹ · ap_inl(φ_A(a))`. Checked by typing the
  endpoints by hand on the rendered p. 82, with `·` in diagrammatic
  order as in `φ_A`'s definition on p. 33.
- Brunerie p. 82, Prop. 3.3.2 says "two types", but the proof's formula
  uses `φ_A` and `φ_B`, which p. 33 defines only for pointed types.
  Corrected: `A`, `B` pointed, which the sphere case (`S^{n−1}`, `n ≥ 1`)
  satisfies. Checked by reading pp. 33 and 82.

**Checked against.** Brunerie pp. 32–38, 81–83 (rendered pp. 81–83);
Quince declarations by `git grep` at `5b0ed38c`; statements typechecked
in `a scratch file` at `f34319d0`.

**Checked against.** Brunerie, thesis, arXiv 1606.05916v1, pp. 81–82
(rendered pages), pp. 32–34, 36, 38, 83 (page text). The Quince declarations
named were found by `git grep` at `5b0ed38c`; the statements typecheck at
`f34319d0`, with their proofs `Admitted` unless a proof is shown, in a
scratch file outside the repository.

## Homotopy groups (d3d)

Blocked. The first two clauses wait on (d3c) and on the H-space
structure on `S³`, which is sub-node (b3-x2) of section 32's H-spaces
(b3); the third waits on (d3e). The row's "needs" clause is accurate.

**Statements.** BCFR.

- (F1) Prop. 2.14, first sentence, p. 7: `Sⁿ` merely admits an H-space
  structure iff `[ιₙ, ιₙ] = 0`. BCFR's H-spaces are coherent (Def. 2.1,
  pp. 3–4), Quince's `IsCohHSpace`. Departure: stated for `n ≥ 1`
  (`psphere n.+1`); the Whitehead product is defined only there.
- (F2) Prop. 2.14, second sentence, p. 7: for even `n > 0`, `Sⁿ` has no
  H-space structure. The proof uses Brunerie Prop. 5.4.4, p. 115 (row
  (d3e)).
- (F3) Cor. 2.16, p. 7: the suspension map `π₅(S³) → π₆(S⁴)` is an
  isomorphism. It follows from Prop. 2.15, p. 7 (the unit
  `A →* ΩΣA` of a left-invertible H-space has a pointed retraction),
  which Quince has.
- The proof of (F1) uses Def. 2.8, p. 6 (`(α, β)`-extensions: a pointed
  `f : B × C →* A` with a pointed homotopy `f ∘ i^∨ = α ∨ β`), Lemma
  2.10, p. 6 (H-space structures on `A` are `(id, id)`-extensions),
  Lemma 2.11, p. 6 (an H-space has `(α, β)`-extensions for all `α`,
  `β`), Prop. 2.12, p. 6 (for `α : Sᵐ →* A`, `β : Sⁿ →* A`, `m, n > 0`,
  the `(α, β)`-extensions are the witnesses that `[α, β]` is constant as
  a pointed map) and Cor. 2.13, p. 7.

**Route.** Short, since the row is blocked.

1. (F1) →: Lemma 2.11 gives an `(ι, ι)`-extension; Prop. 2.12 turns it
   into a null-homotopy of `[ι, ι]`.
2. (F1) ←: Prop. 2.12 and then Lemma 2.10, under `merely`.
3. Prop. 2.12 from (d3c)'s (L2): an extension is a map out of
   `Sⁿ × Sᵐ` restricting to `α ∨ β`; by (L2) that is a map out of the
   cofibre of `W`, i.e. a null-homotopy of `(α ∨ β) ∘ W = [α, β]`. The
   pointed bookkeeping is BCFR's p. 6 diagram: the lower triangle has a
   unique filler.
4. (F3): `isequiv_pi_connected_hspace` at `n = 2` and `X = S³` with
   (b3-x2)'s `ishspace_s3`, then `π₅(ΩS⁴) ≅ π₆(S⁴)` as `pin_sn` does it
   (`grp_iso_pi1_pequiv` of `pequiv_iloops_unfold`). This typechecks
   now, over the admitted (b3-x2).
5. (F2): if `Sⁿ` had a structure, (F1) would make `[ιₙ, ιₙ] = 0`, so its
   Hopf invariant would be `0`, against (d3e)'s `H([ιₙ, ιₙ]) = 2`.

**Lemmas in build order.** All names proposed; they live in
`a scratch file` and `a scratch file`.

(L1) BCFR Def. 2.8, a definition (typechecked, not admitted).

```coq
Definition pextension {A B C : pType} (a : B ->* A) (b : C ->* A) : Type
  := { f : B * C ->* A & f o* wedge_incl B C ==* wedge_rec a b }.
```

(L2) Lemma 2.10.

```coq
Definition equiv_iscohhspace_pextension `{Funext} (A : pType)
  : IsCohHSpace A <~> pextension (@pmap_idmap A) (@pmap_idmap A).
```

(L3) Lemma 2.11 (`(b, c) ↦ α(b) · β(c)`).

```coq
Definition pextension_hspace {A B C : pType} `{IsCohHSpace A}
  (a : B ->* A) (b : C ->* A) : pextension a b.
```

(L4) Prop. 2.12, over (d3c)'s `whitehead_pmap`.

```coq
Definition equiv_pextension_whitehead `{Funext} {X : pType} {n m : nat}
  (a : psphere n.+1 ->* X) (b : psphere m.+1 ->* X)
  : pextension a b <~> (whitehead_pmap a b ==* pconst).
```

(L5) Cor. 2.13.

```coq
Definition whitehead_pmap_hspace `{Funext} {X : pType} `{IsCohHSpace X} {n m : nat}
  (a : psphere n.+1 ->* X) (b : psphere m.+1 ->* X)
  : whitehead_pmap a b ==* pconst.
```

(L6) (F1).

```coq
Theorem merely_hspace_sphere_iff `{Funext} (n : nat)
  : merely (IsCohHSpace (psphere n.+1))
    <-> merely (whitehead_pmap (@pmap_idmap (psphere n.+1)) (@pmap_idmap (psphere n.+1))
                ==* pconst).
```

(L7) (F3), as a bijection on `π₅`: a complete definition over (b3-x2).

```coq
Definition isequiv_pi5_s3 `{Univalence}
  : IsEquiv (pi_fmap 5 (loop_susp_unit (psphere 3)))
  := @isequiv_pi_connected_hspace _ 2 (psphere 3) (isconnected_sn 1) ishspace_s3.
```

(L8) (F3) as a group isomorphism.

```coq
Definition grp_iso_pi5_s3_pi6_s4 `{Univalence}
  : GroupIso (pi_group 4 (psphere 3)) (pi_group 5 (psphere 4)).
```

Index tests, in `a scratch file`:

```coq
Example pi_group_4_s3 (H : Univalence)
  : pi_group 4 (psphere 3) = Pi1.Pi1 (iterated_loops 4 (psphere 3)) := idpath.
Example psusp_s3 : psusp (Sphere 3) = psphere 4 := idpath.
```

(F2) is not typechecked: the Hopf invariant does not exist (row (d3e)).
As a statement: for even `n ≥ 2`, `IsCohHSpace (psphere n) -> Empty`.

**Already in Quince.**

- `SyntheticHomotopy/Hopf.v`: `hopf_retraction`, BCFR Prop. 2.15 (cited
  there by number and page).
- `SyntheticHomotopy/PiSpheresHopf.v`: `isequiv_pi_connected_hspace` (for
  an `n`-connected H-space `X`, `pi_fmap (2n+1) (loop_susp_unit X)` is an
  equivalence), `grp_iso_pi_connected_hspace`, and `pin_sn`, whose
  proof shows the passage from `π(ΩΣX)` to `π(ΣX)`.
- `SyntheticHomotopy/Spheres.v`: `isconnected_sn n : IsConnected n.+1
  (Sphere n.+2)`.
- `SyntheticHomotopy/Wedge.v`: `wedge_rec`, `wedge_incl`.
- `SyntheticHomotopy/HSpaceCoherent.v`: `IsCohHSpace`.
- Missing: (d3c), the `S³` structure (b3-x2), the Hopf invariant (d3e),
  and (L1)–(L6), (L8).

**Obstacles.** None classical. The `merely` in (F1) is the kernel's
`merely` (propositional truncation); both directions map through it.
(L2) needs the pointed reshuffling BCFR calls straightforward; Quince's
`equiv_iscohhspace_psect` (`HSpaceModuli`) did a similar reshuffle for
pointed sections and is the model.

**Split.**

- (d3d-x1) (L1)–(L6): BCFR Def. 2.8, Lemmas 2.10–2.11, Prop. 2.12, pp.
  6, Cor. 2.13, Prop. 2.14 first sentence, p. 7. After (d3c). H-spaces
  (b4) also needs (L1) and (L4).
- (d3d-x2) (L7), (L8): Cor. 2.16, p. 7. After (b3-x2).
- (d3d-x3) (F2): Prop. 2.14 second sentence, p. 7. After (d3e).

**Faults in the source.** BCFR p. 7, proof of Prop. 2.14: it says
Brunerie showed `[ιₙ, ιₙ] = 2` in `π_{2n−1}(Sⁿ)` for even `n > 0`,
citing Brunerie's Prop. 5.4.4. Brunerie's Prop. 5.4.4 (p. 115) says the
Hopf invariant of `∇ ∘ W_{n,n}` (which is `[ιₙ, ιₙ]` by Def. 3.3.3) is
`2`; `π_{2n−1}(Sⁿ)` need not be `ℤ`. Corrected: `H([ιₙ, ιₙ]) = 2`, so
`[ιₙ, ιₙ] ≠ 0`, `H` being a homomorphism (Brunerie Prop. 5.4.3).
Checked on the rendered BCFR p. 7 and Brunerie p. 115.

**Checked against.** BCFR pp. 3–7 (rendered p. 7); Brunerie pp. 83,
114–115 (rendered p. 114); Quince by `git grep` at `5b0ed38c`; scratch
files at `f34319d0`.

**Checked against.** Buchholtz, Christensen, Taxerås Flaten and Rijke, arXiv
2301.02636v1, p. 7 (rendered pages), p. 6 (page text); Brunerie, thesis,
arXiv 1606.05916v1, p. 115 (page text). The Quince declarations named were
found by `git grep` at `5b0ed38c`; the statements typecheck at `f34319d0`,
with their proofs `Admitted` unless a proof is shown, in a scratch file
outside the repository.

## Homotopy groups (d3e)

Blocked, in practice a far target. Quince has no cohomology of spaces:
`git grep -i` for `cohomology`, `cup` and `James` over `theories/` finds
only de Rham cohomology in `Differential/`. The row's "needs" clause is
accurate.

**Statements.** Brunerie, Chapter 5.

- (F1) Def. 5.4.1, p. 113: for a pointed `f : S^{2n−1} → Sⁿ`,
  `C_f := 1 ⊔^{S^{2n−1}} Sⁿ`, `α_f := (i*)⁻¹(cₙ) : Hⁿ(C_f)` and
  `β_f := p*(c_{2n}) : H^{2n}(C_f)`, with `i : Sⁿ → C_f` the inclusion
  and `p : C_f → S^{2n}` the collapse (p. 114).
- (F2) Def. 5.4.2, p. 114: the Hopf invariant `H(f) : ℤ` is the integer
  with `α_f ⌣ α_f = H(f) β_f`.
- (F3) Prop. 5.4.3, pp. 114–115: `H : π_{2n−1}(Sⁿ) → ℤ` is a group
  homomorphism.
- (F4) Prop. 5.4.4, p. 115: for even `n`, `H(∇_{Sⁿ} ∘ W_{n,n}) = 2`.
- Prerequisites, all in Brunerie: `Kₙ := ‖Sⁿ‖ₙ` and `Kₙ ≃ ΩK_{n+1}`
  (Def. 5.1.1, Prop. 5.1.2, p. 104); `Hⁿ(X) := ‖X → Kₙ‖₀` and its group
  structure (Def. 5.1.3, Prop. 5.1.4, Def. 5.1.5, p. 105); the cup
  product `K_i ∧ K_j → K_{i+j}` (Def. 5.1.6, p. 106), distributive,
  graded-commutative and associative (Prop. 5.1.7, p. 107); the
  Mayer–Vietoris sequence (Prop. 5.2.2, p. 110); `H*(Sⁿ × Sᵏ)` (Prop.
  5.3.3, p. 112); `J₂(Sⁿ) ≃ (Sⁿ × Sⁿ) ⊔^{Sⁿ ∨ Sⁿ} Sⁿ` and
  `C_{∇∘W_{n,n}} ≃ J₂(Sⁿ)` (proof of Prop. 3.4.4, p. 84, and of 5.4.4,
  p. 115).

**Already in Quince.** `SyntheticHomotopy/EMSpace.v`:
`EilenbergMacLane` (`K(G, n)`, built from the classifying space);
`EMSpaceUnique.v`: `pequiv_em_connected_truncated`, which identifies
Brunerie's `Kₙ = ‖Sⁿ‖ₙ` with `K(int_group, n)` once
`pin_sn` gives `π_n ‖Sⁿ‖ₙ ≅ ℤ`. `SyntheticHomotopy/Cofiber.v` has
cofibres. Missing: cohomology groups, cup products, Mayer–Vietoris,
the James construction, and (d3c).

**Obstacles.** The cup product's graded commutativity (Prop. 5.1.7) is
the hard part: Brunerie's proof runs through Chapter 4's smash products
of spheres. In (F3)'s proof Brunerie writes `x`, `y` as natural numbers;
they must be integers (Faults). Constructively, `H(f)` exists because
`β_f` generates `H^{2n}(C_f) ≅ ℤ`, so the integer is read off through
that isomorphism; no decidability is needed.

**Split.** Each sub-node is several sessions; (x3) is the largest.

- (d3e-x1) `Hⁿ(X)` as a group, `Hⁿ` of a point and of spheres. Brunerie
  Defs. 5.1.3–5.1.5, p. 105, Props. 5.3.1–5.3.2, p. 112.
- (d3e-x2) Mayer–Vietoris. Prop. 5.2.2, p. 110.
- (d3e-x3) The cup product and its laws. Def. 5.1.6, p. 106, Prop.
  5.1.7, p. 107, over Chapter 4 (pp. 87–102).
- (d3e-x4) `H*(Sⁿ × Sᵏ)`. Prop. 5.3.3, p. 112, over (d3c)'s (L2).
- (d3e-x5) (F1)–(F3). Defs. 5.4.1–5.4.2, pp. 113–114, Prop. 5.4.3,
  pp. 114–115.
- (d3e-x6) `J₂(Sⁿ)` and (F4). Prop. 3.4.4, p. 84, Prop. 5.4.4, p. 115.

Nothing was typechecked: no statement can be written without (x1).

**Faults in the source.** Brunerie p. 114, proof of Prop. 5.4.3: it
says there are two natural numbers `x` and `y` with
`α²_{f∨g} = x β^f_{f∨g} + y β^g_{f∨g}`, and then sets `x = H(f)`; but
`H(f)` is an integer (Def. 5.4.2). Corrected: integers `x`, `y`.
Checked on the rendered p. 114.

**Checked against.** Brunerie pp. 84, 104–107, 110, 112–115 (rendered
p. 114; the others in the page text).

---

**For `docs/hints/32-coq-hott-outside-core.md`.**

**Checked against.** Brunerie, thesis, arXiv 1606.05916v1, pp. 84, 104–107,
110, 112–113, 115 (page text), p. 114 (rendered pages). The Quince
declarations named were found by `git grep` at `5b0ed38c`; the statements
typecheck at `f34319d0`, with their proofs `Admitted` unless a proof is
shown, in a scratch file outside the repository.
