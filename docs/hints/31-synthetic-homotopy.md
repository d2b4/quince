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

## Descent and the flattening lemma (a3)

**A short hint, in part.** agda-unimath gives a complete, short proof of
each of the four forms below, and a session can follow it. This section
is therefore short. It gives the locators and the typechecked statements,
which are in Quince's form. The adaptation from upstream's cocones and
spans to the kernel's `Pushout` and `poDescent` is where a session
would otherwise spend its time.

**Statements.** Upstream's span is `f : S → A`, `g : S → B` with cocone
`(i, j, H)` into `X`. Quince's span (and the kernel's) is
`f : A -> B`, `g : A -> C` into `Pushout f g`. Below, upstream's letters
are kept in the statements and the hint uses Quince's letters elsewhere.

- F1. Uniqueness of dependent cogaps, following
  `uniqueness-dependent-universal-property-pushout`
  (`dependent-universal-property-pushouts.lagda.md:67`). If `c` has the
  dependent universal property (`:53`), then for every `P : X → 𝒰` and
  every dependent cocone `h`, the type
  `Σ (k : (x : X) → P x), htpy-dependent-cocone (dependent-cocone-map k) h`
  is contractible. Dependent cocones are defined at
  `dependent-cocones-under-spans.lagda.md:79`, the cocone map at `:191`,
  and their homotopies at `:222` (coherence) and `:235`. The name
  "dependent cogap" is upstream's name for the postulated section of the
  standard pushout (`pushouts.lagda.md:150`).
- F2. The dependent pullback property from the dependent universal
  property, following
  `dependent-pullback-property-dependent-universal-property-pushout`
  (`dependent-universal-property-pushouts.lagda.md:195`). The proof goes
  through the triangle `triangle-dependent-pullback-property-pushout`
  (`:179`). The property is defined at
  `dependent-pullback-property-pushouts.lagda.md:70` and its cone at
  `:52`. For every `P`, the square with corner `(x : X) → P x`, the
  restrictions along `i` and `j`, and the maps
  `h ↦ (s ↦ tr P (H s) (h (f s)))` and `h ↦ h ∘ g` into
  `(s : S) → P (j (g s))` is a pullback.
- F3. Inverses of equivalences of descent data, following
  `inv-equiv-descent-data-pushout`
  (`equivalences-descent-data-pushouts.lagda.md:219`). An equivalence
  `(eA, eB, eS)` from `P` to `Q` (`:86`) gives one from `Q` to `P`: the
  fibrewise inverses, with each square inverted by
  `horizontal-inv-equiv-coherence-square-maps`
  (`foundation-core/commuting-squares-of-maps.lagda.md:245`).
- F4. Extensionality of equivalences of descent data, following
  `extensionality-equiv-descent-data-pushout`
  (`equivalences-descent-data-pushouts.lagda.md:354`). For equivalences
  `e`, `f` of descent data, `(e = f) ≃ htpy-hom-descent-data-pushout`
  of their underlying morphisms. Homotopies of equivalences are defined
  at `:244`, as homotopies of morphisms
  (`morphisms-descent-data-pushouts.lagda.md:232`): fibrewise homotopies
  `HA`, `HB` and, for each `s`, a commuting square of homotopies. That
  square is `left ∙h bottom ~ top ∙h right`
  (`foundation-core/commuting-squares-of-homotopies.lagda.md:50`),
  where `left` is `e`'s coherence, `right` is `f`'s, `top` is
  `HB (g s) ·r PS s` and `bottom` is `QS s ·l HA (f s)`.

Departures from the source, on purpose:

- Upstream states F1 and F2 for any cocone with the dependent universal
  property. Here they are stated for the kernel's `Pushout`, whose
  dependent universal property is `PushoutSections`' `equiv_pushout_ind`.
  This is the choice that (a) made. Upstream's converse (the dependent
  pullback property gives the dependent universal property, `:221`) and
  the logical equivalence with the nondependent property (`:258`, `:268`)
  need a general cocone, which Quince lacks. They are not in the row's
  text.
- Upstream's descent data for `P` and `Q` may live at different
  universe levels. Quince's `PoDescentEquiv Pe Pe'` takes both from one
  `poDescent f g` (universe polymorphic). F3 and F4 are stated there.
- Quince's `PoDescentEquiv` square has the same orientation as
  upstream's `coherence-square-maps`
  (`foundation-core/commuting-squares-of-maps.lagda.md:57`,
  `bottom ∘ left ~ right ∘ top`): it reads
  `snd e (g a) o pod_e Pe a == pod_e Pe' a o fst e (f a)`. Coq-HoTT's
  `comm_square_inverse` takes the opposite orientation, so L8 reverses
  the square before inverting it and again after.

**Route.**

1. L1 and L2: homotopies of dependent cocones, and paths of dependent
   cocones as homotopies. Follow the pattern of `PushoutDescent`'s
   `equiv_path_podescent`. Split the path in the Σ-type over the product
   with `equiv_path_sigma` and `equiv_path_prod`. Turn path components
   into homotopies with `equiv_apD10`. For the coherence, prove a lemma
   by `destruct` on the pair of paths, as `equiv_transport_podescent_e`
   does, and finish with `concat_p1` and `concat_1p`.
2. L3 (F1): the map `pushout_dep_cocone` is the inverse of
   `equiv_pushout_ind`, so its fibre over `h` is contractible. Rewrite
   the fibre with L2. (Proved in a scratch file.)
3. L4–L7 (F2): write the square, then identify the standard
   `Pullback` of the cospan with `PushoutDepCocone P` by
   `equiv_sigma_prod` and `equiv_apD10` (L5). The triangle (L6) is
   `eisretr apD10` in the second component. Then `pullback_corec` is
   an equivalence by two-out-of-three. (All proved in a scratch file.)
4. L8 (F3): fibrewise `equiv_inverse`, and the square through
   `comm_square_inverse` (Coq-HoTT `Diagrams.CommutativeSquares`).
5. L9 and L10 (F4): as step 1, with `equiv_path_equiv` and
   `equiv_apD10` on the fibrewise equivalences. Upstream's route is
   instead torsoriality and the fundamental theorem of identity types
   (`:326`, `:346`). Either route works; the destruct route matches the
   existing file.

**Lemmas in build order.** Each was typechecked in a
scratch file against `f34319d0`. The `Example`s carry real
proofs.

L1. Homotopies of dependent cocones: `K_B`, `K_C` and, for each `a`,
`d₂ a · K_C (g a) = ap (tr P (pglue a)) (K_B (f a)) · d'₂ a`
(upstream's orientation, `dependent-cocones-under-spans.lagda.md:229-233`).

```coq
(* Section DepCogap: Context {A B C : Type} {f : A -> B} {g : A -> C} (P : Pushout f g -> Type). *)
Definition PushoutDepCoconeHtpy (d d' : PushoutDepCocone P)
  := {K : (forall b, fst d.1 b = fst d'.1 b) * (forall c, snd d.1 c = snd d'.1 c)
      & forall a, d.2 a @ snd K (g a)
                  = ap (transport P (pglue a)) (fst K (f a)) @ d'.2 a}.

Example pushout_dep_cocone_htpy_refl (d : PushoutDepCocone P)
  : PushoutDepCoconeHtpy d d
  := ((fun b => idpath, fun c => idpath); fun a => concat_p1 _ @ (concat_1p _)^).
```

L2. `(d = d') ≃ PushoutDepCoconeHtpy d d'`.

```coq
Definition equiv_path_pushout_dep_cocone `{Funext} (d d' : PushoutDepCocone P)
  : (d = d') <~> PushoutDepCoconeHtpy d d'.
```

L3 (F1). The sections with a homotopy from their dependent cocone to
`h` form a contractible type.

```coq
Definition contr_pushout_dep_cogap `{Funext} (h : PushoutDepCocone P)
  : Contr {s : forall x, P x & PushoutDepCoconeHtpy (pushout_dep_cocone s) h}.
Proof.
  snapply (contr_equiv' (hfiber pushout_dep_cocone h)).
  - exact (equiv_functor_sigma_id (fun s => equiv_path_pushout_dep_cocone _ _)).
  - pose proof (equiv_isequiv (equiv_pushout_ind P)^-1); exact _.
Defined.
```

L4. The square of restrictions, filled by `apD s (pglue a)`.

```coq
(* Section DepPullback: Context `{Funext} {A B C : Type} {f : A -> B} {g : A -> C} (P : Pushout f g -> Type). *)
Definition pushout_dep_restr_square
  : (fun (t : forall b, P (pushl b)) a => transport P (pglue a) (t (f a)))
      o (fun (s : forall x, P x) b => s (pushl b))
    == (fun (u : forall c, P (pushr c)) a => u (g a))
         o (fun (s : forall x, P x) c => s (pushr c))
  := fun s => path_forall _ _ (fun a => apD s (pglue a)).
```

L5. The standard pullback of the cospan is the type of dependent
cocones.

```coq
Definition equiv_pullback_pushout_dep_cocone
  : Pullback (fun (t : forall b, P (pushl b)) a => transport P (pglue a) (t (f a)))
             (fun (u : forall c, P (pushr c)) a => u (g a))
    <~> PushoutDepCocone P
  := equiv_functor_sigma_id (fun tu => equiv_apD10 _ _ _)
     oE equiv_sigma_prod (fun tu => (fun a => transport P (pglue a) (fst tu (f a)))
                                    = (fun a => snd tu (g a))).
```

L6. The triangle, following upstream's
`triangle-dependent-pullback-property-pushout`.

```coq
Definition pullback_corec_pushout_dep (s : forall x, P x)
  : equiv_pullback_pushout_dep_cocone (pullback_corec pushout_dep_restr_square s)
    = pushout_dep_cocone s.
Proof.
  snapply path_sigma'; [reflexivity | exact (eisretr apD10 _)].
Defined.
```

L7 (F2). The dependent pullback property of the kernel's pushout.

```coq
Definition ispullback_pushout_dep : IsPullback pushout_dep_restr_square.
Proof.
  exact (@cancelL_isequiv _ _ _ equiv_pullback_pushout_dep_cocone _ _
           (@isequiv_homotopic _ _ pushout_dep_cocone _
              (equiv_isequiv (equiv_pushout_ind P)^-1)
              (fun s => (pullback_corec_pushout_dep s)^))).
Defined.
```

L8 (F3). The inverse of an equivalence of descent data. The `Example`
checks that the left map of the inverse of the identity computes to the
identity.

```coq
(* Section DescentEquiv: Context {A B C : Type} {f : A -> B} {g : A -> C}. *)
(* needs From HoTT Require Import Diagrams.CommutativeSquares. *)
Definition podescent_equiv_inv {Pe Pe' : poDescent f g}
  : PoDescentEquiv Pe Pe' -> PoDescentEquiv Pe' Pe
  := fun e => ((fun b => equiv_inverse (fst e.1 b), fun c => equiv_inverse (snd e.1 c));
               fun a x => (@comm_square_inverse _ _ (pod_e Pe a) _ _ (pod_e Pe' a)
                             (fst e.1 (f a)) (snd e.1 (g a)) (fun y => (e.2 a y)^) x)^).

Example podescent_equiv_inv_id (Pe : poDescent f g) (b : B) (x : pod_faml Pe b)
  : fst (podescent_equiv_inv (podescent_equiv_id Pe)).1 b x = x
  := idpath.
```

L9. Homotopies of equivalences of descent data: `H_B`, `H_C` and, for
each `a` and `x`, `e₂ a x · ap (pod_e Pe' a) (H_B (f a) x) = H_C (g a) (pod_e Pe a x) · e'₂ a x`.
This is upstream's `left ∙h bottom ~ top ∙h right` at `x`.

```coq
Definition PoDescentEquivHtpy {Pe Pe' : poDescent f g} (e e' : PoDescentEquiv Pe Pe')
  := {H : (forall b, fst e.1 b == fst e'.1 b) * (forall c, snd e.1 c == snd e'.1 c)
      & forall a x, e.2 a x @ ap (pod_e Pe' a) (fst H (f a) x)
                    = snd H (g a) (pod_e Pe a x) @ e'.2 a x}.

Example podescent_equiv_htpy_refl {Pe Pe' : poDescent f g} (e : PoDescentEquiv Pe Pe')
  : PoDescentEquivHtpy e e
  := ((fun b x => idpath, fun c x => idpath); fun a x => concat_p1 _ @ (concat_1p _)^).
```

L10 (F4). Extensionality of equivalences of descent data.

```coq
Definition equiv_path_podescent_equiv `{Funext} {Pe Pe' : poDescent f g}
  (e e' : PoDescentEquiv Pe Pe')
  : (e = e') <~> PoDescentEquivHtpy e e'.
```

What was tested: the two reflexivity `Example`s typecheck, so the
endpoints of the L1 and L9 coherences line up. `podescent_equiv_inv_id`
computes by `idpath`. L3, L6 and L7 are proved, so F1 holds given L2,
and F2 holds outright, over Quince's `equiv_pushout_ind`. L2 and L10
are proved nowhere. Each is a standard identity-type characterisation,
but the orientation of its coherence is checked only by the
reflexivity `Example`.

**Already in Quince** (each confirmed by `git grep` at `5b0ed38c`).

- `theories/SyntheticHomotopy/PushoutSections.v`: `PushoutDepCocone`
  (sections over `B` and `C` with the transported gluing),
  `pushout_dep_cocone`, `equiv_pushout_ind`
  (`PushoutDepCocone P <~> (forall x, P x)`, under `Funext`), and
  `equiv_pushout_ind_inverse` (its inverse is `pushout_dep_cocone`, by
  `idpath`).
- `theories/SyntheticHomotopy/PushoutDescent.v`: `PoDescentEquiv`,
  `podescent_equiv_id` (an `Example`), `equiv_path_podescent` (upstream's
  `extensionality-descent-data-pushout`, already ported), and
  `equiv_transport_podescent_e` (the destruct pattern for L2 and L10).
- From the kernel (Coq-HoTT, read with `About` in a scratch file, not
  Quince declarations): `Pushout_ind`, `Pushout_ind_beta_pglue`,
  `poDescent`, `pod_e`, `IsPullback` (defined as
  `IsEquiv (pullback_corec p)`), `Pullback`, `equiv_sigma_prod`,
  `equiv_apD10`, `cancelL_isequiv`, `isequiv_homotopic`, and
  `comm_square_inverse` (`HoTT.Diagrams.CommutativeSquares`, with
  `f' o wA == wB o f -> f o wA^-1 == wB^-1 o f'`). The kernel has no
  dependent pullback property or uniqueness statement for `Pushout`.
  A `Search` for `IsPullback` with "pushout" found nothing.

What the row needs that Quince lacks: L1–L10, all of them. No proposed
name occurs in `theories/` at `5b0ed38c` (`git grep -w`, 0 hits each).

**Obstacles.** None classical: no `ExcludedMiddle`, choice or
univalence. `Funext` enters L2, L3, L5–L7 and L10, at section level
only in the section that uses it (`naming.md`). L8 and L9 need nothing.
Two notes from the scratch build:

- `isequiv_homotopic` and `cancelL_isequiv` take their `IsEquiv`
  arguments implicitly. Passing the instance as an explicit argument
  fails with "has type IsEquiv … while it is expected to have type …
  == ?g0". Use `@` as in L7.
- In L8, `(fst e.1 b)^-1` is coerced to a function, and the record
  then fails to unify with `PoDescentEquiv`. Write
  `equiv_inverse (fst e.1 b)`.

No `pitfalls.md` entry matched either note (searched for
`isequiv_homotopic`, `cancelL_isequiv`, `comm_square_inverse`,
`path_sigma'`).

**Split.** One session. If it is split, use two sub-nodes in build order:

- (a3x1): L1–L7, one file (for example
  `SyntheticHomotopy/PushoutDepPullback.v`). Locators are those of F1
  and F2.
- (a3x2): L8–L10, one file (for example
  `SyntheticHomotopy/PushoutDescentEquiv.v`), or appended to
  `PushoutDescent`. Locators are those of F3 and F4.

The two are independent; both rest on (a).

**Faults in the source.** One prose misprint; none in the code. In
`equivalences-descent-data-pushouts.lagda.md`, lines 201–209, the
diagram of the inverted square labels its top arrow `eA(a)⁻¹` and its
bottom arrow `eB(a)⁻¹`. Its corners are `QA(fs)`, `PA(fs)`, `QB(gs)`
and `PB(gs)`, so the labels should be `eA(fs)⁻¹` and `eB(gs)⁻¹`. The
code at lines 219–232 uses `left-map-span-diagram 𝒮 s` and
`right-map-span-diagram 𝒮 s`, as the corrected labels do. Checked by
reading the diagram against the definition in the stored copy.

**Checked against.** Agda-unimath 75518656, pp. 50, 52–53, 57, 67, 70, 79,
86, 150, 179, 191, 195, 219, 221–222, 232, 235, 244–245, 258, 268, 326, 346,
354 (page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
