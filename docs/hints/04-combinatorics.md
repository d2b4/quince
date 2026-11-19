# Hints: 4. Combinatorics

Hints for the absent original nodes of section 4 of the [concept
map](../concept-map/04-combinatorics.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs `Admitted`
unless a proof is shown, against Quince `f34319d0`.

The rows give statements after Mathlib (Apache-2.0) at commit `56a00585`,
where "line N" is the first line of the declaration. Quince ports
statements, not proofs; each route below is written here.

## Finite types, cardinality, counting (c)

Ready: `Combinatorics/Binomial` is present.

**Statements** (Mathlib, `Mathlib/Data/Nat/Choose/Sum.lean`).

- F1. Line 81, `sub_pow`: in a commutative ring,
  `(x - y)^n = Σ_{m ∈ range (n+1)} (-1)^(m+n) x^m y^(n-m) C(n, m)`.
- F2. Line 185, `Int.alternating_sum_range_choose`: over `ℤ`,
  `Σ_{m ∈ range (n+1)} (-1)^m C(n, m)` is `1` if `n = 0`, else `0`. Its
  route lemma, line 177, `Int.alternating_sum_range_choose_eq_choose`:
  `Σ_{k ∈ range (m+1)} (-1)^k C(n+1, k) = (-1)^m C(n, m)`.
- F3. Line 146, `sum_range_mul_choose`: over `ℕ`,
  `Σ_{i ∈ range (n+1)} i C(n, i) = n 2^(n-1)` (truncated subtraction, so
  both sides are `0` at `n = 0`).

Departures. F2 is stated over any commutative ring, not only `ℤ`, and
split into `n = 0` and `n = S n`. F3 is stated in any commutative
semiring through `of_nat`, as `Binomial`'s `sum_choose_row` is; its
`ℕ` form is the instance at `nat` (see Obstacles). The route of F3 is
not Mathlib's (which doubles the sum by reflection and cancels `2`):
cancelling `2` is not available in a semiring, so the route uses the
absorption identity instead.

**Route.**

1. F1: `binomial_theorem a (- b) n`; write `(- b)^k = (-1)^k b^k`
   (`npow_mult_distrib` with `- b = (-1) * b`); then
   `(-1)^(n-m) = (-1)^(m+n)` for `m ≤ n`, since `m + n = (n - m) + 2m`
   and `(-1)^(2m) = 1` (`npow_add`, `npow_mul`); reorder by
   `cring_paths`. The bound `m ≤ n` comes from `fold_range_ext`.
2. F2: the partial sum (L4) by induction on `m`, through Pascal's rule
   (`nat_choose_succ`, by computation), `of_nat_add` and
   `(-1)^(m+1) = - (-1)^m`. Then F2 at `S n` is L4 at `m = S n`, where
   `C(n, S n) = 0` (`nat_choose_lt`).
3. Absorption (L1): `(k+1) C(n+1, k+1) = (n+1) C(n, k)` over `nat`, by
   induction on `n` for all `k`, cases on `k`, Pascal's rule and the
   induction hypothesis at `k - 1` and `k` (worked out here; checked at
   `n = 4, k = 2`: `3 · C(5,3) = 30 = 5 · C(4,2)`).
4. F3: at `n = 0` both sides vanish. At `S n`, peel the zero term
   (`sum_range_shift`), rewrite each `of_nat (i+1) * of_nat C(n+1, i+1)`
   as `of_nat (n+1) * of_nat C(n, i)` (L1 through `of_nat_mul`), pull
   the constant out (`sum_range_mult_l`) and use `sum_choose_row`.

**Lemmas in build order.**

L1. Absorption, over `nat`.
```coq
Lemma nat_choose_succ_absorb (n k : nat)
  : (S k * nat_choose (S n) (S k))%nat = (S n * nat_choose n k)%nat.
Example nat_choose_succ_absorb_four_two
  : (S 2 * nat_choose 5 3)%nat = (5 * nat_choose 4 2)%nat := idpath.
```
L2. A sign identity.
```coq
Section BinomialSumsRing.
  Context {A : Type} `{IsRing A} `{!IsCommutativeMonoid (A := A) mult one}.
  Lemma neg_one_pow_sub_add (n m : nat) (h : (m <= n)%nat)
    : npow (A := A) (- 1) (n - m) = npow (- 1) (m + n).
```
L3. F1.
```coq
  Theorem binomial_sub (a b : A) (n : nat)
    : npow (a - b) n
      = sum_range (fun m => npow (- 1) (m + n) * npow a m * npow b (n - m)
                            * of_nat (nat_choose n m)) (S n).
```
L4–L6. The partial alternating sum and F2.
```coq
  Lemma sum_choose_alternating_partial (n m : nat)
    : sum_range (fun k => npow (A := A) (- 1) k * of_nat (nat_choose (S n) k)) (S m)
      = npow (- 1) m * of_nat (nat_choose n m).
  Lemma sum_choose_alternating_zero
    : sum_range (fun k => npow (A := A) (- 1) k * of_nat (nat_choose 0 k)) 1 = 1.
  Theorem sum_choose_alternating (n : nat)
    : sum_range (fun k => npow (A := A) (- 1) k * of_nat (nat_choose (S n) k)) (S (S n)) = 0.
End BinomialSumsRing.
```
L7. F3.
```coq
Section BinomialSumsSemiRing.
  Context {A : Type} `{IsSemiRing A} `{!IsCommutativeMonoid (A := A) mult one}.
  Theorem sum_mul_choose (n : nat)
    : sum_range (fun i => of_nat (A := A) i * of_nat (nat_choose n i)) (S n)
      = of_nat n * npow (1 + 1) (n - 1).
End BinomialSumsSemiRing.
```
Tests at `Int`, by computation (they need `Numbers/Int`, so they belong
in a file of a layer that imports it, or are restated over `Bool`):
```coq
Example sum_choose_alternating_four
  : sum_range (fun k => npow (A := Int) (- 1) k * of_nat (nat_choose 4 k)) 5 = 0 := idpath.
Example sum_choose_alternating_partial_three_two
  : sum_range (fun k => npow (A := Int) (- 1) k * of_nat (nat_choose 4 k)) 3
    = npow (- 1) 2 * of_nat (nat_choose 3 2) := idpath.
Example sum_mul_choose_three
  : sum_range (fun i => of_nat (A := Int) i * of_nat (nat_choose 3 i)) 4
    = of_nat 3 * npow (1 + 1) 2 := idpath.
Example binomial_sub_three_one
  : npow (A := Int) (posS 2 - posS 0) 3
    = sum_range (fun m => npow (- 1) (m + 3) * npow (posS 2) m * npow (posS 0) (3 - m)
                          * of_nat (nat_choose 3 m)) 4 := idpath.
```

**Already in Quince.**

- `Combinatorics/Binomial`: `binomial_theorem`
  (`npow (a + b) n = sum_range (binom_term a b n) (S n)`, with
  `binom_term a b n k = of_nat (nat_choose n k) * (npow a k * npow b (n - k))`),
  `sum_choose_row`.
- `Combinatorics/BinomialCoefficient`: `nat_choose`, `nat_choose_succ`
  (Pascal, `idpath`), `nat_choose_lt`, `nat_choose_zero_l`,
  `nat_choose_sub` (symmetry).
- `Hierarchy/RangeSum`: `sum_range`, `fold_range_ext`,
  `sum_range_shift`, `sum_range_mult_l`, `sum_range_add`.
- `Hierarchy/Power`: `npow_add`, `npow_mul`, `npow_mult_distrib`;
  `Hierarchy/OrderedRing`: `of_nat_add`, `of_nat_mul`.
- What the row needs that Quince lacks: L1–L7.

**Obstacles.**

- No classical step.
- Pitfalls: ring_paths and field_paths (`cring_paths` on a goal with a
  single atom); Notations, "Scopes and numerals" (`2 * m + 1` and
  numerals at `nat` under `hierarchy_scope` need `%nat`).
- `Combinatorics/` cannot import `Numbers/Nat`, which holds the global
  `issemiring_nat`. The `ℕ` form of F3 is the instance of L7 at `nat`
  in a layer that sees `Numbers/Nat`, or in a `Combinatorics/` file with
  a local semiring instance as in (c2) below.

**Split.** One session: (c1) `Combinatorics/BinomialSums` (proposed),
L1–L7.

**Faults in the source.** None found in the statements read (lines 81, 146, 177, 185). The proofs were not checked.

**Checked against.** Mathlib (Apache-2.0) at `56a00585`, pp. 81, 146, 177,
185 (page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Finite types, cardinality, counting (c2)

Blocked on (c) only for its reflection lemma (L8 below can go in (c)'s
file or here); otherwise ready. A short hint: Mathlib's
proofs are short and a session can follow their idea with the Quince
declarations named here.

**Statements** (Mathlib, `Mathlib/Data/Nat/Choose/Sum.lean`, over `ℕ`).

- F4. Line 98, `sum_range_choose_halfway`:
  `Σ_{i ∈ range (m+1)} C(2m+1, i) = 4^m`.
- F5. Line 116, `choose_middle_le_pow`: `C(2n+1, n) ≤ 4^n`.
- F6. Line 122, `sum_Icc_choose`:
  `Σ_{m ∈ Icc k n} C(m, k) = C(n+1, k+1)`.
- F7 (optional). Line 139, `sum_range_add_choose`:
  `Σ_{i ∈ range (n+1)} C(i+k, k) = C(n+k+1, k+1)`.

Departure: F6 is stated as a sum over `range (n+1)`, from `m = 0`; the
terms with `m < k` vanish (`nat_choose_lt`), so the value is the same and
the proof is a plain induction on `n`.

**Route** (following Mathlib's idea for F4 and F5).

1. Reflection (L8): in a commutative monoid,
   `Σ_{i<n+1} f i = Σ_{i<n+1} f (n - i)`, by induction with
   `sum_range_shift` and `fold_range_ext`.
2. F4: split the row sum of `2m+1` at `m+1` (`sum_range_add`); the upper
   half is `Σ_{j<m+1} C(2m+1, m+1+j) = Σ_{j<m+1} C(2m+1, m-j)`
   (`nat_choose_sub`), which is the lower half by L8. So `T + T = 2^(2m+1)`;
   cancel by `nat_double_inj` after `nat_double_plus` and
   `nat_pow_two_succ`, with `2^(2m) = 4^m`.
3. F5: the last term of the sum in F4 is at most the sum.
4. F6: induction on `n`; the step is Pascal's rule
   `C(n+2, k+1) = C(n+1, k) + C(n+1, k+1)`, by computation.
5. F7 from F6: shift by `k`, the first `k` terms of F6's sum being `0`.

**Statements in Quince's form.** L8, the reflection:
```coq
Section RangeReflect.
  Context {A : Type} `{Plus A, Zero A} `{!IsCommutativeMonoid (A := A) plus zero}.
  Lemma sum_range_reflect (f : nat -> A) (n : nat)
    : sum_range f (S n) = sum_range (fun i => f (n - i)%nat) (S n).
End RangeReflect.
```
F4–F7:
```coq
Section NatSums.
  #[local] Instance plus_nat_binomial_sums : Plus nat := nat_add.
  #[local] Instance zero_nat_binomial_sums : Zero nat := O.
  #[local] Instance mult_nat_binomial_sums : Mult nat := nat_mul.
  #[local] Instance one_nat_binomial_sums : One nat := S O.
  #[local] Instance issemiring_nat_binomial_sums : IsSemiRing nat.
  #[local] Instance iscommutativemonoid_mult_nat_binomial_sums
    : IsCommutativeMonoid (A := nat) mult one.
  Theorem sum_choose_halfway (m : nat)
    : sum_range (fun i => nat_choose (2 * m + 1)%nat i) (S m) = nat_pow 4 m.
  Theorem nat_choose_middle_le_pow (n : nat) : (nat_choose (2 * n + 1) n <= nat_pow 4 n)%nat.
  Theorem sum_choose_hockey (n k : nat)
    : sum_range (fun m => nat_choose m k) (S n) = nat_choose (S n) (S k).
  Theorem sum_add_choose (d k : nat)
    : sum_range (fun i => nat_choose (i + k)%nat k) (S d) = nat_choose (d + k + 1)%nat (k + 1)%nat.
  Example sum_choose_halfway_two
    : sum_range (fun i => nat_choose (2 * 2 + 1)%nat i) 3 = nat_pow 4 2 := idpath.
  Example sum_choose_hockey_four_two
    : sum_range (fun m => nat_choose m 2) 5 = nat_choose 5 3 := idpath.
  Example sum_add_choose_two_two
    : sum_range (fun i => nat_choose (i + 2)%nat 2) 3 = nat_choose (2 + 2 + 1)%nat (2 + 1)%nat
    := idpath.
  Example nat_choose_middle_three : (nat_choose 7 3 = 35)%nat := idpath.
  Example nat_pow_four_three : (nat_pow 4 3 = 64)%nat := idpath.
End NatSums.
```

**Already in Quince.** As (c), and `Combinatorics/NatDouble`:
`nat_double_inj`, `nat_double_plus`, `nat_pow_two_succ`. For F5,
`Logic/DioBinomial`'s `nat_choose_le_pow` (`nat_choose b i <= nat_pow 2 b`)
is weaker and in a higher layer.

**Obstacle.** Step 2 needs `sum_choose_row` at `nat`, so a semiring
instance on `nat`, which `Combinatorics/` cannot import from
`Numbers/Nat`. Follow the local-instance precedent of `SimpleGraph`,
`EulerParity` and the other graph files (local `Plus`, `Zero` and a
local `IsCommutativeMonoid` on `nat`): add local `Mult`, `One` and
`IsSemiRing nat` instances, proved by the kernel's `nat_add_assoc`,
`nat_dist_l` and neighbours as `Numbers/Nat` does. A scratch file checked that `sum_choose_row (A := nat)` then typechecks, as
`sum_range (fun k => of_nat (nat_choose n k)) n.+1 = npow 2 n`, with
`of_nat` at `nat` the identity by a two-line local lemma (the name
`of_nat_nat` is taken by an `Example` in `Numbers/Nat`). Alternatively
place F4–F7 in a layer that imports `Numbers/Nat`.

**Split.** One session: (c2) `Combinatorics/BinomialSumsNat` (proposed),
L8 (unless (c) took it) and F4–F7.

**Faults in the source.** None found in the statements read (lines 98, 116, 122, 139).

**Checked against.** Mathlib (Apache-2.0) at `56a00585`, pp. 98, 116, 122,
139 (page text). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Graph theory I (a2)

Ready. A short hint: Mathlib's proof (DegreeSum.lean,
line 125, `even_card_odd_degree_vertices`, by casting the degree sum to
`ZMod 2`) is short, and Quince's route is three steps over existing
lemmas.

**Statement.** Mathlib, `DegreeSum.lean`, line 125: for a finite simple
graph with decidable adjacency, the number of vertices of odd degree is
even. Departure: Quince counts them as `EulerParity`'s
`odd_vertices G = sum_fin n (fun x => bool_nat (oddb (degree G x)))`, and
states evenness both as `oddb … = false` and as `k + k`.

**Route.** (1) `oddb` takes sums to `xorb` (`oddb_plus`), so by
`sum_fin_hom` into `Bool` with `xorb`, `oddb (sum_fin n f)` depends only
on the `oddb (f k)` (take `B := Bool` with Hierarchy/Ring's
`plus_bool_xor` as a local instance, as Hierarchy/RangeSum does); with
`oddb_bool_nat` this is L1. (2)
`oddb (darts G) = oddb (edges G + edges G) = false` by `handshake`,
`oddb_plus` and `xorb_self`; L1 with `f := degree G` turns this into
`oddb (odd_vertices G) = false`. (3) `nat_parity` (NatDouble) and
`nat_double_plus` give the `k + k` form.

**Statements in Quince's form.**
```coq
Lemma oddb_sum_fin {n : nat} (f : Fin n -> nat)
  : oddb (sum_fin n f) = oddb (sum_fin n (fun k => bool_nat (oddb (f k)))).
Theorem odd_vertices_oddb {n : nat} (G : SimpleGraph n) : oddb (odd_vertices G) = false.
Corollary odd_vertices_even {n : nat} (G : SimpleGraph n)
  : {k : nat & odd_vertices G = k + k}.
Example odd_vertices_path3_double : odd_vertices path3 = 1 + 1 := idpath.
```

**Already in Quince.** `Combinatorics/SimpleGraph`: `handshake`
(`darts G = edges G + edges G`), `degree`, `darts`, `bool_nat`, `path3`;
`EulerParity`: `odd_vertices`, `xorb_self`; `GraphWalks`: `oddb`,
`oddb_plus`, `oddb_bool_nat`; `ListSum`: `sum_fin_hom`, `sum_fin_ext`;
`NatDouble`: `nat_parity`, `nat_double_plus`. Lacks: the three
statements.

**Split.** One session, a few lemmas in a new `Combinatorics/OddVertices`
(proposed) or appended to `EulerParity`.

**Faults in the source.** None found (line 125).

**Checked against.** Mathlib (Apache-2.0) at `56a00585`, p. 125 (page text).
The Quince declarations named were found by `git grep` at `5b0ed38c`; the
statements typecheck at `f34319d0`, with their proofs `Admitted` unless a
proof is shown, in a scratch file outside the repository.

## Graph theory I (a3)

Ready: (a)'s `Forests`, `GraphReach`, `GraphComponents` and (b)'s walks
are present.

**Statements** (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Acyclic.lean`).

- F1. Line 202, `isAcyclic_iff_path_unique`: `G` is acyclic iff any two
  paths `p q : G.Path v w` are equal. At this commit the theorem is
  deprecated (line 201, since 2026-06-30) in favour of line 183,
  `isAcyclic_iff_subsingleton_path`, the same content as
  `Subsingleton (G.Path u v)`.
- F2. Line 349, `isTree_iff_minimal_connected`: `IsTree G ↔ Minimal
  Connected G`, minimal among subgraphs.
- F3. Line 501, `IsTree.exists_vert_degree_one_of_nontrivial`: a tree on
  a finite type with at least two vertices has a vertex of degree one.
- F4. Line 629, `IsAcyclic.colorable_two`: an acyclic graph is
  2-colourable.

Departures. Quince's `IsAcyclic` is "every edge is a bridge"
(`Forests`), which Mathlib proves equivalent to its "no cycle"
(`isAcyclic_iff_forall_adj_isBridge`, line 176); the routes below use
the bridge form directly. Quince's `IsConnected` is reachability alone
(Mathlib's also asks for a vertex). A path is a list walk
(`GraphWalks.IsWalk`) whose vertex list, start included, has no
repetition (`list_nodup`). A tree "on two or more vertices" is a graph
on `Fin (S (S m))`. Minimality (F2) is stated over subgraphs on the
same vertices, as `IsSubgraph`. The colouring (F4) is data, a map to
`Bool`, not a mere existence.

**Route.**

1. F2 (→): given a connected `H ⊆ G` and an edge `ab` of `G`, if
   `adj H a b = false` then `H ⊆ G − ab`, so `G − ab` is connected
   and `Reach (G − ab) a b`, against the bridge. (←): if
   `Reach (G − ab) a b`, then `reach_delete_edge_joined` makes `G − ab`
   connected, minimality gives `G ⊆ G − ab`, and `ab` is not an edge
   of `G − ab`.
2. F4 by induction on `edges G` (as `Forests` does): with no edges,
   colour everything `false`. Otherwise take an edge `ab`
   (`edge_of_edges_succ`), colour `G − ab` by induction
   (`isacyclic_delete_edge`, `edges_delete_edge`); if `a` and `b` got
   the same colour, flip the colour on the vertices reached from `b` in
   `G − ab` (decided by `decidable_reach`). Edges of `G − ab` keep
   distinct colours (both ends flipped or neither), and `a` is not
   flipped because `ab` is a bridge.
3. F3: by search (`search_fin`) for a vertex of degree `1`. If none,
   every degree is `0` or at least `2`; L5 rules out `0` in a connected
   graph on two or more vertices; so `darts G ≥ 2 (m + 2)`, while
   `darts G = 2 (m + 1)` by `handshake` and `tree_edges`, a
   contradiction. L5: a vertex `x` reaches a vertex `y ≠ x`; the first
   step of a walk gives a neighbour. `degree G x <> 0` is a negation,
   so the truncation of `Reach` is stripped.
4. F1 needs list walks from `Reach`: L7 turns `gpaths` into a list walk
   (by `gpaths_ind`); L8 removes loops (with decidable paths on `Fin n`,
   cut the walk at the first repeated vertex, by induction on the
   length). L9 (`iswalk_mono`) and L10 (`iswalk_delete_edge`) move
   walks between `G` and `G − ab`.
5. F1 (→): two paths from `u` with the same end; by induction on the
   first. If one is empty, the other is a path from `u` back to `u`,
   impossible without repetition. If the first steps agree, recurse. If
   they are `b ≠ b'`, the second path followed by the first one
   reversed from its end back to `b` joins `u` to `b` without the edge
   `ub` (neither uses it: `u` occurs only at the start of each, and the
   second leaves `u` towards `b'`), so `Reach (G − ub) u b` by L10,
   `gpaths_on_walk` and `reach_symm`, against the bridge.
6. F1 (←): if `Reach (G − ab) a b`, L7 and L8 give a path `p` from `a`
   to `b` in `G − ab`, a path of `G` by L9; `b :: nil` is another; they
   differ because `adj (G − ab) a b = false`; uniqueness is
   contradicted. The goal is a negation, so the truncation is stripped.

**Lemmas in build order.**

L1–L2 (x1). F2.
```coq
Theorem istree_iff_minimal_connected {n : nat} (G : SimpleGraph n)
  : IsTree G
    <-> (IsConnected G * (forall H : SimpleGraph n, IsSubgraph H G -> IsConnected H
                                                  -> IsSubgraph G H))%type.
```
L3 (x1). F4.
```coq
Theorem forest_two_colouring {n : nat} (G : SimpleGraph n) (A : IsAcyclic G)
  : {c : Fin n -> Bool & forall i j, adj G i j = true -> c i <> c j}.
```
L4–L5 (x1). F3.
```coq
Lemma degree_ne_zero_connected {m : nat} (G : SimpleGraph (S (S m))) (c : IsConnected G)
  (x : Fin (S (S m))) : degree G x <> 0.
Theorem tree_degree_one {m : nat} (G : SimpleGraph (S (S m))) (T : IsTree G)
  : {x : Fin (S (S m)) & degree G x = 1}.
Example degree_path3_ends : (degree path3 fin_zero, degree path3 fin_last) = (1, 1) := idpath.
```
L6–L10 (x2). Paths and walks.
```coq
Definition IsGraphPath {n : nat} (G : SimpleGraph n) (u : Fin n) (l : list (Fin n)) : Type
  := (IsWalk G u l * list_nodup (u :: l))%type.
Lemma walk_of_reach {n : nat} (G : SimpleGraph n) (u v : Fin n) (r : Reach G u v)
  : merely {l : list (Fin n) & (IsWalk G u l * (walk_end u l = v))%type}.
Lemma path_of_walk {n : nat} (G : SimpleGraph n) (u : Fin n) (l : list (Fin n))
  (w : IsWalk G u l)
  : {l' : list (Fin n) & (IsGraphPath G u l' * (walk_end u l' = walk_end u l))%type}.
Lemma iswalk_mono {n : nat} {H G : SimpleGraph n} (s : IsSubgraph H G) (u : Fin n)
  (l : list (Fin n)) (w : IsWalk H u l) : IsWalk G u l.
Lemma iswalk_delete_edge {n : nat} (G : SimpleGraph n) (a b u : Fin n) (l : list (Fin n))
  (w : IsWalk G u l) (z : crossings u l a b = 0) : IsWalk (delete_edge G a b) u l.
```
L11 (x2). F1.
```coq
Theorem isacyclic_iff_path_unique {n : nat} (G : SimpleGraph n)
  : IsAcyclic G
    <-> (forall (u : Fin n) (l l' : list (Fin n)), IsGraphPath G u l -> IsGraphPath G u l'
         -> walk_end u l = walk_end u l' -> l = l').
```
The section holds local `Plus nat`, `Zero nat` instances and opens
`nat_scope` and `list_scope`, as `Forests` does.

**Already in Quince.**

- `Combinatorics/Forests`: `IsAcyclic`, `IsConnected`, `IsTree`,
  `isacyclic_delete_edge`, `tree_edges`, `istree_path3`.
- `GraphDelete`: `delete_edge`, `edges_delete_edge`,
  `issubgraph_delete_edge`; `SimpleGraph`: `IsSubgraph`,
  `edge_of_edges_succ`, `handshake`, `degree`; `GraphReach`: `Reach`
  (`merely (gpaths …)`), `reach_symm`, `reach_mono`,
  `reach_delete_edge_joined`, `decidable_reach`; `GraphPaths`:
  `gpaths_ind`, `greverse`; `GraphWalks`: `IsWalk`, `walk_end`,
  `crossings`; `GraphWalkSplice`: `gpaths_on_walk`, `on_walk`;
  `ListNoDup`: `list_nodup`; `FinSearch`: `search_fin`; `EulerParity`:
  `neighbour_of_degree`, `degree_neq_zero`.
- What the row needs that Quince lacks: L1–L11, and in particular a
  path notion for list walks.

**Obstacles.**

- No classical step: reachability is decidable (`decidable_reach`), so
  the flip in step 2 is a computation, and each truncated `Reach` is
  used only towards a negation or a proposition.
- Universes and instances: none expected; the graph files' local `nat`
  instances must be repeated in each new file.
- Pitfalls: Notations, "Scopes and numerals" (`%type` products beside
  `%nat` sums).

**Split.**

- (a3x1) `Combinatorics/TreeProperties` (proposed): L1–L5, F2–F4.
  Locators: Acyclic.lean lines 349, 501, 629.
- (a3x2) `Combinatorics/GraphPathsList` (proposed) for L6–L10 and
  `Combinatorics/PathUnique` (proposed) for L11, F1. Locators:
  Acyclic.lean lines 183, 202. Depends on nothing in (a3x1).

**Faults in the source.** No mathematical fault found. The row names `isAcyclic_iff_path_unique` (line 202), which this commit deprecates (attribute at line 201) in favour of `isAcyclic_iff_subsingleton_path` (line 183); the content is the same, so the row stands, but a later Mathlib may drop the name.

**Checked against.** Mathlib (Apache-2.0) at `56a00585`, pp. 176, 183, 202,
349, 501, 629 (page text). The Quince declarations named were found by `git
grep` at `5b0ed38c`; the statements typecheck at `f34319d0`, with their
proofs `Admitted` unless a proof is shown, in a scratch file outside the
repository.

## Graph theory I (b2)

Ready. A short hint: Mathlib's proof (Trails.lean,
line 111, two lines over `mem_support_of_not_isIsolated`, line 98) is
short, and `EulerParity`'s `reach_eulerian` already holds the step from
a neighbour to the walk.

**Statement.** Mathlib, `Trails.lean`, line 111,
`IsEulerian.mem_support_iff`: for an Eulerian walk `p` that is not nil,
`w ∈ p.support ↔ ¬ G.IsIsolated w`. Departure: "on the walk" is
`GraphWalkSplice.on_walk u l x = true`, "not isolated" is
`degree G x <> 0`, and "not nil" is `l = b :: l'`. (Mathlib's
`IsIsolated` is defined outside the files read; from memory it is "has
no neighbour".)

**Route.** (←) as in `reach_eulerian`: `neighbour_of_degree` gives `y`
adjacent to `x`; `IsEulerian` makes `crossings u l y x = 1`;
`crossings_on_walk` gives `on_walk`. (→) L1: a vertex on a non-empty
walk has a neighbour, by induction on the walk (the vertex is `u`, with
neighbour `b`, or on the rest; at the last step it is `b`, with
neighbour `u` by `adj_symm`); then `degree_neq_zero`. The walk is a walk
by `iswalk_istrail` and `istrail_eulerian`. (→) needs the non-empty
hypothesis: for `l = nil`, `u` is on the walk with any degree.

**Statements in Quince's form.**
```coq
Lemma on_walk_neighbour {n : nat} (G : SimpleGraph n) (u b : Fin n) (l : list (Fin n))
  (w : IsWalk G u (b :: l)) (x : Fin n) (h : on_walk u (b :: l) x = true)
  : {y : Fin n & adj G x y = true}.
Theorem on_walk_eulerian_iff {n : nat} (G : SimpleGraph n) (u b : Fin n) (l : list (Fin n))
  (e : IsEulerian G u (b :: l)) (x : Fin n)
  : on_walk u (b :: l) x = true <-> degree G x <> 0.
Example on_walk_path3_all
  : (on_walk (n := 3) fin_zero (fsucc fin_zero :: fin_last :: nil) fin_last,
     on_walk (n := 3) fin_zero (fsucc fin_zero :: fin_last :: nil) (fsucc fin_zero)) = (true, true)
  := idpath.
```

**Already in Quince.** `EulerParity`: `reach_eulerian`,
`neighbour_of_degree`, `degree_neq_zero`; `GraphWalkSplice`: `on_walk`,
`crossings_on_walk`; `GraphTrails`: `IsEulerian`, `istrail_eulerian`,
`iswalk_istrail`, `iseulerian_path3`.

**Split.** One session, appended to `EulerParity` or a new
`Combinatorics/EulerSupport` (proposed).

**Faults in the source.** None found (lines 98, 111). The definition of `IsIsolated` was not read.

---

**Section 10 (`docs/hints/10-number-theory.md`).**

**Checked against.** Mathlib (Apache-2.0) at `56a00585`, pp. 98, 111 (page
text). The Quince declarations named were found by `git grep` at `5b0ed38c`;
the statements typecheck at `f34319d0`, with their proofs `Admitted` unless
a proof is shown, in a scratch file outside the repository.
