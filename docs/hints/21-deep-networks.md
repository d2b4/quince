# Hints: 21. Theory of deep networks

Hints for the absent original nodes of section 21 of the
[concept map](../concept-map.md); [README.md](README.md) says what a
hint holds. The statements below typecheck, with their proofs
`Admitted`, against `05b6a89`. `theories/DeepLearning/` does not exist
at that commit, and nothing in `theories/` defines a network, ReLU or
the logistic function as an activation: every network definition below
is a proposed shape. Where a later node repeats an earlier node's
definition, its scratch file carried a copy; the real files import it.

The layer comes first. `scripts/check_standards.py` (`LAYER_IMPORTS`)
and the table in `docs/standards/imports-and-layers.md` have no
`DeepLearning` entry; the first batch adds one that may import
`Tensor`, `Topology`, `Probability`, `Optimization`, section 20's
`Learning` layer and `Numbers/Linarith`.

## Feedforward networks

**Statements.** Telgarsky, *Deep learning theory lecture notes*
(version 2021-10-27, v0.0-e7150f2d), section 1, eq. (1), p. 4 (read in
the text): a network alternates affine maps and activations,
`x ↦ σ_L(W_L σ_{L-1}(⋯ σ_1(W_1 x + b_1) ⋯) + b_L)`; the activations
may be multivariate, and the last is the identity in the rows below
(an assumption of this hint, which drops the notes' `σ_L`). The notes give
no theorem here; the node's content is the definitions and the facts
the later rows use:

- a network is a composite of affine maps and activation layers, and
  composing two networks is a network whose depth is the sum less one
  (the boundary affine maps merge);
- a network of one hidden layer is a sum of neurons `aⱼ σ(wⱼ · x + bⱼ)`,
  and a sum of two such networks is one;
- ReLU is `max 0 z`, positively homogeneous and 1-Lipschitz, and the
  identity passes through a ReLU layer as `z = relu z - relu (-z)`;
- for a differentiable activation, the gradient of a network in its
  input and in its first layer's weights is a backward pass of section
  16's vector expressions.

**Route.**

1. `relu` over `Reals/MinMax.Rmax`; its lemmas are case splits on the
   decidable order.
2. `ffnet n m` as an inductive family indexed by input and output
   width: either an affine map, or an affine map followed by the
   activation and a network. Evaluation uses `Tensor/AffineLayer.affine`
   (do not define a second `affine`).
3. Composition. A network placed after an affine map absorbs it into
   its first matrix (`affine_affine`, by `matrix_apply_mult` and
   linearity), so `ffnet_comp N1 N2` replaces `N1`'s final affine map
   by its product with `N2`'s first. Evaluation and depth follow by
   induction on `N1`.
4. Shallow networks. `shallow_eval` unfolds one layer; `shallow_plus`
   concatenates the hidden units through `FinArith.equiv_fin_add` and
   splits the sum over `Fin (m1 + m2)`.
5. The identity layer stacks `I` over `-I` and reads back with
   `[I, -I]`.
6. Gradients. For a `Primitive p` (section 16's differentiable
   activations), translate the network to a `vexpr` (`vx_matvec`,
   `vx_const`, `vx_add`, `vx_map p`); `ffnet_vexpr_eval` is by
   induction, and `ffnet_grad_input` is
   `VectorJacobian.vexpr_gradient_correct` rewritten by it. The weight
   gradient is `AffineLayer.affine_grad_weights` composed with the
   rest of the network, giving `δ xᵀ` with `δ` the activation's
   derivative times the backward pass.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Definition relu (z : R) : R := Rmax 0 z.

Lemma relu_nonneg (z : R) : 0 ≤ relu z.
Lemma relu_of_nonneg (z : R) (h : 0 ≤ z) : relu z = z.
Lemma relu_of_nonpos (z : R) (h : z ≤ 0) : relu z = 0.
Lemma relu_sub_opp (z : R) : relu z - relu (- z) = z.
Lemma relu_homogeneous (c z : R) (hc : 0 ≤ c) : relu (c * z) = c * relu z.
Lemma relu_lipschitz (y z : R) : Rabs (relu y - relu z) ≤ Rabs (y - z).

Definition act_vec {n : nat} (sigma : R -> R) (v : fvec (R := R) n) : fvec (R := R) n
  := fun i => sigma (v i).

Inductive ffnet : nat -> nat -> Type :=
| ffnet_affine {n m : nat} (W : matrix (R := R) m n) (b : fvec (R := R) m) : ffnet n m
| ffnet_layer {n h m : nat} (W : matrix (R := R) h n) (b : fvec (R := R) h) (N : ffnet h m)
  : ffnet n m.

Fixpoint ffnet_eval (sigma : R -> R) {n m : nat} (N : ffnet n m) : fvec (R := R) n -> fvec (R := R) m
  := match N with
     | @ffnet_affine _ _ W b => affine W b
     | @ffnet_layer _ _ _ W b N' => fun x => ffnet_eval sigma N' (act_vec sigma (affine W b x))
     end.

Fixpoint ffnet_depth {n m : nat} (N : ffnet n m) : nat
  := match N with
     | @ffnet_affine _ _ _ _ => 1%nat
     | @ffnet_layer _ _ _ _ _ N' => S (ffnet_depth N')
     end.

Fixpoint ffnet_hidden {n m : nat} (N : ffnet n m) : nat
  := match N with
     | @ffnet_affine _ _ _ _ => 0%nat
     | @ffnet_layer _ h _ _ _ N' => nat_add h (ffnet_hidden N')
     end.

(* in a section over `{Funext} *)
Lemma affine_affine {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
  (W2 : matrix (R := R) m k) (b2 : fvec (R := R) m) (x : fvec (R := R) n)
  : affine W2 b2 (affine W1 b1 x) = affine (matrix_mult W2 W1) (matrix_apply W2 b1 + b2) x.

Definition ffnet_pre {n k m : nat} (W1 : matrix (R := R) k n) (b1 : fvec (R := R) k)
  (N2 : ffnet k m) : ffnet n m
  := match N2 in ffnet k' m' return matrix (R := R) k' n -> fvec (R := R) k' -> ffnet n m' with
     | @ffnet_affine _ _ W2 b2 => fun W1 b1 =>
         ffnet_affine (matrix_mult W2 W1) (matrix_apply W2 b1 + b2)
     | @ffnet_layer _ _ _ W2 b2 N2' => fun W1 b1 =>
         ffnet_layer (matrix_mult W2 W1) (matrix_apply W2 b1 + b2) N2'
     end W1 b1.

Fixpoint ffnet_comp {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m) : ffnet n m
  := match N1 in ffnet n' k' return ffnet k' m -> ffnet n' m with
     | @ffnet_affine _ _ W1 b1 => fun N2 => ffnet_pre W1 b1 N2
     | @ffnet_layer _ _ _ W b N1' => fun N2 => ffnet_layer W b (ffnet_comp N1' N2)
     end N2.

Theorem ffnet_comp_eval (sigma : R -> R) {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m)
  (x : fvec (R := R) n)
  : ffnet_eval sigma (ffnet_comp N1 N2) x = ffnet_eval sigma N2 (ffnet_eval sigma N1 x).
Lemma ffnet_comp_depth {n k m : nat} (N1 : ffnet n k) (N2 : ffnet k m)
  : ffnet_depth (ffnet_comp N1 N2) = nat_sub (nat_add (ffnet_depth N1) (ffnet_depth N2)) 1.

Definition shallow (sigma : R -> R) {n m : nat} (a : fvec (R := R) m) (W : matrix (R := R) m n)
  (b : fvec (R := R) m) (c : R) (x : fvec (R := R) n) : R
  := sum_fin m (fun j => a j * sigma (sum_fin n (fun i => W j i * x i) + b j)) + c.
Definition row_matrix {m : nat} (a : fvec (R := R) m) : matrix (R := R) 1 m := fun _ j => a j.

Theorem shallow_eval (sigma : R -> R) {n m : nat} (a : fvec (R := R) m) (W : matrix (R := R) m n)
  (b : fvec (R := R) m) (c : R) (x : fvec (R := R) n)
  : ffnet_eval sigma (ffnet_layer W b (ffnet_affine (row_matrix a) (fun _ => c))) x fin_zero
    = shallow sigma a W b c x.

Definition fin_split {m1 m2 : nat} (j : Fin (nat_add m1 m2)) : Fin m1 + Fin m2
  := (equiv_fin_add m1 m2)^-1 j.
Definition shallow_join_vec {m1 m2 : nat} (a1 : fvec (R := R) m1) (a2 : fvec (R := R) m2)
  : fvec (R := R) (nat_add m1 m2)
  := fun j => match fin_split j with inl i => a1 i | inr i => a2 i end.
Definition shallow_join_mat {n m1 m2 : nat} (W1 : matrix (R := R) m1 n) (W2 : matrix (R := R) m2 n)
  : matrix (R := R) (nat_add m1 m2) n
  := fun j => match fin_split j with inl i => W1 i | inr i => W2 i end.

Theorem shallow_plus (sigma : R -> R) {n m1 m2 : nat}
  (a1 : fvec (R := R) m1) (W1 : matrix (R := R) m1 n) (b1 : fvec (R := R) m1) (c1 : R)
  (a2 : fvec (R := R) m2) (W2 : matrix (R := R) m2 n) (b2 : fvec (R := R) m2) (c2 : R)
  (x : fvec (R := R) n)
  : shallow sigma (shallow_join_vec a1 a2) (shallow_join_mat W1 W2) (shallow_join_vec b1 b2)
      (c1 + c2) x
    = shallow sigma a1 W1 b1 c1 x + shallow sigma a2 W2 b2 c2 x.

Theorem relu_identity_layer {n : nat}
  : {W : matrix (R := R) (nat_add n n) n & {V : matrix (R := R) n (nat_add n n) &
      forall x, matrix_apply V (act_vec relu (matrix_apply W x)) = x}}.

Fixpoint ffnet_vexpr_on (p : Primitive) {n k m : nat} (N : ffnet k m) : vexpr n k -> vexpr n m
  := match N in ffnet k' m' return vexpr n k' -> vexpr n m' with
     | @ffnet_affine _ _ W b => fun u => vx_add (vx_matvec W u) (vx_const b)
     | @ffnet_layer _ _ _ W b N' => fun u =>
         ffnet_vexpr_on p N' (vx_map p (vx_add (vx_matvec W u) (vx_const b)))
     end.
Definition ffnet_vexpr (p : Primitive) {n m : nat} (N : ffnet n m) : vexpr n m
  := ffnet_vexpr_on p N (vx_input (n := n)).

Theorem ffnet_vexpr_eval (p : Primitive) {n m : nat} (N : ffnet n m) (x : fvec (R := R) n)
  : vexpr_eval (ffnet_vexpr p N) x = ffnet_eval (prim_fun p) N x.
Theorem ffnet_grad_input (p : Primitive) {n m : nat} (N : ffnet n m) (x : fvec (R := R) n)
  (a : fvec (R := R) m)
  : HasGradientAt (fun y => dot a (ffnet_eval (prim_fun p) N y)) x
      (vexpr_backward (ffnet_vexpr p N) x a).

Definition ffnet_delta (p : Primitive) {n h m : nat} (W : matrix (R := R) h n)
  (b : fvec (R := R) h) (N : ffnet h m) (x : fvec (R := R) n) (a : fvec (R := R) m)
  : fvec (R := R) h
  := fun i => prim_der p (affine W b x i)
              * vexpr_backward (ffnet_vexpr p N) (act_vec (prim_fun p) (affine W b x)) a i.

Theorem ffnet_grad_weights (p : Primitive) {n h m : nat}
  (W : tensor_array (R := R) (h :: n :: nil)) (b : fvec (R := R) h) (N : ffnet h m)
  (x : fvec (R := R) n) (a : fvec (R := R) m)
  : HasArrayGradientAt
      (fun V => dot a (ffnet_eval (prim_fun p) (ffnet_layer (matrix_of_array V) b N) x)) W
      (array_outer (array_of_fvec (ffnet_delta p (matrix_of_array W) b N x a)) (array_of_fvec x)).
```

**Already in Quince.**

- `Tensor/AffineLayer.affine` and `affine_grad_input`, `affine_grad_bias`,
  `affine_grad_weights` (section 16's (c2)).
- `Tensor/VectorBackprop.vexpr` and `vexpr_eval`, `vexpr_backward`;
  `Tensor/VectorJacobian.vexpr_backward_correct` and
  `vexpr_gradient_correct` (section 16's (c1)).
- `Tensor/Backprop.Primitive` (`prim_fun`, `prim_der`, `prim_deriv`)
  and `prim_exp`; `Tensor/TensorArray.array_outer`, `matrix_of_array`,
  `array_of_fvec`.
- `Algebra/Matrix.matrix_mult`, `Algebra/MatrixRing.matrix_apply` and
  `matrix_apply_mult`; `Reals/MinMax.Rmax`;
  `Combinatorics/FinArith.equiv_fin_add`.

**Obstacles.**

- ReLU is not differentiable at `0`, so it is not a `Primitive`, and
  the gradient lemmas hold only for differentiable activations (the
  logistic function, `prim_logistic` in row (a) below). The ReLU
  gradient used by the far-target row is a chosen subgradient
  (`1{z ≥ 0}`), defined there directly.
- `ffnet_pre` and `ffnet_comp` need the convoy pattern
  (`match … in ffnet k' m' return …`); a plain dependent match fails.
  Constructor patterns need their implicit widths (`@ffnet_affine _ _ W b`).
- `nat` addition does not parse in `hierarchy_scope`; use `nat_add`,
  `nat_sub` (HoTT `Spaces.Nat.Core`), and `vx_input (n := n)`.
- The weights of a later layer are the weights of the first layer of
  the network cut there; `ffnet_grad_weights` is stated for the first
  layer only, which is what a batch can prove by one composition.

**Split.** One batch, in `DeepLearning/Feedforward` and
`DeepLearning/FeedforwardGradient`.

**Checked against.** Telgarsky's notes, eq. (1), p. 4 (text); the
statements typechecked at `05b6a89`.

## ReLU networks in one dimension

**Statements.** Bach, *Learning Theory from First Principles* (MIT
Press; the author's PDF of May 26, 2025), section 9.3.1, pp. 256–257
(rendered p. 256): a one-hidden-layer ReLU network is continuous and
piecewise affine, and every continuous piecewise-affine function with
`m - 2` kinks in `(-R, R)` is `m` neurons on `[-R, R]`, built left to
right by adding one neuron per kink; p. 257 (text) then approximates a
continuous function by its piecewise-affine interpolant. The node's
two halves are:

- every one-variable ReLU network, of any depth, is continuous and
  piecewise linear on `[a, b]`;
- every continuous piecewise-linear function on `[a, b]` with `k`
  interior knots is `k + 1` neurons plus a constant, so shallow ReLU
  networks are dense in the continuous functions on `[a, b]`.

Bach states the first half for one hidden layer; the deep case is
this hint's extension, and Telgarsky's notes count the affine pieces
of deep networks (Definition 5.1, Lemma 5.1, pp. 36–37) without
stating the characterisation.

**Route.**

1. Piecewise linearity without sorting. `IsPwlOn f a b l` says that
   `f` satisfies the chord identity on any `x ≤ z ≤ y` in `[a, b]`
   with no knot of `l` strictly between `x` and `y`. A knot list need
   not be sorted or duplicate-free, so sums concatenate lists and no
   sorting of real lists is needed.
2. Closure: affine maps (`nil`), one neuron (`- t / w`), weakening,
   sums (`l1 ++ l2`), scalars.
3. `relu ∘ f` for piecewise linear `f`. On each knot-free interval `f`
   is affine, so `relu ∘ f` gains at most the zero of that piece. The
   new knots are, for each point `s` of `a :: b :: l`, the zero of the
   chord from `s` to the next point (`succ_zeros`); under
   `ExcludedMiddle` the next point is a minimum over the list. This
   adds at most `length l + 2` knots.
4. Networks of any depth: induction on `ffnet`, each hidden unit an
   affine combination of the previous layer's units (step 2) passed
   through step 3.
5. Representation: remove the knots one at a time (Bach adds neurons
   left to right; removing knots avoids sorting them). At an interior
   knot `t`, the slopes to its left and right differ by some `c`, and
   `f - c · relu (x - t)` has no knot at `t` (`pwl_remove_knot`). With
   no knots left, `f` is affine on `[a, b]` (`pwl_nil_affine`), and an
   affine function is one neuron plus a constant on `[a, b]`
   (`c x + d = c · relu (x - a) + (c a + d)`).
6. Density: by `UniformContinuity.Heine_cor2`, pick a grid of mesh `δ`;
   the interpolant at the grid is piecewise linear with the grid as
   knots, and its error at `x` is at most the oscillation of `f` on a
   cell. Step 5 makes it a network.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Definition net1 (N : ffnet 1 1) (x : R) : R := ffnet_eval relu N (fun _ => x) fin_zero.

Definition knot_free (l : list R) (x y : R) : Type
  := forall t, InList t l -> x < t -> t < y -> Empty.

Definition IsPwlOn (f : R -> R) (a b : R) (l : list R) : Type
  := forall x y z, a ≤ x -> x ≤ z -> z ≤ y -> y ≤ b -> knot_free l x y
     -> (y - x) * f z = (y - z) * f x + (z - x) * f y.

Fixpoint relu_sum (ns : list (R * R * R)) (x : R) : R
  := match ns with
     | nil => 0
     | ((c, w), t) :: ns' => c * relu (w * x + t) + relu_sum ns' x
     end.

Lemma pwl_affine (a b c d : R) (l : list R) : IsPwlOn (fun x => c * x + d) a b l.
Lemma pwl_relu_shift (a b w t : R) (hw : w <> 0)
  : IsPwlOn (fun x => relu (w * x + t)) a b ((- t / w) :: nil).
Lemma pwl_weaken (f : R -> R) (a b : R) (l l' : list R) (h : forall t, InList t l -> InList t l')
  : IsPwlOn f a b l -> IsPwlOn f a b l'.
Lemma pwl_plus (f g : R -> R) (a b : R) (l1 l2 : list R)
  : IsPwlOn f a b l1 -> IsPwlOn g a b l2 -> IsPwlOn (fun x => f x + g x) a b (l1 ++ l2).
Lemma pwl_scal (c : R) (f : R -> R) (a b : R) (l : list R)
  : IsPwlOn f a b l -> IsPwlOn (fun x => c * f x) a b l.

(* in a section over `{ExcludedMiddle} *)
Definition next_knot (ps : list R) (s : R) : option R
  := fold_right (fun t acc => if dec (s < t) then
                               match acc with
                               | None => Some t
                               | Some u => Some (Rmin t u)
                               end
                             else acc) None ps.

Definition succ_zeros (f : R -> R) (ps : list R) : list R
  := fold_right (fun s acc => match next_knot ps s with
                             | Some t => (s - f s * (t - s) / (f t - f s)) :: acc
                             | None => acc
                             end) nil ps.

Theorem pwl_relu_comp (f : R -> R) (a b : R) (l : list R) (hf : IsPwlOn f a b l)
  : IsPwlOn (fun x => relu (f x)) a b (l ++ succ_zeros f (a :: b :: l)).
Theorem relu_sum_pwl (ns : list (R * R * R)) (a b : R)
  : merely {l : list R & IsPwlOn (relu_sum ns) a b l}.
Theorem pwl_remove_knot (f : R -> R) (a b t : R) (l : list R) (ht : a < t) (hb : t < b)
  (hf : IsPwlOn f a b (t :: l))
  : {c : R & IsPwlOn (fun x => f x - c * relu (x - t)) a b l}.
Lemma pwl_nil_affine (f : R -> R) (a b : R) (hab : a < b) (hf : IsPwlOn f a b nil)
  : {c : R & {d : R & forall x, a ≤ x -> x ≤ b -> f x = c * x + d}}.
Theorem pwl_relu_represent (f : R -> R) (a b : R) (hab : a < b) (l : list R)
  (hf : IsPwlOn f a b l)
  : merely {ns : list (R * R * R) & {d : R & prod (length ns <= S (length l))%nat
      (forall x, a ≤ x -> x ≤ b -> f x = relu_sum ns x + d)}}.
Theorem ffnet_pwl (N : ffnet 1 1) (a b : R) : merely {l : list R & IsPwlOn (net1 N) a b l}.
Theorem pwl_interpolant (f : R -> R) (a b : R) (hab : a < b) (hc : continuous_on f a b)
  (eps : R) (he : 0 < eps)
  : merely {g : R -> R & {l : list R & prod (IsPwlOn g a b l)
      (forall x, a ≤ x -> x ≤ b -> Rabs (g x - f x) < eps)}}.
Theorem relu_universal_1d (f : R -> R) (a b : R) (hab : a < b) (hc : continuous_on f a b)
  (eps : R) (he : 0 < eps)
  : merely {ns : list (R * R * R) & {d : R &
      forall x, a ≤ x -> x ≤ b -> Rabs (relu_sum ns x + d - f x) < eps}}.
```

**Already in Quince.**

- `Analysis/UniformContinuity.Heine_cor2` (uniform continuity on a
  closed interval) and `Analysis/ExtremeValue.continuous_on`.
- `Reals/MinMax.Rmax`, `Rmin`; the HoTT list library's `InList`,
  `fold_right`, `app`.
- The feedforward row's `relu`, `ffnet` and `ffnet_eval`.

**Obstacles.**

- The statement "exactly the continuous piecewise-linear functions"
  needs continuity as well as piecewise linearity: `IsPwlOn` on
  knot-free intervals with closed ends already forces continuity at the
  knots, since the intervals `[x, t]` and `[t, y]` meet at `t`. A batch
  should prove that remark as a lemma, not assume it.
- `relu_sum` with `w = 0` is a constant neuron; `pwl_relu_shift` needs
  `w ≠ 0` and the `w = 0` case goes through `pwl_affine`.
- The chord zero `s - f s (t - s) / (f t - f s)` is junk when
  `f t = f s`; the knot it adds is then harmless, but each proof must
  allow it. A chord zero outside `(s, t)` is likewise harmless.
- `merely` in the conclusions: locating a point among the knots and
  choosing a grid mesh both go through `ExcludedMiddle` and
  `Archimedean`.

**Split.** (a) steps 1–4: closure and networks are piecewise linear,
in `DeepLearning/PiecewiseLinear`; (b) steps 5–6: representation and
density, in `DeepLearning/ReluOneDim`.

**Checked against.** Bach, section 9.3.1, PDF of May 26, 2025, p. 256
(rendered) and p. 257 (text); Telgarsky's notes, section 5.2,
Definition 5.1 and Lemma 5.1, pp. 36–37 (text); the statements
typechecked at `05b6a89`.

## Universal approximation (a)

**Statements.** Costarelli and Spigler, "Constructive approximation by
superposition of sigmoidal functions", *Anal. Theory Appl.* 29 (2013),
169–196, is closed, and its publisher's download returned no PDF. The
statement below was read from two open texts that state it:

- the AFP entry *Sigmoid_Universal_Approximation* (BSD licence;
  document dated February 6, 2026), theorem
  `sigmoidal_approximation_theorem`, p. 25 (rendered): for a sigmoidal
  and bounded `σ`, `a < b`, `f` continuous on `[a, b]` and `ε > 0`,
  there are `N > 0` and `w > 0` such that
  `f(a) σ(w(x - x₀)) + Σ_{k=2}^{N+1} (f(x_k) - f(x_{k-1})) σ(w(x - x_k))`
  is within `ε` of `f` on `[a, b]`, where
  `x_k = a + (k - 1)(b - a)/N` (so `x₀ = a - h`, `x₁ = a`);
- arXiv 2512.03635v1, Lemma 6.1 and Theorem 6.2, p. 7 (rendered),
  states the same construction.

The scratch statements follow the AFP entry's indexing exactly
(`unif_part`, and `S (S k)` for `k < N` in place of `k ∈ {2..N+1}`).

**Route.**

1. Steep sigmoids are close to the step away from `0`
   (`sigmoidal_step`): from the two limits.
2. The partition and its three facts (`unif_part_1`, `unif_part_last`,
   `unif_part_step`).
3. With the step function in place of `σ`, the network at `x` is
   `f a` plus a telescoping sum up to the last node left of `x`
   (`cs_telescope`), which is `f` at that node.
4. Error: split at the node `x_j` nearest `x` (`unif_part_locate`).
   Terms far from `x` are within `ε'` of the step's value by step 1,
   weighted by `|f x_k - f x_{k-1}|`, which uniform continuity makes
   small; the one or two terms near `x` are bounded by `σ`'s bound
   times one increment. Choose `N` from uniform continuity first, then
   `w` from step 1 with `h / 2` as the gap.

**Lemmas in build order.**

```coq
(* proposed shapes *)
Definition IsSigmoidal (sigma : R -> R) : Type := limit_bot sigma 0 * limit_top sigma 1.
Definition IsBoundedFun (sigma : R -> R) : Type := {M : R & forall z, Rabs (sigma z) ≤ M}.

Definition logistic (z : R) : R := / (1 + exp (- z)).
Lemma logistic_pos (z : R) : 0 < logistic z.
Lemma logistic_lt_1 (z : R) : logistic z < 1.
Lemma logistic_sigmoidal : IsSigmoidal logistic.
Lemma logistic_deriv (z : R) : derivable_pt_lim logistic z (logistic z * (1 - logistic z)).
Definition prim_logistic : Primitive := {| prim_deriv := logistic_deriv |}.

Lemma sigmoidal_step (sigma : R -> R) (hs : IsSigmoidal sigma) (eps h : R)
  (he : 0 < eps) (hh : 0 < h)
  : merely {w0 : R & prod (0 < w0) (forall w z, w0 ≤ w ->
      prod (h ≤ z -> Rabs (sigma (w * z) - 1) < eps) (z ≤ - h -> Rabs (sigma (w * z)) < eps))}.

Definition unif_part (a b : R) (N : nat) (k : nat) : R
  := a + (INR k - 1) * ((b - a) / INR N).
Lemma unif_part_1 (a b : R) (N : nat) : unif_part a b N 1 = a.
Lemma unif_part_last (a b : R) (N : nat) (hN : 0 < INR N) : unif_part a b N (S N) = b.
Lemma unif_part_step (a b : R) (N k : nat) (hN : 0 < INR N)
  : unif_part a b N (S k) - unif_part a b N k = (b - a) / INR N.

Definition cs_net (sigma f : R -> R) (a b : R) (N : nat) (w x : R) : R
  := f a * sigma (w * (x - unif_part a b N 0))
     + sum_range (fun k => (f (unif_part a b N (S (S k))) - f (unif_part a b N (S k)))
                           * sigma (w * (x - unif_part a b N (S (S k))))) N.

Lemma cs_telescope (f : R -> R) (a b : R) (N j : nat)
  : f a + sum_range (fun k => f (unif_part a b N (S (S k))) - f (unif_part a b N (S k))) j
    = f (unif_part a b N (S j)).

(* in a section over `{ExcludedMiddle} *)
Lemma unif_part_locate (a b : R) (N : nat) (hN : 0 < INR N) (hab : a < b) (x : R)
  (ha : a ≤ x) (hb : x ≤ b)
  : merely {j : nat & (j < N)%nat * (unif_part a b N (S j) ≤ x)
                       * (x ≤ unif_part a b N (S (S j)))}%type.

Theorem sigmoidal_approximation (sigma : R -> R) (hs : IsSigmoidal sigma)
  (hb : IsBoundedFun sigma) (a b : R) (hab : a < b) (f : R -> R) (hc : continuous_on f a b)
  (eps : R) (he : 0 < eps)
  : merely {N : nat & {w : R & prod (prod (0 < INR N) (0 < w))
      (forall x, a ≤ x -> x ≤ b -> Rabs (cs_net sigma f a b N w x - f x) < eps)}}.
```

**Already in Quince.**

- `Analysis/LimitAtInfinity.limit_top`, `limit_bot`;
  `Analysis/Exp` (`exp_plus`, `exp_increasing`) and
  `Analysis/ExpDerivative.continuity_exp`.
- `StatsBook/LogregPnlo.logreg_pnlo` works with the logistic function
  in a statistics setting, but no layer outside `StatsBook/` imports
  it, and its CC BY-SA proofs are not adapted into an MIT directory
  ([standards/licensing.md](../standards/licensing.md)). Prove
  `logistic_deriv` and the positivity lemmas from `Analysis/Exp`.
- `Hierarchy/RangeSum.sum_range`, `Reals/Axioms.INR`,
  `Analysis/UniformContinuity.Heine_cor2`.

**Obstacles.**

- `cs_net` is a shallow network with one input; the bridge to the
  feedforward row is `shallow_eval` with `N + 1` hidden units, which a
  batch should state as a corollary so row (b) can consume it.
- `IsBoundedFun` is a separate hypothesis, as in the AFP entry: a
  sigmoidal function need not be bounded unless it is also continuous
  or monotone. The AFP entry defines boundedness as `|σ|` bounded
  above, which is `IsBoundedFun`.
- `*` inside a `%type` scope is read as a product type; write `prod`.

**Split.** One batch, in `DeepLearning/Sigmoidal`.

**Checked against.** The AFP entry *Sigmoid_Universal_Approximation*,
p. 25 (rendered); arXiv 2512.03635v1, Lemma 6.1 and Theorem 6.2, p. 7
(rendered); Costarelli and Spigler not read (closed); the statements
typechecked at `05b6a89`.

## Universal approximation (b)

**Statements.** Telgarsky's notes, section 2.2, pp. 13–14 (rendered
p. 14): Theorem 2.2 is the Stone-Weierstrass theorem; Lemma 2.3 shows
that the span of `x ↦ exp(aᵀ x)` is dense in the continuous functions
on a compact set; Theorem 2.3 (Hornik, Stinchcombe and White) deduces
that shallow networks with a sigmoidal (or ReLU) activation are dense
on compact sets, by approximating each exponential, a ridge function
of `aᵀ x`, by a one-variable network. TorchLean (a Lean development,
arXiv 2602.22631v2), Appendix F, Theorem F.1, p. 53 (rendered), states
the ReLU case on any compact `K ⊆ R`ᵈ: for continuous `f` and `ε > 0`
some single-hidden-layer ReLU network is within `ε` of `f` on `K`; it
is a statement shape only. Bach's section 9.3.1 proves
several-variable density through Fourier representations instead;
the node's Stone-Weierstrass route is Telgarsky's.

**Route.**

1. The box. Quince's `CompactBox.compact_box` makes `vec_box lo hi` a
   compact subset of `R`ᵈ with the sup metric, but `stone_weierstrass`
   wants a compact space. Build the subspace `box lo hi`, its metric,
   and `compact_subspace`: the whole subspace is compact.
2. The exponential span `exp_span` over lists `(c, a)`: closed under
   sums (`exp_sum_app`), products (`exp_sum_mult`, by
   `exp (a · x) exp (a' · x) = exp ((a + a') · x)`) and constants, so
   an `IsFunctionAlgebra`.
3. Its members are continuous (composition of `exp` with a continuous
   linear map, then sums), and it separates points (`a = e_i` at the
   coordinate where two points differ, and `exp_increasing`).
4. `stone_weierstrass` gives `exp_span_dense`.
5. For each exponential `exp (a · x)`, `a · x` ranges over a bounded
   interval on the box (`dot_box_bound`); the one-variable
   universality hypothesis gives a shallow network in `t = a · x`, and
   `shallow_ridge` turns it into a network in `x`. `shallow_plus` sums
   the networks for the terms of the list. Choose the precision of each
   term as `ε / (2 Σ |c|)`.

**Lemmas in build order.**

```coq
(* proposed shape: one-variable density, which row (a) and the ReLU row prove *)
Definition IsUniversal1 (sigma : R -> R) : Type
  := forall (f : R -> R) (a b : R), a < b -> continuous_on f a b -> forall eps, 0 < eps ->
     merely {m : nat & {u : fvec (R := R) m & {w : matrix (R := R) m 1 & {t : fvec (R := R) m &
       {c : R & forall x, a ≤ x -> x ≤ b
         -> Rabs (shallow sigma u w t c (fun _ => x) - f x) < eps}}}}}.

Lemma sigmoidal_universal1 `{ExcludedMiddle} (sigma : R -> R) (hs : IsSigmoidal sigma)
  (hb : IsBoundedFun sigma) : IsUniversal1 sigma.
Lemma relu_universal1 `{ExcludedMiddle} : IsUniversal1 relu.

(* in a section over `{Funext} `{ExcludedMiddle} {d : nat} *)
Definition box (lo hi : fvec (R := R) d) : Type := {x : fvec (R := R) d & vec_box lo hi x}.
Definition box_dist {lo hi : fvec (R := R) d} (p q : box lo hi) : R := sup_dist p.1 q.1.
Global Instance ismetric_box (lo hi : fvec (R := R) d) : IsMetric (@box_dist lo hi).
Lemma compact_subspace (lo hi : fvec (R := R) d)
  : @IsCompact (box lo hi) (open_metric box_dist) ⊤.

(* then over (lo hi : fvec d), with the box's metric topology and open_R *)
Fixpoint exp_sum (l : list (R * fvec (R := R) d)) (x : fvec (R := R) d) : R
  := match l with
     | nil => 0
     | (c, a) :: l' => c * exp (dot a x) + exp_sum l' x
     end.
Definition exp_span (g : box lo hi -> R) : HProp
  := merely {l : list (R * fvec (R := R) d) & forall x, g x = exp_sum l x.1}.

Lemma exp_sum_app (l1 l2 : list (R * fvec (R := R) d)) (x : fvec (R := R) d)
  : exp_sum (l1 ++ l2) x = exp_sum l1 x + exp_sum l2 x.
Definition exp_pairs (l1 l2 : list (R * fvec (R := R) d)) : list (R * fvec (R := R) d)
  := fold_right (fun p acc => list_map (fun q => (fst p * fst q, snd p + snd q)) l2 ++ acc)
       nil l1.
Lemma exp_sum_mult (l1 l2 : list (R * fvec (R := R) d)) (x : fvec (R := R) d)
  : exp_sum l1 x * exp_sum l2 x = exp_sum (exp_pairs l1 l2) x.

Global Instance isfunctionalgebra_exp_span : IsFunctionAlgebra exp_span.
Lemma exp_span_continuous (g : box lo hi -> R) : exp_span g -> IsContinuous g.
Lemma exp_span_separates : separates_points exp_span.
Theorem exp_span_dense (f : box lo hi -> R) (cf : IsContinuous f) : uniform_closure exp_span f.

Lemma dot_box_bound (a : fvec (R := R) d) (x : box lo hi)
  : Rabs (dot a x.1) ≤ sum_fin d (fun i => Rabs (a i) * Rmax (Rabs (lo i)) (Rabs (hi i))).
Lemma shallow_ridge (sigma : R -> R) {m : nat} (u : fvec (R := R) m) (w : matrix (R := R) m 1)
  (t : fvec (R := R) m) (c : R) (a x : fvec (R := R) d)
  : shallow sigma u w t c (fun _ => dot a x)
    = shallow sigma u (fun j i => w j fin_zero * a i) t c x.

Theorem universal_approximation (sigma : R -> R) (hu : IsUniversal1 sigma)
  (f : box lo hi -> R) (cf : IsContinuous f) (eps : R) (he : 0 < eps)
  : merely {m : nat & {u : fvec (R := R) m & {W : matrix (R := R) m d & {t : fvec (R := R) m &
      {c : R & forall x : box lo hi, Rabs (shallow sigma u W t c x.1 - f x) < eps}}}}}.
```

**Already in Quince.**

- `Probability/StoneWeierstrass.stone_weierstrass` (section 12's
  Stone-Weierstrass (b)): a compact metric space as `⊤`, an
  `IsFunctionAlgebra` of continuous functions that separates points;
  `Topology/FunctionAlgebra.IsFunctionAlgebra`, `uniform_closure`,
  `separates_points`.
- `Topology/CompactBox.vec_box` and `compact_box`;
  `Topology/SupMetric.sup_dist`; `Topology/RealMetric.open_R`,
  `continuity_iff`; `Topology/Space.continuous_compose`.
- `Probability/Weierstrass.weierstrass` (polynomials on an interval) is
  not needed here.

**Obstacles.**

- No lemma at `05b6a89` turns a compact subset into a compact subspace;
  `compact_subspace` is new and belongs in `Topology/`, not here.
- `Topology/RealContinuous` has sums, scalars and `max` but no product
  rule; `exp_span_continuous` goes through composition with `exp`
  and sums only, which suffices.
- The row's prerequisite "(a)" is too narrow: ReLU networks need the
  ReLU row's `relu_universal_1d` instead, so `IsUniversal1` is the
  interface and either row discharges it.
- The theorem is on a box, not an arbitrary compact set; Telgarsky's
  Theorem 2.3 is on compact sets. A compact set lies in a box, so the
  general form follows once compact sets of `R`ᵈ are bounded, which a
  batch should check exists before proving it.

**Split.** (a) the compact subspace, the exponential span and its
density (steps 1–4), in `Topology/CompactSubspace` and
`DeepLearning/ExpSpan`; (b) the theorem (step 5), in
`DeepLearning/UniversalApproximation`.

**Checked against.** Telgarsky's notes, Theorem 2.2 (p. 13, text),
Lemma 2.3 and Theorem 2.3 (pp. 13–14, rendered p. 14); Bach, section
9.3.1 (rendered p. 256), for the different route; TorchLean,
Theorem F.1, p. 53 (rendered); the statements typechecked at
`05b6a89`.

## Depth separation

**Statements.** Two versions, the second used here:

- Telgarsky, "Benefits of depth in neural networks", COLT 2016 (PMLR
  49; arXiv 1602.04485v2), Theorem 1.1, p. 2 (rendered): for every
  `k ≥ 1` and `d ≥ 1` there is `f : R`ᵈ` → R` computed by a standard
  ReLU network with `2k³ + 8` layers and `3k³ + 12` nodes such that
  every function computed by `(t, α, β)`-semi-algebraic gates in
  at most `k` layers and at most `2ᵏ / (tαβ)` nodes (or by a small
  combination of decision trees) is at `L¹` distance at least `1/64`
  on `[0, 1]`ᵈ.
- Telgarsky's notes, section 5.2, Theorem 5.1, p. 35 (rendered): the
  ReLU case for `L ≥ 2`: `Δ^{L²+2}` (the triangle map iterated) is a
  ReLU network with `3L² + 6` nodes and `2L² + 4` layers, and any ReLU network with at most `2^L` nodes and at
  most `L` layers has `∫₀¹ |f - g| ≥ 1/32`. Proposition 5.1 (p. 34)
  computes `Δᵏ`, and Lemma 5.1 (p. 36) bounds the affine pieces of a
  network by its widths and depth.

**Route.**

1. The triangle `tri` as three ReLUs; on `[0, 1/2]` and `[1/2, 1]` it
   is `2x` and `2 - 2x`, and it maps `[0, 1]` to itself.
2. `tri_iter k` alternates between `0` and `1` on the grid of mesh
   `2⁻ᵏ` (`tri_iter_even`, `tri_iter_odd`), by induction on `k` and
   the two pieces.
3. `tri_iter k` is a network of depth `k + 1` and width `3`
   (`tri_iter_net`), by the feedforward row's composition.
4. Counting knots: with the ReLU row's knot lists, each layer of width
   `w` turns `l` knots into at most `(2w + 2)(l + 2)` (step 3 of the
   ReLU row on each unit, `length_succ_zeros`); by induction a network
   of width `≤ w` and depth `≤ L + 1` has at most `(2w + 2)^{L+1}`
   knots on `[a, b]` (`ffnet_knots`). This is cruder than Lemma 5.1's
   count and is chosen because it is a clean induction.
5. Sup form: if the knots are fewer than `2ᵏ`, some double cell
   `[2j/2^{k+1}, (2j+2)/2^{k+1}]` contains none (`knots_miss_cell`, by
   pigeonhole). There `g` is affine, while `tri_iter (S k)` goes
   `0, 1, 0`; an affine function is at distance `≥ 1/2` from it at one
   of the three points (`affine_misses_peak`).
6. `L¹` form: on every knot-free double cell the same comparison holds
   on a set of positive length; summing over the cells without knots
   gives a constant lower bound. The `1/32` of the scratch statement
   is Theorem 5.1's constant and has not been checked against this
   counting; a batch must redo the count and may get a different
   constant.

**Lemmas in build order.**

```coq
(* proposed shapes; relu, ffnet, net1, IsPwlOn from the rows above *)
Fixpoint ffnet_width_le {n m : nat} (N : ffnet n m) (w : nat) : Type
  := match N with
     | @ffnet_affine _ _ _ _ => Unit
     | @ffnet_layer _ h _ _ _ N' => (h <= w)%nat * ffnet_width_le N' w
     end.

Definition tri (x : R) : R := 2 * relu x - 2 * 2 * relu (x - / 2) + 2 * relu (x - 1).
Fixpoint tri_iter (k : nat) (x : R) : R
  := match k with
     | O => x
     | S k' => tri (tri_iter k' x)
     end.

Lemma tri_left (x : R) (h0 : 0 ≤ x) (h1 : x ≤ / 2) : tri x = 2 * x.
Lemma tri_right (x : R) (h0 : / 2 ≤ x) (h1 : x ≤ 1) : tri x = 2 - 2 * x.
Lemma tri_unit (x : R) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (0 ≤ tri x) * (tri x ≤ 1).
Lemma tri_iter_even (k j : nat) (hj : (2 * j <= nat_pow 2 k)%nat)
  : tri_iter k (INR (2 * j) / pow 2 k) = 0.
Lemma tri_iter_odd (k j : nat) (hj : (2 * j + 1 <= nat_pow 2 k)%nat)
  : tri_iter k (INR (2 * j + 1) / pow 2 k) = 1.
Theorem tri_iter_net (k : nat)
  : {N : ffnet 1 1 & (ffnet_depth N = S k) * ffnet_width_le N 3
                     * forall x, net1 N x = tri_iter k x}%type.

(* in a section over `{ExcludedMiddle}; next_knot, succ_zeros from the ReLU row *)
Lemma length_succ_zeros (f : R -> R) (ps : list R) : (length (succ_zeros f ps) <= length ps)%nat.
Theorem ffnet_knots (w L : nat) (N : ffnet 1 1) (hw : ffnet_width_le N w)
  (hL : (ffnet_depth N <= S L)%nat) (a b : R)
  : merely {l : list R & IsPwlOn (net1 N) a b l
             * (length l <= nat_pow (2 * w + 2) (S L))%nat}%type.
Lemma knots_miss_cell (k : nat) (l : list R) (hl : (length l < nat_pow 2 k)%nat)
  : merely {j : nat & (j < nat_pow 2 k)%nat
      * knot_free l (INR (2 * j) / pow 2 (S k)) (INR (2 * j + 2) / pow 2 (S k))}%type.
Lemma affine_misses_peak (g : R -> R) (x y z : R) (hxz : x < z) (hzy : z < y)
  (hmid : (y - x) * g z = (y - z) * g x + (z - x) * g y) (e : 2 * z = x + y)
  : (/ 2 ≤ Rabs (g x)) + (/ 2 ≤ Rabs (g y)) + (/ 2 ≤ Rabs (1 - g z)).

Theorem depth_separation_sup (w L k : nat)
  (hk : (nat_pow (2 * w + 2) (S L) < nat_pow 2 k)%nat)
  (N : ffnet 1 1) (hw : ffnet_width_le N w) (hL : (ffnet_depth N <= S L)%nat)
  : merely {x : R & (0 ≤ x) * (x ≤ 1) * (/ 2 ≤ Rabs (net1 N x - tri_iter (S k) x))}%type.

(* constant to be re-derived; see step 6 *)
Theorem depth_separation_l1 (w L k : nat)
  (hk : (nat_pow (2 * w + 2) (S L) < nat_pow 2 k)%nat)
  (N : ffnet 1 1) (hw : ffnet_width_le N w) (hL : (ffnet_depth N <= S L)%nat)
  (pr : Riemann_integrable (fun x => Rabs (net1 N x - tri_iter (S k) x)) 0 1)
  : / (2 * 2 * 2 * 2 * 2) ≤ RiemannInt _ 0 1 pr.
```

**Already in Quince.**

- `Analysis/Integral.RiemannInt`, `Riemann_integrable`;
  `Analysis/IntegralContinuous.continuity_implies_RiemannInt` and
  `Analysis/IntegralPiecewise` for splitting the integral over cells.
- `Reals/Pow.pow`, `Reals/Axioms.INR`, HoTT's `nat_pow`.
- The feedforward row's composition and the ReLU row's knot lists.

**Obstacles.**

- The ReLU row's `pwl_relu_comp` adds the chord zeros of every pair of
  points, which grows quadratically if each pair is used; the depth
  count needs the successor-only list `succ_zeros`, which is why the
  ReLU row is stated with it.
- The uniform-width count is too weak for Theorem 5.1's parameters.
  Theorem 5.1 bounds total nodes (`≤ 2^L`) and layers (`≤ L`); one
  layer may then have width `2^L`, and `(2 · 2^L + 2)^{L+1}` exceeds
  the `2^{L²+2}` pieces of `Δ^{L²+2}`. Lemma 5.1 (p. 36, text) instead
  bounds a node in layer `i` by `2^i ∏_{j<i} m_j` pieces from the
  per-layer widths `m_j`, and the whole network by `(2m/L)^L` with `m`
  the total. A batch that wants Telgarsky's parameters should state
  `ffnet_knots` with per-layer widths (a product of `2m_j + 2`
  factors) and finish with the arithmetic-geometric mean inequality;
  the scratch `depth_separation_sup` is the weaker uniform-width
  corollary, correct as stated.
- `depth_separation_l1` takes integrability as a hypothesis; a batch
  should discharge it from continuity of both functions.
- The COLT paper's semi-algebraic gates are out of scope; the node is
  the ReLU case.

**Split.** (a) steps 1–5, the sup form, in `DeepLearning/Triangle` and
`DeepLearning/DepthSeparation`; (b) step 6, the `L¹` form.

**Checked against.** Telgarsky, COLT 2016, Theorem 1.1, p. 2
(rendered), and Lemmas 3.8, 3.10, 3.11 and Theorem 3.12, pp. 8–10
(text); Telgarsky's notes, Proposition 5.1, p. 34 (text), Theorem 5.1,
p. 35 (rendered), Definition 5.1 and Lemmas 5.1–5.2, pp. 36–37 (text);
the statements typechecked at `05b6a89`.

## Generalisation of norm-bounded networks

**Statements.**

- Bartlett and Mendelson, "Rademacher and Gaussian complexities: risk
  bounds and structural results", *JMLR* 3 (2002), 463–482,
  Theorem 12, p. 469 (rendered): structural facts about Rademacher
  complexity, among them monotonicity, the convex hull, and (part 4)
  the contraction `R_n(φ ∘ F) ≤ 2 L_φ R_n(F)` for `L_φ`-Lipschitz `φ`
  with `φ(0) = 0`. Theorem 18, p. 474 (text), applies them to two-layer
  networks through Gaussian complexity.
- Telgarsky's notes, Theorem 14.1, pp. 99–100 (rendered p. 100): for
  networks whose nodes take `ρ`-Lipschitz activations, `σ(0) = 0`, of
  `ℓ¹`-bounded combinations (`‖w‖₁ ≤ B`) of the previous layer, the
  unnormalised empirical Rademacher complexity `URad` at depth `L`
  is at most `‖X‖_{2,∞} (2ρB)^L √(2 ln d)`. Lemma 14.1 (p. 100) lists
  the structural facts used, including invariance under convex hulls.
- Golowich, Rakhlin and Shamir, "Size-independent sample complexity of
  neural networks" (arXiv 1712.06541v5), Theorem 1, p. 7 (rendered):
  for activations satisfying their Lemma 1 (1-Lipschitz and
  positive-homogeneous) and real-valued networks of depth `d` with
  `‖W_j‖_F ≤ M_F(j)`, the empirical Rademacher complexity on `m`
  points is at most `(1/m) ∏ M_F(j) (√(2 log(2) d) + 1) √(Σ ‖xᵢ‖²)`.
  Their proof bounds the complexity through `(1/λ) log E sup exp(λ …)`
  and peels one layer at a time inside the exponential.

**Route.**

1. A stand-in for section 20's empirical Rademacher complexity over a
   set `V ⊆ R`ⁿ of restricted outputs, unnormalised by `n`, as the
   average over the `2ⁿ` sign vectors of the supremum of correlations.
   It is stated as a relation `IsURad V r`, because the supremum may
   not exist without boundedness.
2. Structural facts: monotonicity, the `ℓ¹` hull (a factor `2B`, from
   the hull of `V ∪ -V`), and the contraction lemma. The contraction
   lemma is Theorem 12(4)'s, coordinate by coordinate: change one sign
   at a time and use `|φ y - φ z| ≤ ρ |y - z|`.
3. Theorem 14.1 by induction on depth: the layer class at `k + 1` is
   `σ ∘ (ℓ¹ hull of the layer at k)`, so each layer multiplies by
   `2ρB` (contraction then hull). The base case, the signed
   coordinates of the sample, is Massart's finite-class lemma over
   `2d` vectors.
4. GRS Theorem 1: peel layers inside an exponential moment rather than
   the supremum, which turns the product of `2`s into the `√k` factor.
   The route goes through `E exp(λ sup …)` and Jensen; it needs section
   20's Massart-type moment bound.

**Lemmas in build order.**

```coq
(* proposed stand-in for section 20's Rademacher complexity (a); in a
   section over `{Funext} {n : nat} *)
Definition sign_val (b : Fin 2) : R := match b with inl _ => 1 | inr _ => - (1 : R) end.
Definition corr (e : Fin n -> Fin 2) (u : fvec (R := R) n) : R
  := sum_fin n (fun i => sign_val (e i) * u i).
Definition corr_set (V : fvec (R := R) n -> HProp) (e : Fin n -> Fin 2) : R -> HProp
  := fun t => merely {u : fvec (R := R) n & (V u * (t = corr e u))%type}.
Definition IsURad (V : fvec (R := R) n -> HProp) (r : R) : Type
  := {s : (Fin n -> Fin 2) -> R & (forall e, is_lub (corr_set V e) (s e))
        * (r = fsum s / pow 2 n)}%type.

Lemma urad_mono (V V' : fvec (R := R) n -> HProp) (h : forall u, V u -> V' u)
  (r r' : R) : IsURad V r -> IsURad V' r' -> r ≤ r'.

Definition map_set (phi : Fin n -> R -> R) (V : fvec (R := R) n -> HProp) : fvec (R := R) n -> HProp
  := fun v => merely {u : fvec (R := R) n & (V u * (v = fun i => phi i (u i)))%type}.
Theorem urad_contraction (rho : R) (hrho : 0 ≤ rho) (phi : Fin n -> R -> R)
  (hphi : forall i y z, Rabs (phi i y - phi i z) ≤ rho * Rabs (y - z))
  (V : fvec (R := R) n -> HProp) (r r' : R)
  : IsURad V r -> IsURad (map_set phi V) r' -> r' ≤ rho * r.

Definition l1_hull (B : R) (V : fvec (R := R) n -> HProp) : fvec (R := R) n -> HProp
  := fun v => merely {m : nat & {w : fvec (R := R) m & {us : Fin m -> fvec (R := R) n &
       prod (prod (sum_fin m (fun j => Rabs (w j)) ≤ B) (forall j, V (us j)))
         (v = fun i => sum_fin m (fun j => w j * us j i))}}}.
Theorem urad_l1_hull (B : R) (hB : 0 ≤ B) (V : fvec (R := R) n -> HProp)
  (h0 : V (fun _ => 0)) (r r' : R)
  : IsURad V r -> IsURad (l1_hull B V) r' -> r' ≤ 2 * B * r.
Lemma urad_bounded (V : fvec (R := R) n -> HProp) (M : R)
  (hV : forall u, V u -> forall i, Rabs (u i) ≤ M) (h0 : merely {u : fvec (R := R) n & V u})
  : {r : R & IsURad V r}.

(* in a section over `{Funext} {d n : nat} (X : Fin n -> fvec d) *)
Definition restrict (C : (fvec (R := R) d -> R) -> HProp) : fvec (R := R) n -> HProp
  := fun u => merely {g : fvec (R := R) d -> R & (C g * (u = fun i => g (X i)))%type}.

Fixpoint layer_class (sigma : R -> R) (B : R) (k : nat) : (fvec (R := R) d -> R) -> HProp
  := match k with
     | O => fun g => merely {j : Fin d & g = fun x => x j}
     | S k' => fun g => merely {m : nat & {w : fvec (R := R) m &
         {gs : Fin m -> fvec (R := R) d -> R &
           prod (prod (sum_fin m (fun j => Rabs (w j)) ≤ B)
                      (forall j, layer_class sigma B k' (gs j)))
             (g = fun x => sigma (sum_fin m (fun j => w j * gs j x)))}}}
     end.

Definition sample_norm_2inf : R
  := fmax (fun j : Fin d => sqrt (sum_fin n (fun i => X i j * X i j))).

Theorem urad_layer_class (sigma : R -> R) (rho B : R) (hrho : 0 ≤ rho) (hB : 0 ≤ B)
  (hs0 : sigma 0 = 0) (hs : forall y z, Rabs (sigma y - sigma z) ≤ rho * Rabs (y - z))
  (k : nat) (r : R) (hr : IsURad (restrict (layer_class sigma B k)) r)
  : r ≤ sample_norm_2inf * pow (2 * rho * B) k * sqrt (2 * ln (2 * INR d)).

Definition frob {p q : nat} (W : matrix (R := R) p q) : R
  := sqrt (sum_fin p (fun i => sum_fin q (fun j => W i j * W i j))).
Fixpoint ffnet_frob_le {p q : nat} (N : ffnet p q) (M : nat -> R) (j : nat) : Type
  := match N with
     | @ffnet_affine _ _ W b => (frob W ≤ M j) * (b = fun _ => 0)
     | @ffnet_layer _ _ _ W b N' => (frob W ≤ M j) * (b = fun _ => 0) * ffnet_frob_le N' M (S j)
     end%type.
Definition frob_outputs (sigma : R -> R) (k : nat) (M : nat -> R) : fvec (R := R) n -> HProp
  := fun u => merely {N : ffnet d 1 & (ffnet_depth N = k) * ffnet_frob_le N M 0
                        * (u = fun i => ffnet_eval sigma N (X i) fin_zero)}%type.

Theorem urad_frobenius (sigma : R -> R) (hs0 : forall c y, 0 ≤ c -> sigma (c * y) = c * sigma y)
  (hs : forall y z, Rabs (sigma y - sigma z) ≤ Rabs (y - z))
  (k : nat) (M : nat -> R) (r : R) (hr : IsURad (frob_outputs sigma k M) r)
  : r ≤ fold_right (fun j acc => M j * acc) 1 (seq k)
        * (sqrt (2 * ln 2 * INR k) + 1) * sqrt (sum_fin n (fun i => dot (X i) (X i))).
```

**Already in Quince.**

- `Reals/Completeness.is_lub` and `completeness` (for `urad_bounded`);
  `Combinatorics/FiniteSum.fsum` over `Fin n -> Fin 2`, with
  `finite_forall` for its finiteness.
- `Analysis/FiniteMax.fmax`, `Analysis/Sqrt.sqrt`, `Analysis/Ln`.
- The feedforward row's `ffnet`, `ffnet_eval`, `ffnet_depth`.
- Nothing at `05b6a89` defines Rademacher complexity; section 20's rows
  (a) and (b) are absent.

**Obstacles.**

- Section 20's definition is being drafted at the same time. `IsURad`
  is a stand-in; the batch replaces it with section 20's row (a)
  definition and keeps the lemmas' shapes. Its normalisation (here by
  `2ⁿ` only, not by `n`) must be matched.
- The contraction lemma is not in section 20's rows (a) or (b) as
  written. Either section 20 adds it (Shalev-Shwartz and Ben-David,
  chapter 26, states it) or this node builds it; the lead should
  decide which.
- The notes' Theorem 14.1 states `√(2 ln d)`. Its base case, the
  coordinate projections with both signs, is a class of `2d` vectors,
  and the scratch statement uses `ln (2d)` because the finite-class
  bound over `2d` vectors gives that; whether the notes' `ln d` is a
  normalisation or a slip was not settled.
- There is no `Finite Bool` instance; signs are `Fin 2`.
- GRS's `√k` route (step 4) is longer than the other steps and needs a
  moment form of Massart's lemma that section 20's row (b) may not
  state.

**Split.** (a) steps 1–3, with the contraction and hull lemmas and
Theorem 14.1, in `DeepLearning/NetworkRademacher`; (b) step 4, GRS
Theorem 1.

**Checked against.** Bartlett and Mendelson, Theorem 12, p. 469
(rendered), and Theorem 18, p. 474 (text); Telgarsky's notes,
Theorem 14.1 and Lemma 14.1, pp. 99–100 (rendered p. 100); Golowich,
Rakhlin and Shamir, arXiv 1712.06541v5, Lemma 1 (p. 6, text),
Theorem 1 (p. 7, rendered), Lemma 2 and Theorem 2 (p. 9, text); Bach,
Exercise 9.2, p. 256 (rendered), for a comparison bound; the
statements typechecked at `05b6a89`.

## Implicit bias

**Statements.** Soudry, Hoffer, Nacson, Gunasekar and Srebro, "The
implicit bias of gradient descent on separable data", *JMLR* 19 (2018)
(arXiv 1710.10345v7):

- Assumptions 1–2, p. 2: the data are linearly separable; the loss is
  positive, differentiable, monotonically decreasing to `0`, with a
  `β`-smooth risk.
- Lemma 1, p. 3 (text): the risk tends to `0`, every margin
  `wᵀ xₙ` tends to `∞`, and the gradients are square-summable.
- Theorem 3, p. 4 (rendered): for any separable dataset, any
  `β`-smooth decreasing loss with an exponential tail (Definition 2
  and Assumption 3, p. 3), any step `η < 2 β⁻¹ σ_max⁻²(X)` and any
  start, `w(t) = ŵ log t + ρ(t)` with `ŵ` the hard-margin SVM solution
  and `‖ρ(t)‖ = O(log log t)`, so `w(t)/‖w(t)‖` tends to `ŵ/‖ŵ‖`; for
  almost every dataset `ρ` is bounded.
- Theorem 9, p. 15 (rendered): Theorem 3's bounded-residual case, for
  almost every separable dataset. Its proof tracks
  `r(t) = w(t) - ŵ log t - w̃`, with `w̃` solving eq. 19 on the support
  set `S`, `η exp(-xₙᵀ w̃) = αₙ`, and `αₙ` the SVM's dual variables;
  Lemma 12 (cited there) gives, for almost every dataset, unique `α`,
  at most `d` support vectors and `αₙ ≠ 0` on `S`. The logistic loss
  is the case used here.

**Route.**

1. The logistic loss `ln (1 + e^{-u})`: positive, derivative
   `-logistic(-u)`, tail `≤ e^{-u}` for `u ≥ 0`. It satisfies
   Assumption 3 with `a = c = 1`.
2. The risk over `Fin N` with labels folded into the points, its
   gradient and its smoothness constant `Σ ‖xᵢ‖² / 4` (`ℓ'' ≤ 1/4`).
   Section 14's gradient descent with step `1/L` is the iteration.
3. Lemma 1: the descent lemma telescopes to square-summable gradients
   (`gd_grad_sum`); separability makes every gradient a strict
   descent direction for `w*` (`emp_grad_descent_dir`), so the
   gradients tend to `0` only as all margins grow, which gives the loss
   to `0` and the margins to `∞`.
4. The maximum-margin separator: the minimum-norm point of the closed
   convex set `{w : wᵀ xᵢ ≥ 1 ∀ i}`, by section 12's nearest point
   (`max_margin_exists`), unique by strict convexity of the norm.
5. Theorem 9 with genericity made explicit: assume the support set
   `S`, positive multipliers `α` with `ŵ = Σ_{i∈S} αᵢ xᵢ`, and `w̃` with
   `/L · exp(-w̃ᵀ xᵢ) = αᵢ` on `S`. The proof bounds
   `‖r(t)‖²` for `r(t) = w(t) - ŵ ln t - w̃` by showing its increments
   are summable (the paper's Lemma 10, p. 17).
6. Direction: a bounded residual and `‖w(t)‖ ≥ ‖ŵ‖ ln t - C` give
   `gd_direction` by dividing through; the general Theorem 3, with an
   `O(log log t)` residual, gives the same limit and is part (c).

**Lemmas in build order.**

```coq
(* proposed shapes; logistic from row (a) *)
Definition logistic_loss (u : R) : R := ln (1 + exp (- u)).
Lemma logistic_loss_pos (u : R) : 0 < logistic_loss u.
Lemma logistic_loss_deriv (u : R) : derivable_pt_lim logistic_loss u (- logistic (- u)).
Lemma logistic_loss_tail (u : R) (hu : 0 ≤ u) : logistic_loss u ≤ exp (- u).

(* in a section over `{Funext} {d N : nat} (X : Fin N -> fvec d), X i = yᵢ xᵢ *)
Definition emp_loss (w : fvec (R := R) d) : R
  := sum_fin N (fun i => logistic_loss (dot w (X i))).
Definition emp_grad (w : fvec (R := R) d) : fvec (R := R) d
  := fun j => sum_fin N (fun i => - logistic (- dot w (X i)) * X i j).
Definition data_sq : R := sum_fin N (fun i => dot (X i) (X i)).

Lemma emp_loss_gradient (w : fvec (R := R) d) : HasGradientAt emp_loss w (emp_grad w).
Lemma emp_loss_smooth : IsSmoothVec (data_sq / 4) emp_loss emp_grad.

Definition IsSeparable : Type := {ws : fvec (R := R) d & forall i, 0 < dot ws (X i)}.
Lemma emp_grad_descent_dir (sep : IsSeparable) (w : fvec (R := R) d)
  : dot sep.1 (emp_grad w) < 0.

(* then over `{ExcludedMiddle} *)
Theorem gd_grad_sum (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d) (T : nat)
  : sum_range (fun t => dot (emp_grad (gd_iter L emp_grad w0 t)) (emp_grad (gd_iter L emp_grad w0 t))) T
    ≤ 2 * L * emp_loss w0.
Theorem gd_loss_to_zero (sep : IsSeparable) (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L)
  (w0 : fvec (R := R) d) (eps : R) (he : 0 < eps)
  : merely {T : nat & forall t, (T <= t)%nat -> emp_loss (gd_iter L emp_grad w0 t) < eps}.
Theorem gd_margins_diverge (sep : IsSeparable) (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L)
  (w0 : fvec (R := R) d) (M : R)
  : merely {T : nat & forall t i, (T <= t)%nat -> M ≤ dot (gd_iter L emp_grad w0 t) (X i)}.

Definition IsMaxMargin (wh : fvec (R := R) d) : Type
  := (forall i, 1 ≤ dot wh (X i))
     * (forall w, (forall i, 1 ≤ dot w (X i)) -> dot wh wh ≤ dot w w).
Theorem max_margin_exists `{HasTrChoice 0 nat} (sep : IsSeparable)
  : {wh : fvec (R := R) d & IsMaxMargin wh}.
Lemma max_margin_unique (wh wh' : fvec (R := R) d) : IsMaxMargin wh -> IsMaxMargin wh' -> wh = wh'.

Theorem gd_residual_bounded (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L) (w0 : fvec (R := R) d)
  (wh : fvec (R := R) d) (hwh : IsMaxMargin wh) (S : Fin N -> Bool) (alpha : Fin N -> R)
  (hS : forall i, (S i = true -> dot wh (X i) = 1) * (S i = false -> 1 < dot wh (X i)))
  (hKKT : wh = fun j => sum_fin N (fun i => (if S i then alpha i else 0) * X i j))
  (hpos : forall i, S i = true -> 0 < alpha i)
  (wt : fvec (R := R) d) (hwt : forall i, S i = true -> / L * exp (- dot wt (X i)) = alpha i)
  : merely {C : R & forall t : nat, (1 <= t)%nat ->
      norm sqrt (gd_iter L emp_grad w0 t - (scalar (ln (INR t)) wh + wt)) ≤ C}.

Theorem gd_direction (i0 : Fin N) (L : R) (hL : data_sq / 4 ≤ L) (h0 : 0 < L)
  (w0 : fvec (R := R) d) (wh : fvec (R := R) d) (hwh : IsMaxMargin wh) (C : R)
  (hC : forall t : nat, (1 <= t)%nat -> norm sqrt (gd_iter L emp_grad w0 t - scalar (ln (INR t)) wh) ≤ C)
  (eps : R) (he : 0 < eps)
  : merely {T : nat & forall t, (T <= t)%nat ->
      norm sqrt (scalar (/ norm sqrt (gd_iter L emp_grad w0 t)) (gd_iter L emp_grad w0 t)
            - scalar (/ norm sqrt wh) wh) < eps}.
```

**Already in Quince.**

- `Optimization/GradientDescent.gd_step` (step `1/L`), `gd_iter`,
  `gd_decrease`, `gd_iter_decrease`; `Optimization/Smooth.IsSmoothVec`
  and `descent_lemma` (section 14's gradient descent (a)).
- `Topology/NearestExists.nearest_point` (section 12's Hilbert spaces
  (b)), which needs `ExcludedMiddle` and `HasTrChoice 0 nat`, and
  `Topology/Hilbert.ishilbert_dot` for `R`ᵈ as a Hilbert space.
- `LinearAlgebra/EuclideanNorm.norm` (taking `sqrt` as an argument:
  `norm sqrt v`), `Analysis/Ln`, `Analysis/Exp`.

**Obstacles.**

- "Almost every dataset" in Theorem 9 is a measure-zero exclusion; the
  scratch statement replaces it by its consequences (positive
  multipliers on the support set and a solution `w̃` of eq. 19), which a
  batch states as hypotheses. Proving that they hold generically is out
  of scope.
- `max_margin_exists` inherits `HasTrChoice 0 nat` from `nearest_point`;
  it disappears with that lemma's choice.
- The step is `1/L` (section 14's `gd_step`); Soudry et al. allow any
  `η < 2/β`. The scratch statements keep `1/L` so section 14's lemmas
  apply unchanged.
- `gd_direction` needs at least one data point (`i0`): with `N = 0`,
  `ŵ = 0` and the direction is undefined.
- The row's prerequisites omit section 12's Hilbert spaces (b), which
  steps 4 and 6 use.

**Split.** (a) steps 1–3, Lemma 1, in `DeepLearning/LogisticSeparable`;
(b) steps 4–6, the maximum-margin separator and Theorem 9 with
explicit genericity, in `DeepLearning/ImplicitBias`; (c) a later node
for Theorem 3's general exponential-tailed losses.

**Checked against.** Soudry et al., arXiv 1710.10345v7, Assumptions
1–2 (p. 2, text), Lemma 1, Definition 2 and Assumption 3 (p. 3, text),
Theorem 3 (p. 4, rendered), Theorem 9 with eq. 19 and Lemma 12's
genericity (p. 15, rendered), Lemma 10 (p. 17, text); the statements
typechecked at `05b6a89`.

## Far targets

**Statements.**

- Du, Zhai, Póczos and Singh, "Gradient descent provably optimizes
  over-parameterized neural networks", ICLR 2019 (arXiv 1810.02054v2):
  model (1), p. 2, is `f(W, a, x) = m^{-1/2} Σ_r a_r relu(w_rᵀ x)` with only
  `W` trained on the square loss (2), update (3) and gradient (4).
  Assumption 3.1 (p. 4, text) asks the limiting Gram matrix `H^∞` to
  have least eigenvalue `λ₀ > 0`. Theorem 4.1 (p. 8, rendered): with
  `m = Ω(n⁶ / (λ₀⁴ δ³))`, `wᵣ(0)` Gaussian, `aᵣ` uniform signs and
  `η = O(λ₀ / n²)`, with probability at least `1 - δ`,
  `‖u(k) - y‖² ≤ (1 - ηλ₀/2)ᵏ ‖u(0) - y‖²`.
- Jacot, Gabriel and Hongler, "Neural tangent kernel" (arXiv
  1806.07572v4), Theorem 1 (p. 5, text): at initialisation the tangent
  kernel tends to a deterministic limit as the widths grow; Theorem 2
  (p. 6, text): it stays constant during training in that limit.

**Route.** The node is a far target; the deterministic core of Du et
al.'s proof is reachable now, the rest is not.

1. The two-layer model, its update with `1{w_rᵀ x ≥ 0}` as ReLU's
   derivative, and the Gram matrix `H(W)` as a sum of feature outer
   products (`gram_feature`), hence positive semidefinite (`gram_psd`).
2. A neuron whose weight moved less than its distance to the kink keeps
   its activation pattern (`active_stable`), the event `A_ir` of
   section 4.
3. The prediction step: neurons whose pattern does not flip give
   exactly the kernel step `-η H(W)(u - y)` (`du_pred_step_no_flip`),
   and each flipped neuron adds an error bounded by its weight change
   along `xᵢ` (`du_pred_step_flips`).
4. A kernel step with `H ≥ λ/2`, a bounded step size and a small error
   contracts the squared residual by `1 - ηλ/2`
   (`kernel_step_contract`). This abstract lemma is this hint's own
   suggestion, not a statement of the paper; its arithmetic was checked
   by hand (with `c = ηλ/4 ≤ 1/4`), not against Du et al.'s constants.
5. Iterating gives the linear rate (`du_linear_rate`).
6. Blocked: the random initialisation (Gaussian `wᵣ(0)`, the
   concentration of `H(0)` around `H^∞`, and the anti-concentration
   that few neurons are near the kink) needs Gaussian vectors in `R`ᵈ
   (section 22's normal family row) and matrix concentration, which no
   row supplies; the map row names it as a gap.
7. Blocked: Jacot et al.'s infinite-width limit needs Gaussian process
   limits; a separate far target.

**Lemmas in build order.**

```coq
(* proposed shapes; in a section over `{Funext} `{ExcludedMiddle} {d n m : nat}
   (X : Fin n -> fvec d) (y : fvec n) (a : fvec m) *)
Definition two_layer (W : matrix (R := R) m d) (x : fvec (R := R) d) : R
  := / sqrt (INR m) * sum_fin m (fun r => a r * relu (dot (W r) x)).
Definition preds (W : matrix (R := R) m d) : fvec (R := R) n := fun i => two_layer W (X i).
Definition active (W : matrix (R := R) m d) (r : Fin m) (x : fvec (R := R) d) : R
  := if dec (0 ≤ dot (W r) x) then 1 else 0.

Definition du_step (eta : R) (W : matrix (R := R) m d) : matrix (R := R) m d
  := fun r j => W r j - eta * (/ sqrt (INR m) * a r
       * sum_fin n (fun i => (preds W i - y i) * active W r (X i) * X i j)).
Fixpoint du_iter (eta : R) (W0 : matrix (R := R) m d) (k : nat) : matrix (R := R) m d
  := match k with
     | O => W0
     | S k' => du_step eta (du_iter eta W0 k')
     end.

Definition gram (W : matrix (R := R) m d) (i j : Fin n) : R
  := dot (X i) (X j) / INR m * sum_fin m (fun r => active W r (X i) * active W r (X j)).
Definition feature (W : matrix (R := R) m d) (x : fvec (R := R) d) (r : Fin m) (j : Fin d) : R
  := / sqrt (INR m) * a r * active W r x * x j.

Lemma gram_feature (ha : forall r, a r * a r = 1) (W : matrix (R := R) m d) (i j : Fin n)
  : gram W i j = sum_fin m (fun r => sum_fin d (fun l => feature W (X i) r l * feature W (X j) r l)).
Lemma gram_psd (W : matrix (R := R) m d) (v : fvec (R := R) n)
  : 0 ≤ sum_fin n (fun i => sum_fin n (fun j => v i * gram W i j * v j)).
Lemma active_stable (W W0 : matrix (R := R) m d) (r : Fin m) (x : fvec (R := R) d)
  (hx : dot x x = 1)
  (hfar : dot (fun j => W r j - W0 r j) (fun j => W r j - W0 r j) < dot (W0 r) x * dot (W0 r) x)
  : active W r x = active W0 r x.

Definition kernel_step (eta : R) (W : matrix (R := R) m d) (i : Fin n) : R
  := - eta * sum_fin n (fun j => gram W i j * (preds W j - y j)).

Theorem du_pred_step_no_flip (ha : forall r, a r * a r = 1) (eta : R) (W : matrix (R := R) m d)
  (i : Fin n) (hflip : forall r, active (du_step eta W) r (X i) = active W r (X i))
  : preds (du_step eta W) i - preds W i = kernel_step eta W i.
Theorem du_pred_step_flips (ha : forall r, a r * a r = 1) (eta : R) (W : matrix (R := R) m d)
  (i : Fin n)
  : Rabs (preds (du_step eta W) i - preds W i - kernel_step eta W i)
    ≤ / sqrt (INR m) * sum_fin m (fun r =>
        Rabs (active (du_step eta W) r (X i) - active W r (X i)) * 2
        * Rabs (dot (fun j => du_step eta W r j - W r j) (X i))).

(* this hint's own suggestion, not a statement of Du et al. *)
Theorem kernel_step_contract (lam eta : R) (hl : 0 < lam) (he : 0 < eta) (hc : eta * lam ≤ 1)
  (Hk : Fin n -> Fin n -> R) (u u' e : fvec (R := R) n)
  (hH : forall v, lam / 2 * dot v v ≤ sum_fin n (fun i => sum_fin n (fun j => v i * Hk i j * v j)))
  (hnorm : forall v, eta * eta * sum_fin n (fun i => sum_fin n (fun j => Hk i j * v j)
                                                    * sum_fin n (fun j => Hk i j * v j))
                     ≤ eta * lam / 4 * dot v v)
  (hstep : forall i, u' i - u i = - eta * sum_fin n (fun j => Hk i j * (u j - y j)) + e i)
  (hsmall : dot e e ≤ eta * eta * lam * lam / (4 * 4 * 4 * 4) * dot (u - y) (u - y))
  : dot (u' - y) (u' - y) ≤ (1 - eta * lam / 2) * dot (u - y) (u - y).

Theorem du_linear_rate (lam eta : R) (hl : 0 < lam) (he : 0 < eta) (W0 : matrix (R := R) m d)
  (hstep : forall k, dot (preds (du_iter eta W0 (S k)) - y) (preds (du_iter eta W0 (S k)) - y)
                     ≤ (1 - eta * lam / 2)
                       * dot (preds (du_iter eta W0 k) - y) (preds (du_iter eta W0 k) - y))
  (k : nat)
  : dot (preds (du_iter eta W0 k) - y) (preds (du_iter eta W0 k) - y)
    ≤ pow (1 - eta * lam / 2) k * dot (preds W0 - y) (preds W0 - y).
```

**Already in Quince.**

- `Optimization/GradientDescentLinear` (section 14's gradient descent
  (b)) proves linear rates under the Polyak-Łojasiewicz inequality; a
  batch should check whether `du_linear_rate` is an instance of its
  iteration lemma before proving it.
- `Probability/NormalDensity` and the section 6 rows on the normal
  density (differential entropy (b)) give the one-dimensional normal
  law; concentration (a) gives Hoeffding's inequality. Neither gives
  Gaussian vectors, the least eigenvalue of `H^∞`, or matrix
  concentration.
- `LinearAlgebra/DotProduct.dot`, `Analysis/Sqrt.sqrt`.

**Obstacles.**

- Du et al.'s probability statement needs absent rows: Gaussian
  vectors in `R`ᵈ, positive-definiteness of `H^∞` (their Theorem 3.1
  needs the data to be non-parallel), and concentration of `H(0)`. The
  node should be split into the deterministic core now and the random
  part later.
- `kernel_step_contract` is not from the paper; a batch may prefer to
  follow Du et al.'s own inequality chain in section 4, which bounds
  the flip error through the event `A_ir`.
- Jacot et al.'s limit theorems (infinite width, Gaussian process
  initialisation) are beyond any row at `05b6a89` and should stay a
  far target.
- Telgarsky's notes treat the NTK in section 8 (p. 63) and gradient
  flow in section 10.2 (p. 80); those sections were not read in detail
  for this hint.
- The row named no prerequisites; the new row names the feedforward
  row and section 14's gradient descent (b). The random part's
  prerequisites (Gaussian vectors, matrix concentration) are not rows
  yet, which is a scope gap for the lead.
- `H` as a variable name clashes with `Funext`'s instance name in the
  section; the scratch file uses `Hk`.

**Split.** (a) steps 1–5, the deterministic core, in
`DeepLearning/OverparamCore`; (b) the random initialisation of Theorem
4.1, after Gaussian vectors and matrix concentration exist; (c) the
neural tangent kernel limit of Jacot et al., a far target.

**Checked against.** Du et al., arXiv 1810.02054v2, model (1)–(4)
(p. 2, text), Assumption 3.1 (p. 4, text), Theorems 3.1–3.2 (p. 5,
text), Theorem 4.1, Condition 4.1, Corollary 4.1 and Lemma 4.1 (p. 8,
rendered); Jacot et al., arXiv 1806.07572v4, Theorems 1 and 2
(pp. 5–6, text); the statements typechecked at `05b6a89`.
