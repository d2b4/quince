(** The product rule for a bounded multilinear map of differentiable
    arguments. Let [Φ] be multilinear in [k] arguments, the [i]-th in a
    normed space [V i] of its own, with [‖Φ u‖ ≤ c Π_i ‖u i‖]. If each
    [f i : D -> V i] has the derivative [L i] at [x], then
    [y ↦ Φ (f₁ y, …, f_k y)] has the derivative
    [h ↦ Σ_i Φ (f₁ x, …, L i h, …, f_k x)] there
    ([fderiv_multilinear]).

    The proof is by induction on [k]. Fixing all arguments but the last
    makes [Φ] a bounded linear map of the last one ([ml_curry_last]),
    and the map [u ↦ ml_curry_last u] is multilinear and bounded into
    the normed space of bounded linear maps. Evaluation is bilinear, so
    the bilinear product rule of Differential/FDerivBilinear
    ([fderiv_mult_bilinear]) adds the last argument to the induction
    hypothesis.

    The results take [ExcludedMiddle] and, through the reals,
    [Univalence], but no choice.

    Written here; the bilinear case is Differential/FDerivBilinear.

    Contents:
    1. Families over [Fin (k + 1)]
    2. Fixing all arguments but the last
    3. The product rule
    4. Examples

    Layer: Differential.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import FinSets Update Operations Notations Monoid CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs AbsTriangle.
From Quince.Combinatorics Require Import ListSum.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Tensor Require Import Multilinear.
From Quince.Algebra Require Import Module ModuleHom Bilinear.
From Quince.Functional Require Import Normed NormedInstances BoundedLinear BoundedLinearSpace.
From Quince.Differential Require Import FDeriv FDerivBilinear.

Local Open Scope hierarchy_scope.

(** * 1. Families over [Fin (k + 1)] *)

(** A family over [Fin k] and a last entry. *)
Definition fin_snoc_dep {k : nat} {V : Fin (S k) -> Type} (u : forall i : Fin k, V (inl i))
  (v : V (inr tt)) : forall i, V i
  := fun i => match i return V i with
              | inl j => u j
              | inr t => match t as t' return V (inr t') with tt => v end
              end.

Section Snoc.
  Context `{Funext} {k : nat} {V : Fin (S k) -> Type}.

  Lemma fin_snoc_dep_eta (w : forall i, V i)
    : fin_snoc_dep (fun j => w (inl j)) (w (inr tt)) = w.
  Proof. apply path_forall. intros [j | []]; reflexivity. Qed.

  Lemma update_snoc_inl (u : forall i : Fin k, V (inl i)) (v : V (inr tt)) (i : Fin k)
    (a : V (inl i))
    : update (fin_snoc_dep u v) (inl i) a = fin_snoc_dep (update u i a) v.
  Proof.
    apply path_forall. intros [j | []].
    - destruct (dec_paths i j) as [q | nq].
      + destruct q. exact (update_same V (fin_snoc_dep u v) (inl i) a @ (update_same (fun j => V (inl j)) u i a)^).
      + refine (update_other _ _ _ _ _ (fun e => nq (path_sum_inl _ e)) @ _).
        exact (update_other _ _ _ _ _ nq)^.
    - exact (update_other _ _ _ _ _ (inl_ne_inr _ _)).
  Qed.

  Lemma update_snoc_inr (u : forall i : Fin k, V (inl i)) (v a : V (inr tt))
    : update (fin_snoc_dep u v) (inr tt) a = fin_snoc_dep u a.
  Proof.
    apply path_forall. intros [j | []].
    - exact (update_other _ _ _ _ _ (inr_ne_inl _ _)).
    - exact (update_same _ _ _ _).
  Qed.
End Snoc.

(** A product of nonnegative factors is nonnegative. *)
Lemma prod_fin_nonneg_of `{ua : Univalence} (k : nat) (a : Fin k -> R) (ha : forall i, 0 ≤ a i)
  : 0 ≤ prod_fin k a.
Proof.
  induction k as [|k IH]; [exact (Rlt_le_incl _ _ Rlt_0_1)|].
  exact (Rmult_le_pos _ _ (IH _ (fun i => ha (inl i))) (ha (inr tt))).
Qed.

(** [Φ] is bounded by a constant times the product of the norms of its
    arguments. *)
Definition ml_bounded {k : nat} {V : Fin k -> Type} (nV : forall i, V i -> R) {W : Type}
  (nW : W -> R) (Φ : (forall i, V i) -> W) : Type
  := merely {c : R & prod (0 ≤ c) (forall u, nW (Φ u) ≤ c * prod_fin k (fun i => nV i (u i)))}.

(** Two derivatives that agree pointwise, of maps that agree pointwise. *)
Lemma fderiv_ext `{Funext} {E F : Type} `{Plus E, Scalar R E} `{Plus F, Neg F, Scalar R F}
  (nE : E -> R) (nF : F -> R) (f g : E -> F) (x : E) (L M : E -> F)
  (ef : forall y, f y = g y) (eL : forall h, L h = M h) (hf : HasFDerivAt nE nF f x L)
  : HasFDerivAt nE nF g x M.
Proof.
  destruct (path_forall _ _ ef), (path_forall _ _ eL). exact hf.
Qed.

(** * 2. Fixing all arguments but the last *)

Section CurryLast.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {k : nat} {V : Fin (S k) -> Type} {pV : forall i, Plus (V i)}
    {zV : forall i, Zero (V i)} {gV : forall i, Neg (V i)} {sV : forall i, Scalar R (V i)}
    (nV : forall i, V i -> R) {hV : forall i, IsNormedModule (V i) Rabs (nV i)}
    {W : Type} `{Plus W, Zero W, Neg W, Scalar R W} (nW : W -> R)
    `{!IsNormedModule W Rabs nW}
    (Φ : (forall i, V i) -> W) `{!IsMultilinear (R := R) (M := V) Φ}
    (hb : ml_bounded nV nW Φ).

  Local Notation BL := (BoundedLinear R (nV (inr tt)) nW).

  Global Instance isboundedlinear_curry_last (u : forall i : Fin k, V (inl i))
    : IsBoundedLinear (K := R) (nV (inr tt)) nW (fun v => Φ (fin_snoc_dep u v)).
  Proof.
    constructor.
    - constructor; intros.
      + exact ((ap Φ (update_snoc_inr u m (m + m')))^
               @ multilinear_plus (fin_snoc_dep u m) (inr tt) m m'
               @ ap011 plus (ap Φ (update_snoc_inr u m m)) (ap Φ (update_snoc_inr u m m'))).
      + exact ((ap Φ (update_snoc_inr u m (scalar r m)))^
               @ multilinear_scalar (fin_snoc_dep u m) (inr tt) r m
               @ ap (scalar r) (ap Φ (update_snoc_inr u m m))).
    - refine (Trunc_functor (-1) _ hb). intros [c [pc hc]].
      refine (c * prod_fin k (fun i => nV (inl i) (u i)); (_, fun v => _)).
      + exact (Rmult_le_pos _ _ pc (prod_fin_nonneg_of _ _ (fun i =>
                 normed_nonneg (abs := Rabs) (u i)))).
      + refine (Rle_rewrite_r _ (hc (fin_snoc_dep u v))).
        change (c * (prod_fin k (fun i => nV (inl i) (u i)) * nV (inr tt) v)
                = c * prod_fin k (fun i => nV (inl i) (u i)) * nV (inr tt) v).
        cring_paths.
  Qed.

  (** [Φ] as a bounded linear map of its last argument. *)
  Definition ml_curry_last (u : forall i : Fin k, V (inl i)) : BL
    := Build_BoundedLinear _ _ (fun v => Φ (fin_snoc_dep u v)) _.

  Global Instance ismultilinear_curry_last
    : IsMultilinear (R := R) (M := fun i => V (inl i)) ml_curry_last.
  Proof.
    constructor.
    - intros u i a b. refine (path_bounded_linear Rabs _ _ _ _ (fun v => _)).
      exact ((ap Φ (update_snoc_inl u v i (a + b)))^
             @ multilinear_plus (fin_snoc_dep u v) (inl i) a b
             @ ap011 plus (ap Φ (update_snoc_inl u v i a)) (ap Φ (update_snoc_inl u v i b))).
    - intros u i r a. refine (path_bounded_linear Rabs _ _ _ _ (fun v => _)).
      exact ((ap Φ (update_snoc_inl u v i (scalar r a)))^
             @ multilinear_scalar (fin_snoc_dep u v) (inl i) r a
             @ ap (scalar r) (ap Φ (update_snoc_inl u v i a))).
  Qed.

  Lemma ml_bounded_curry_last
    : ml_bounded (fun i => nV (inl i)) (bl_norm (nV (inr tt)) nW) ml_curry_last.
  Proof.
    refine (Trunc_functor (-1) _ hb). intros [c [pc hc]].
    refine (c; (pc, fun u => _)).
    refine (bl_norm_least _ _ _ _ _ (fun v => _)).
    - exact (Rmult_le_pos _ _ pc (prod_fin_nonneg_of _ _ (fun i =>
               normed_nonneg (abs := Rabs) (u i)))).
    - refine (Rle_rewrite_r _ (hc (fin_snoc_dep u v))).
        change (c * (prod_fin k (fun i => nV (inl i) (u i)) * nV (inr tt) v)
                = c * prod_fin k (fun i => nV (inl i) (u i)) * nV (inr tt) v).
        cring_paths.
  Qed.
End CurryLast.

(** * 3. The product rule *)

Section Rule.
  Context `{lem : ExcludedMiddle} `{ua : Univalence}.
  Context {D : Type} `{Plus D, Zero D, Neg D, Scalar R D} (nD : D -> R)
    {hD : IsNormedModule D Rabs nD}.

  (** Evaluation of bounded linear maps is bilinear and bounded. *)
  Lemma isbilinear_bl_eval {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E}
    `{Plus F, Zero F, Neg F, Scalar R F} (nE : E -> R) (nF : F -> R)
    `{!IsNormedModule E Rabs nE} `{!IsNormedModule F Rabs nF}
    : IsBilinear (R := R) (fun (A : BoundedLinear R nE nF) (v : E) => A v).
  Proof.
    constructor; intros; try reflexivity.
    - exact (modulehom_plus _ _ _).
    - exact (modulehom_scalar _ _ _).
  Qed.

  Lemma bl_eval_bounded {E F : Type} `{Plus E, Zero E, Neg E, Scalar R E}
    `{Plus F, Zero F, Neg F, Scalar R F} (nE : E -> R) (nF : F -> R)
    `{!IsNormedModule E Rabs nE} `{!IsNormedModule F Rabs nF}
    : merely {c : R & prod (0 ≤ c) (forall (A : BoundedLinear R nE nF) (v : E),
                                      nF (A v) ≤ c * (bl_norm nE nF A * nE v))}.
  Proof.
    refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun A v => _))).
    refine (Rle_rewrite_r _ (bl_le Rabs nE nF A v)). cring_paths.
  Qed.

  Theorem fderiv_multilinear (k : nat) {V : Fin k -> Type} {pV : forall i, Plus (V i)}
    {zV : forall i, Zero (V i)} {gV : forall i, Neg (V i)} {sV : forall i, Scalar R (V i)}
    (nV : forall i, V i -> R) {hV : forall i, IsNormedModule (V i) Rabs (nV i)}
    {W : Type} {pW : Plus W} {zW : Zero W} {gW : Neg W} {sW : Scalar R W} (nW : W -> R)
    {hW : IsNormedModule W Rabs nW}
    (Φ : (forall i, V i) -> W) {hm : IsMultilinear (R := R) (M := V) Φ}
    (hb : ml_bounded nV nW Φ)
    (f L : forall i, D -> V i) (x : D) (hf : forall i, HasFDerivAt nD (nV i) (f i) x (L i))
    : HasFDerivAt nD nW (fun y => Φ (fun i => f i y)) x
        (fun h => sum_fin k (fun i => Φ (update (fun j => f j x) i (L i h)))).
  Proof.
    revert V pV zV gV sV nV hV W pW zW gW sW nW hW Φ hm hb f L hf.
    induction k as [|k IH]; intros.
    - refine (fderiv_ext nD nW (fun _ => Φ (fun i => f i x)) _ x (fun _ => 0) _ _ (fun _ => idpath)
                (fderiv_const nD nW _ x)).
      intro y. apply ap, path_forall. intros [].
    - pose (Φ' := ml_curry_last nV nW Φ hb).
      pose proof (IH (fun i => V (inl i)) (fun i => pV (inl i)) (fun i => zV (inl i))
                    (fun i => gV (inl i)) (fun i => sV (inl i)) (fun i => nV (inl i))
                    (fun i => hV (inl i)) _ _ _ _ _ (bl_norm (nV (inr tt)) nW) _ Φ' _
                    (ml_bounded_curry_last nV nW Φ hb)
                    (fun i => f (inl i)) (fun i => L (inl i)) (fun i => hf (inl i))) as h1.
      pose proof (fderiv_mult_bilinear (G := W) (bl_norm (nV (inr tt)) nW) (nV (inr tt)) nW
                    (fun (A : BoundedLinear R (nV (inr tt)) nW) v => A v)
                    (IsBilinear0 := isbilinear_bl_eval (IsNormedModule0 := hV (inr tt))
                                      (IsNormedModule1 := hW) _ _)
                    (bl_eval_bounded (IsNormedModule0 := hV (inr tt)) (IsNormedModule1 := hW)
                       (nV (inr tt)) nW)
                    nD (IsNormed1 := hV (inr tt)) (IsNormed2 := hW) (IsNormed3 := hD)
                    _ (f (inr tt)) x _ (L (inr tt)) h1 (hf (inr tt))) as h2.
      refine (fderiv_ext _ _ _ _ _ _ _ _ _ h2).
      + intro y. exact (ap Φ (fin_snoc_dep_eta (fun i => f i y))).
      + intro h.
        refine (ap (fun t => _ + t)
                  (sum_fin_hom (fun A : BoundedLinear R (nV (inr tt)) nW => A (f (inr tt) x))
                     idpath (fun _ _ => idpath) k _) @ _).
        refine (abgroup_comm (op := plus) _ _ @ _).
        refine (ap011 plus (sum_fin_ext k _ _ (fun i => _)) _).
        * exact (ap Φ ((update_snoc_inl _ _ i _)^
                       @ ap (fun t => update t (inl i) (L (inl i) h))
                            (fin_snoc_dep_eta (fun j => f j x)))).
        * exact (ap Φ ((update_snoc_inr _ (f (inr tt) x) _)^
                       @ ap (fun t => update t (inr tt) (L (inr tt) h))
                            (fin_snoc_dep_eta (fun j => f j x)))).
  Qed.
End Rule.

(** * 4. Examples *)

(** The last entry of [fin_snoc_dep u v] is [v], and the others are [u]'s. *)
Example fin_snoc_dep_last {V : Fin 2 -> Type} (u : forall i : Fin 1, V (inl i)) (v : V (inr tt))
  : (fin_snoc_dep u v (inr tt) = v) * (fin_snoc_dep u v (inl (inr tt)) = u (inr tt))
  := (idpath, idpath).

(** The product of two reals is bounded by the product of their absolute
    values. *)
Example ml_bounded_mult `{lem : ExcludedMiddle} `{ua : Univalence}
  : ml_bounded (V := fun _ : Fin 2 => R) (fun _ => Rabs) Rabs
      (fun u => u (inl (inr tt)) * u (inr tt)).
Proof.
  refine (tr (1; (Rlt_le_incl _ _ Rlt_0_1, fun u => _))).
  refine (Rle_rewrite_r _ (Rle_of_eq _ _ (Rabs_mult _ _))).
  change (Rabs (u (inl (inr tt))) * Rabs (u (inr tt))
          = 1 * (1 * Rabs (u (inl (inr tt))) * Rabs (u (inr tt)))).
  cring_paths.
Qed.

(** [ml_curry_last] puts its argument last. *)
Example ml_curry_last_at `{lem : ExcludedMiddle} `{ua : Univalence}
  (hb : ml_bounded (V := fun _ : Fin 2 => R) (fun _ => Rabs) Rabs
          (fun u => u (inl (inr tt)) * u (inr tt)))
  `{!IsMultilinear (R := R) (M := fun _ : Fin 2 => R) (fun u => u (inl (inr tt)) * u (inr tt))}
  (a v : R)
  : ml_curry_last (V := fun _ : Fin 2 => R) (fun _ => Rabs) Rabs
      (fun u => u (inl (inr tt)) * u (inr tt)) hb (fun _ => a) v = a * v
  := idpath.
