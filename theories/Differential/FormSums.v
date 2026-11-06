(** Sums, products and alternations used by the pullback of forms. The
    product rule for [k] factors; a multilinear map is linear in each
    place, so [Σⱼ pⱼ M (…, hⱼ, …) = M (…, Σⱼ pⱼ hⱼ, …)]; a partial on an
    open set passes to a map equal to it there. An alternating sum
    [Σ_s sign s · F (v ∘ s)] of a map [F] fixed by a transposition is
    [0], since reindexing by [s ↦ s ∘ τ] negates it. Weights move from
    the right factor of a wedge into a combination of left factors, and
    [d] is additive.

    Original, over [Tensor/Wedge], [Differential/ExtDeriv] and
    [Analysis/PartialIncrement].

    Contents:
    1. Products, sums and partials
    2. Alternating sums
    3. Examples

    Layer: Differential.
    Dependencies: Forms, ExtDeriv; Tensor Multilinear, Wedge, WedgeLinear;
    Analysis Derivatives, OpenVec, PartialIncrement, TaylorPoly;
    LinearAlgebra PermSum, Determinant; Algebra Module, FreeModule,
    SymmetricGroup; Combinatorics ListSum, FiniteTypes, FiniteSum,
    FiniteSumRing, FiniteSumTypes; Numbers Linarith; Reals Axioms, Ring;
    Hierarchy FinSets, Operations, Notations, Monoid, Ring, Update; HoTT
    Basics, Types, Truncations.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import FinSets Operations Notations Monoid Ring Update.
From Quince.Reals Require Import Axioms Ring.
From Quince.Numbers Require Import Linarith.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum FiniteSumRing
  FiniteSumTypes.
From Quince.Algebra Require Import Module FreeModule SymmetricGroup.
From Quince.LinearAlgebra Require Import PermSum Determinant.
From Quince.Analysis Require Import Derivatives OpenVec PartialIncrement TaylorPoly.
From Quince.Tensor Require Import Multilinear Wedge WedgeLinear.
From Quince.Differential Require Import Forms ExtDeriv.

Local Open Scope hierarchy_scope.

#[local] Hint Extern 0 (@IsCommutativeMonoid R _ _) =>
  exact (@iscommutativemonoid_isabgroup R _ _ _ ring_plus_group) : typeclass_instances.

(** * 1. Products, sums and partials *)

Section Sums.

  Context `{Funext}.

  (** The product rule for [k] factors. *)
  Lemma derivable_pt_lim_prod_fin {k : nat} (f : Fin k -> R -> R) (d : Fin k -> R) (t : R)
    (h : forall a, derivable_pt_lim (f a) t (d a))
    : derivable_pt_lim (fun s => prod_fin k (fun a => f a s)) t
        (sum_fin k (fun a => prod_fin k (update (X := fun _ => R) (fun b => f b t) a (d a)))).
  Proof.
    induction k as [| k IH].
    - exact (derivable_pt_lim_const _ _).
    - pose proof (derivable_pt_lim_mult _ _ t _ _
                    (IH (fun a => f (inl a)) (fun a => d (inl a)) (fun a => h (inl a)))
                    (h (inr tt))) as e.
      refine (transport (derivable_pt_lim _ t) _ e).
      change (sum_fin k.+1 ?F) with (sum_fin k (fun a => F (inl a)) + F (inr tt)).
      cbv beta.
      assert (ps : forall F : Fin k.+1 -> R,
                 prod_fin k.+1 F = prod_fin k (fun a => F (inl a)) * F (inr tt))
        by (intro F; reflexivity).
      rewrite !ps, update_same.
      rewrite (sum_fin_ext k
                 (fun a => prod_fin k (fun b => update (fun b0 : Fin k.+1 => f b0 t) (inl a)
                                                  (d (inl a)) (inl b))
                           * update (fun b0 : Fin k.+1 => f b0 t) (inl a) (d (inl a)) (inr tt))
                 (fun a => prod_fin k (update (fun b : Fin k => f (inl b) t) a (d (inl a)))
                           * f (inr tt) t)).
      2: { intro a. rewrite update_other by exact (inl_ne_inr _ _).
           apply (ap (fun x => x * _)). apply prod_fin_ext. intro b.
           destruct (dec_paths a b) as [p | np].
           - destruct p. rewrite !update_same. reflexivity.
           - rewrite !update_other;
               [reflexivity | exact np | exact (fun p => np (path_sum_inl _ p))]. }
      assert (q : (fun b => update (fun b0 : Fin k.+1 => f b0 t) (inr tt) (d (inr tt)) (inl b))
                  = fun b => f (inl b) t).
      { apply path_forall. intro b. rewrite update_other; [reflexivity | exact (inr_ne_inl _ _)]. }
      rewrite q, <- sum_fin_mult_r. reflexivity.
  Qed.

  (** A multilinear map is linear in each place. *)
  Lemma multilinear_update_sum {k m n : nat} (M : (Fin k -> fvec (R := R) m) -> R)
    `{!IsMultilinear (R := R) (M := fun _ => fvec (R := R) m) M}
    (W : Fin k -> fvec (R := R) m) (a : Fin k) (p : Fin n -> R) (h : Fin n -> fvec (R := R) m)
    : sum_fin n (fun j => p j * M (update W a (h j)))
      = M (update W a (fun i => sum_fin n (fun j => p j * h j i))).
  Proof.
    induction n as [| n IH].
    - symmetry. refine (multilinear_zero (R := R) M _ a _). rewrite update_same. reflexivity.
    - assert (sf : forall F : Fin n.+1 -> R,
                 sum_fin n.+1 F = sum_fin n (fun j => F (inl j)) + F (inr tt))
        by reflexivity.
      rewrite sf, (IH (fun j => p (inl j)) (fun j => h (inl j))).
      pose proof (@multilinear_plus R k (fun _ => fvec m) _ _ R _ _ M _ W a
                    (fun i => sum_fin n (fun j => p (inl j) * h (inl j) i))
                    (scalar (p (inr tt)) (h (inr tt)))) as e.
      pose proof (@multilinear_scalar R k (fun _ => fvec m) _ _ R _ _ M _ W a
                    (p (inr tt)) (h (inr tt))) as e2.
      change (scalar (p (inr tt)) (M (update W a (h (inr tt)))))
        with (p (inr tt) * M (update W a (h (inr tt)))) in e2.
      rewrite <- e2, <- e. apply ap. apply ap. apply path_forall. intro i.
      rewrite sf. reflexivity.
  Qed.

  (** An updated family read at the coordinates [g]. *)
  Lemma update_eval {k m : nat} (W : Fin k -> fvec (R := R) m) (a : Fin k) (x : fvec (R := R) m)
    (g : Fin k -> Fin m) (b : Fin k)
    : update W a x b (g b) = update (X := fun _ => R) (fun b => W b (g b)) a (x (g a)) b.
  Proof.
    destruct (dec_paths a b) as [p | np].
    - destruct p. rewrite !update_same. reflexivity.
    - rewrite !update_other; [reflexivity | exact np | exact np].
  Qed.

  (** A partial on an open set passes to a map equal to it there. *)
  Lemma rpartial_eq_on {n : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (f g : fvec (R := R) n -> R) (y : fvec n) (u : U y) (j : Fin n) (l : R)
    (hfg : forall z, U z -> f z = g z) (hf : rpartial f y j l)
    : rpartial g y j l.
  Proof.
    refine (Trunc_rec _ (oU y u)). intros [r [pr hr]].
    exact (rpartial_local f g y j l r pr (fun k hk => hfg _ (hr k hk)) hf).
  Qed.

  (** * 2. Alternating sums *)

  (** An alternating sum of a map fixed by a transposition is [0]:
      reindexing by [s ↦ s ∘ τ] negates it. *)
  Lemma alt_sum_swap_zero {N : nat} {V : Type} (F : (Fin N -> V) -> R) (a b : Fin N)
    (nab : a <> b) (hF : forall x, F (fun i => x (swap a b i)) = F x) (u : Fin N -> V)
    : fsum (fun s : perm (Fin N) => sign_ring s * F (fun i => u (s i))) = 0.
  Proof.
    set (G := fun s : perm (Fin N) => sign_ring s * F (fun i => u (s i))).
    assert (e : fsum G = - fsum G).
    { refine ((fsum_equiv (equiv_perm_op_r (swap a b)) G)^ @ _). rewrite <- fsum_neg.
      apply fsum_ext. intro s. unfold G. cbn.
      rewrite (sign_ring_swap_r a b nab s), (hF (fun i => u (s i))). ring_paths. }
    linarith.
  Qed.

  (** A combination of left factors, each with its weight moved from the
      right factor. *)
  Lemma wedge_alt_combine {V : Type} {N k l : nat} (A : Fin N -> (Fin k -> V) -> R)
    (c : Fin N -> R) (b : (Fin l -> V) -> R) (v : Fin (l + k)%nat -> V)
    : sum_fin N (fun j => wedge_alt (A j) (fun u => c j * b u) v)
      = wedge_alt (fun a => sum_fin N (fun j => c j * A j a)) b v.
  Proof.
    unfold wedge_alt. rewrite <- sum_fin_mult_l. apply ap.
    rewrite <- fsum_fin, fsum_swap. apply fsum_ext. intro s.
    rewrite fsum_fin, sum_fin_mult_r, sum_fin_mult_l. apply sum_fin_ext. intro j. ring_paths.
  Qed.

  (** [d] is additive in [D]. *)
  Lemma ext_deriv_plus {n k : nat} (D D' : Fin n -> form n k) (x : fvec (R := R) n)
    (v : Fin k.+1 -> fvec (R := R) n)
    : ext_deriv (fun j y u => D j y u + D' j y u) x v = ext_deriv D x v + ext_deriv D' x v.
  Proof.
    unfold ext_deriv, wedge. rewrite <- sum_fin_plus. apply sum_fin_ext. intro j.
    exact (wedge_alt_plus_r _ _ _ _).
  Qed.

  (** [d] of the zero family is zero. *)
  Lemma ext_deriv_const_zero {n k : nat} (x : fvec (R := R) n) (v : Fin k.+1 -> fvec (R := R) n)
    : ext_deriv (n := n) (k := k) (fun _ _ _ => 0) x v = 0.
  Proof.
    assert (e : ext_deriv (n := n) (k := k) (fun _ _ _ => 0) x v
                = ext_deriv (fun _ _ _ => 0) x v + ext_deriv (fun _ _ _ => 0) x v).
    { refine (_ @ ext_deriv_plus (fun _ _ _ => 0) (fun _ _ _ => 0) x v).
      refine (ap (fun D => ext_deriv D x v) _).
      apply path_forall; intro j. apply path_forall; intro z. apply path_forall; intro u.
      change (0 = 0 + 0 :> R). ring_paths. }
    set (d := ext_deriv (n := n) (k := k) (fun _ _ _ => 0) x v) in *.
    refine (_ @ ap (fun t => t - d) e^ @ _).
    - change (d = (d + d) - d). ring_paths.
    - change (d - d = 0). ring_paths.
  Qed.

  (** [d] of a difference. *)
  Lemma ext_deriv_sub {n k : nat} (D D' : Fin n -> form n k) (x : fvec (R := R) n)
    (v : Fin k.+1 -> fvec (R := R) n)
    : ext_deriv (fun j y u => D j y u - D' j y u) x v = ext_deriv D x v - ext_deriv D' x v.
  Proof.
    assert (e : ext_deriv D x v
                = ext_deriv (fun j y u => D j y u - D' j y u) x v + ext_deriv D' x v).
    { refine (_ @ ext_deriv_plus (fun j y u => D j y u - D' j y u) D' x v).
      refine (ap (fun E => ext_deriv E x v) _).
      apply path_forall; intro j. apply path_forall; intro z. apply path_forall; intro u.
      change (D j z u = (D j z u - D' j z u) + D' j z u). ring_paths. }
    rewrite e.
    set (d := ext_deriv (fun j y u => D j y u - D' j y u) x v).
    change (d = (d + ext_deriv D' x v) - ext_deriv D' x v). ring_paths.
  Qed.

End Sums.

(** * 3. Examples *)

Section Examples.

  Context `{Funext}.

  (** Updating a family, then reading it at [g], computed at a point. *)
  Example update_eval_at (x : fvec (R := R) 2)
    : update (X := fun _ => fvec (R := R) 2) (fun _ : Fin 2 => fbasis 2 fin_zero) fin_zero x
        fin_zero fin_last
      = x fin_last := idpath.

End Examples.
