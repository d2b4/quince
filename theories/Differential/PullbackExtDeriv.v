(** The pullback commutes with the exterior derivative:
    [d (φ* w) = φ* (d w)] at each point of an open [U], for [φ] of class
    [C²] from [U] into an open [V], with its Jacobian [J x i j = ∂ⱼ φᵢ x],
    and [w] a form of class [C¹] on [V]. Expanding [w (φ z)] in the
    standard basis, [φ* w z v] is a finite sum of products of entries of
    [J z · vₐ] with the coefficients [w (φ z) (e_g)]; the product rule
    and the chain rule give the partial along [j] as
    [Σₗ ∂ⱼ φₗ · φ* (∂ₗ w) + Σₐ w (φ y) (…, H_j vₐ, …)], the second sum
    carrying the second partials [H_j u = Σ_c ∂ⱼ ∂_c φ · u_c] in the
    [a]-th place ([rpartial_pullback]). Under [d] the first sum is
    [φ* (d w)], since [Σⱼ ∂ⱼ φₗ dxⱼ] is [φ* (dyₗ)]. The second vanishes
    ([ext_deriv_hess]): its alternation is a sum over [a] of
    alternations of maps fixed by the transposition of the place of [dx]
    with the place [a], by the symmetry of second partials, and such an
    alternation is its own negative ([FormSums.alt_sum_swap_zero]).

    Original. Sjamaar, *Manifolds and Differential Forms*, revised
    edition (2017), Theorem 3.11, p. 41, for the statement, read in the
    rendered page; Sjamaar proves it through the product rule on the
    [dy_I], which is not used here.

    Contents:
    1. The partials of a pullback
    2. The second partials cancel
    3. [d] commutes with the pullback

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import List FinSets Operations Notations Orders Monoid Ring
  Update CRingTactic.
From Quince.Reals Require Import Axioms.
From Quince.Combinatorics Require Import ListSum FiniteTypes FiniteSum FiniteSumRing
  FinArith.
From Quince.Algebra Require Import Module FreeModule Matrix MatrixRing SymmetricGroup.
From Quince.LinearAlgebra Require Import PermSum.
From Quince.Analysis Require Import Derivatives OpenVec PartialIncrement LineDerivative
  OpenSubsets TaylorPoly.
From Quince.Tensor Require Import Multilinear MultilinearExpand IteratedPartialsOpen Wedge
  WedgeLinear.
From Quince.Differential Require Import Forms FormPartials ExtDeriv Pullback FormSums.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

(** Two [fsum]s over [R] that differ only in the proof that [R] is a
    commutative monoid are equal. *)
Local Ltac fsum_instance :=
  match goal with |- @fsum _ _ _ ?i _ _ _ = @fsum _ _ _ ?j _ _ _ =>
    assert (pij : i = j) by apply path_ishprop; destruct pij end.

(** * 1. The partials of a pullback *)

Section PullbackPartials.

  Context `{Funext} {n m k : nat} (U : fvec (R := R) n -> HProp) (oU : IsOpenVec U)
    (V : fvec (R := R) m -> HProp) (oV : IsOpenVec V) (phi : fvec (R := R) n -> fvec (R := R) m)
    (hphi : MapsInto U V phi) (Pphi : Fin m -> list (Fin n) -> fvec (R := R) n -> R) (w : form m k)
    (Pw : list (Fin m) -> form m k) (hw : IsFormOn V w).

  (** [J], the Jacobian read from the partials of [φ], and [H_j], the
      partials of [u ↦ J · u] along [j]. *)
  Let Jac (x : fvec (R := R) n) : matrix (R := R) m n := fun i j => Pphi i [j] x.

  Let hess (j : Fin n) (x u : fvec (R := R) n) : fvec (R := R) m
    := fun i => sum_fin n (fun c => Pphi i [j, c] x * u c).

  (** The partial of [φ* w] along [j] at [y] exists: it is the chain
      rule's sum plus the sum over the places with [H_j] in place [a]. *)
  Lemma rpartial_pullback_at `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (hPw : IsFormPartialsOn V 1 w Pw) (y : fvec (R := R) n) (uy : U y) (j : Fin n)
    (v : Fin k -> fvec (R := R) n)
    : rpartial (fun z => pullback phi Jac w z v) y j
        (sum_fin m (fun l => Pphi l [j] y * pullback phi Jac (Pw [l]) y v)
         + sum_fin k (fun a => w (phi y)
                                 (update (fun b => matrix_apply (Jac y) (v b)) a (hess j y (v a))))).
  Proof.
    pose (eb := fun g : Fin k -> Fin m => fun a : Fin k => fbasis m (g a)).
    pose (E := fun z => fsum (fun g : Fin k -> Fin m =>
                 prod_fin k (fun a => matrix_apply (Jac z) (v a) (g a)) * w (phi z) (eb g))).
    assert (hE : forall z, U z -> pullback phi Jac w z v = E z).
    { intros z uz. unfold pullback, E.
      refine (multilinear_expand (R := R) (N := R) (w (phi z))
                (IsMultilinear0 := fst (hw (phi z) (hphi z uz))) _ @ _).
      fsum_instance. reflexivity. }
    assert (hDphi : forall x, U x -> forall i c, rpartial (fun z => phi z i) x c (Pphi i [c] x)).
    { intros x ux i c.
      refine (rpartial_eq_on U oU (Pphi i nil) _ x ux c _ (fst (fst (hPphi i))) _).
      exact (snd (fst (hPphi i)) nil _ x ux c). }
    assert (hd2 : forall i c, rpartial (Pphi i [c]) y j (Pphi i [j, c] y))
      by (intros i c; exact (snd (fst (hPphi i)) [c] (leq_refl _) y uy j)).
    assert (hc : forall g, rpartial (fun z => w (phi z) (eb g)) y j
                             (sum_fin m (fun l => Pw [l] (phi y) (eb g) * Jac y l j))).
    { intro g.
      refine (rpartial_compose_on U oU V oV phi (fun p => w p (eb g)) hphi Jac
                (fun p l => Pw [l] p (eb g)) hDphi _ _ _ y uy j).
      - intros x ux i. exact (snd (hPphi i) nil _ x ux).
      - intros p vp l.
        refine (rpartial_eq_on V oV (fun p => Pw nil p (eb g)) _ p vp l _
                  (fst (fst (hPw (eb g)))) _).
        exact (snd (fst (hPw (eb g))) nil _ p vp l).
      - intros p vp. exact (snd (hPw (eb g)) nil _ p vp). }
    assert (e0 : y + scalar 0 (fbasis n j) = y).
    { apply path_forall; intro i. change (y i + 0 * fbasis n j i = y i :> R). cring_paths. }
    assert (hprod : forall (f : Fin k -> fvec n -> R) (d : Fin k -> R),
               (forall a, rpartial (f a) y j (d a))
               -> rpartial (fun z => prod_fin k (fun a => f a z)) y j
                    (sum_fin k (fun a => prod_fin k (update (X := fun _ => R) (fun b => f b y) a (d a))))).
    { intros f d hf.
      pose proof (derivable_pt_lim_prod_fin (fun a t => f a (y + scalar t (fbasis n j))) d 0 hf)
        as hp.
      cbn beta in hp. rewrite e0 in hp. exact hp. }
    assert (hmult : forall (f g : fvec n -> R) l l', rpartial f y j l -> rpartial g y j l'
                    -> rpartial (fun z => f z * g z) y j (l * g y + f y * l')).
    { intros f g l l' hf hg. pose proof (derivable_pt_lim_mult _ _ 0 l l' hf hg) as hp.
      cbn beta in hp. rewrite e0 in hp. exact hp. }
    assert (hJ : forall (g : Fin k -> Fin m) a,
               rpartial (fun z => matrix_apply (Jac z) (v a) (g a)) y j (hess j y (v a) (g a))).
    { intros g a. refine (derivable_pt_lim_sum_fin n (fun c t => _) _ 0 _). intro c.
      pose proof (derivable_pt_lim_mult _ (fun _ => v a c) 0 _ 0 (hd2 (g a) c)
                    (derivable_pt_lim_const _ _)) as hm.
      refine (transport (derivable_pt_lim _ 0) _ hm). cring_paths. }
    assert (dE : rpartial E y j
              (fsum (fun g => sum_fin k (fun a => prod_fin k
                       (update (X := fun _ => R) (fun b => matrix_apply (Jac y) (v b) (g b)) a
                          (hess j y (v a) (g a)))) * w (phi y) (eb g)
                     + prod_fin k (fun a => matrix_apply (Jac y) (v a) (g a))
                       * sum_fin m (fun l => Pw [l] (phi y) (eb g) * Jac y l j)))).
    { refine (derivable_pt_lim_fsum (fun g t => _) _ 0 _). intro g.
      exact (hmult _ _ _ _ (hprod _ _ (hJ g)) (hc g)). }
    refine (rpartial_eq_on U oU E _ y uy j _ (fun z uz => (hE z uz)^) _).
    refine (transport (rpartial E y j) _ dE).
    assert (exW : forall a, w (phi y) (update (fun b => matrix_apply (Jac y) (v b)) a (hess j y (v a)))
              = fsum (fun g => prod_fin k (update (X := fun _ => R)
                                 (fun b => matrix_apply (Jac y) (v b) (g b)) a (hess j y (v a) (g a)))
                               * w (phi y) (eb g))).
    { intro a.
      refine (multilinear_expand (R := R) (N := R) (w (phi y))
                (IsMultilinear0 := fst (hw (phi y) (hphi y uy))) _ @ _).
      fsum_instance. apply fsum_ext. intro g. apply (ap (fun x => x * _)).
      apply prod_fin_ext. intro b. exact (update_eval _ a _ g b). }
    assert (exP : forall l, pullback phi Jac (Pw [l]) y v
              = fsum (fun g => prod_fin k (fun a => matrix_apply (Jac y) (v a) (g a))
                               * Pw [l] (phi y) (eb g))).
    { intro l.
      refine (multilinear_expand (R := R) (N := R) (Pw [l] (phi y))
                (IsMultilinear0 := fst (isformon_partials V oV 1 w Pw hw hPw [l] (leq_refl _)
                                          (phi y) (hphi y uy))) _ @ _).
      fsum_instance. reflexivity. }
    rewrite fsum_plus.
    match goal with |- ?A + ?B = ?C + ?D =>
      assert (eA : A = D); [| assert (eB : B = C); [| rewrite eA, eB; cring_paths]] end.
    - rewrite (sum_fin_ext k _ _ exW), <- !fsum_fin, fsum_swap. apply fsum_ext. intro g.
      rewrite fsum_fin. apply sum_fin_mult_r.
    - rewrite (sum_fin_ext m _ _ (fun l => ap (fun x => Pphi l [j] y * x) (exP l))), <- !fsum_fin.
      rewrite (fsum_ext _ (fun l => fsum (fun g => Pphi l [j] y
                 * (prod_fin k (fun a => matrix_apply (Jac y) (v a) (g a)) * Pw [l] (phi y) (eb g)))))
        by (intro l; apply fsum_mult_l).
      rewrite fsum_swap. apply fsum_ext. intro g.
      rewrite fsum_fin, sum_fin_mult_l. apply sum_fin_ext. intro l.
      change (Jac y l j) with (Pphi l [j] y). cring_paths.
  Qed.

  (** So any partial of [φ* w] along [j] at [y] is that sum. *)
  Lemma rpartial_pullback `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (hPw : IsFormPartialsOn V 1 w Pw) (y : fvec (R := R) n) (uy : U y) (j : Fin n)
    (v : Fin k -> fvec (R := R) n) (q : R)
    (hq : rpartial (fun z => pullback phi Jac w z v) y j q)
    : q = sum_fin m (fun l => Pphi l [j] y * pullback phi Jac (Pw [l]) y v)
          + sum_fin k (fun a => w (phi y)
                                  (update (fun b => matrix_apply (Jac y) (v b)) a (hess j y (v a)))).
  Proof.
    exact (rpartial_unique_on U oU _ _ y uy j q _ (fun _ _ => idpath) hq
             (rpartial_pullback_at hPphi hPw y uy j v)).
  Qed.

  (** * 2. The second partials cancel *)

  (** The terms with second partials of [φ] cancel in [d]. *)
  Lemma ext_deriv_hess `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (y : fvec (R := R) n) (uy : U y)
    : ext_deriv (fun j (_ : fvec (R := R) n) u =>
                   sum_fin k (fun a => w (phi y)
                     (update (fun b => matrix_apply (Jac y) (u b)) a (hess j y (u a))))) y
      = fun _ => 0.
  Proof.
    apply path_forall. intro v.
    set (v' := fun i : Fin (k + 1)%nat => v (transport Fin (nat_add_comm k 1) i)).
    set (e := equiv_fin_add k 1 (inr fin_zero)).
    set (L := fun b : Fin k => equiv_fin_add k 1 (inl b)).
    (** The [a]-th term, read on a family [x] of [k + 1] vectors. *)
    set (G := fun a (x : Fin (k + 1)%nat -> fvec (R := R) n) =>
           sum_fin n (fun j => x e j * w (phi y)
             (update (fun b => matrix_apply (Jac y) (x (L b))) a (hess j y (x (L a)))))).
    transitivity (/ (Rfact 1 * Rfact k) * fsum (fun s : perm (Fin (k + 1)%nat) =>
                    sign_ring s * sum_fin k (fun a => G a (fun i => v' (s i))))).
    { unfold ext_deriv, wedge, wedge_alt. fold v'. rewrite <- sum_fin_mult_l. apply ap.
      rewrite <- fsum_fin, fsum_swap. apply fsum_ext. intro s. rewrite fsum_fin.
      unfold G. rewrite sum_fin_swap, <- sum_fin_mult_l. apply ap. apply sum_fin_ext. intro j.
      rewrite sum_fin_mult_l. apply sum_fin_ext. intro a. reflexivity. }
    rewrite (fsum_ext _ (fun s => sum_fin k (fun a => sign_ring s * G a (fun i => v' (s i)))))
      by (intro s; apply sum_fin_mult_l).
    rewrite (fsum_ext _ (fun s => fsum (fun a : Fin k => sign_ring s * G a (fun i => v' (s i)))))
      by (intro s; exact (fsum_fin _ _)^).
    rewrite fsum_swap, (fsum_ext _ (fun _ => 0)).
    2: { intro a. apply alt_sum_swap_zero with (a := e) (b := L a).
         - intro p. exact (inr_ne_inl _ _ (equiv_inj _ p)).
         - intro x. unfold G. rewrite swap_l, swap_r.
           assert (hW : update (fun b => matrix_apply (Jac y) (x (swap e (L a) (L b)))) a
                        = update (fun b => matrix_apply (Jac y) (x (L b))) a).
           { apply path_forall. intro z. apply path_forall. intro b.
             destruct (dec_paths a b) as [p | np].
             - destruct p. rewrite !update_same. reflexivity.
             - rewrite !update_other by exact np. rewrite swap_other; [reflexivity | |].
               + intro p. exact (inl_ne_inr _ _ (equiv_inj (equiv_fin_add k 1) p)).
               + intro p. exact (np (path_sum_inl _ (equiv_inj (equiv_fin_add k 1) p))^). }
           rewrite hW. clear hW.
           rewrite !(multilinear_update_sum (w (phi y))
                       (IsMultilinear0 := fst (hw (phi y) (hphi y uy)))).
           apply ap. apply ap. apply path_forall. intro i. unfold hess.
           assert (sym : forall j c, Pphi i [j, c] y = Pphi i [c, j] y).
           { intros j c.
             exact (partials_swap_on U oU 2 (fun z => phi z i) (Pphi i) (fst (hPphi i))
                      (snd (hPphi i)) nil j c nil (leq_refl _) y uy). }
           transitivity (sum_fin n (fun j => sum_fin n (fun c =>
                           x (L a) j * Pphi i [c, j] y * x e c))).
           { apply sum_fin_ext. intro j. rewrite sum_fin_mult_l. apply sum_fin_ext. intro c.
             rewrite (sym j c). cring_paths. }
           rewrite sum_fin_swap. apply sum_fin_ext. intro c.
           rewrite sum_fin_mult_l. apply sum_fin_ext. intro j. cring_paths. }
    rewrite fsum_zero. cring_paths.
  Qed.

  (** * 3. [d] commutes with the pullback *)

  (** Sjamaar's Theorem 3.11: [d (φ* w) = φ* (d w)] at each point of [U],
      for any first partials [Q] of [φ* w]. *)
  Theorem pullback_ext_deriv `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (hPw : IsFormPartialsOn V 1 w Pw) (Q : Fin n -> form n k) (y : fvec (R := R) n) (uy : U y)
    (hQ : forall v j, rpartial (fun z => pullback phi Jac w z v) y j (Q j y v))
    : ext_deriv Q y = pullback phi Jac (ext_deriv (fun l => Pw [l])) y.
  Proof.
    set (Q1 := fun (j : Fin n) (_ : fvec (R := R) n) (u : Fin k -> fvec (R := R) n) =>
           sum_fin m (fun l => Pphi l [j] y * pullback phi Jac (Pw [l]) y u)).
    set (Q2 := fun (j : Fin n) (_ : fvec (R := R) n) (u : Fin k -> fvec (R := R) n) =>
           sum_fin k (fun a => w (phi y)
             (update (fun b => matrix_apply (Jac y) (u b)) a (hess j y (u a))))).
    rewrite (ext_deriv_at Q (fun j x u => Q1 j x u + Q2 j x u) y).
    2: { intro j. apply path_forall. intro u. exact (rpartial_pullback hPphi hPw y uy j u _ (hQ u j)). }
    apply path_forall. intro v.
    rewrite ext_deriv_plus, (ext_deriv_hess hPphi y uy). cbv beta.
    transitivity (ext_deriv Q1 y v); [cring_paths |].
    unfold ext_deriv at 1, wedge, Q1.
    rewrite (sum_fin_ext n _ (fun j => sum_fin m (fun l =>
               wedge_alt (dx j y) (fun u => Pphi l [j] y * pullback phi Jac (Pw [l]) y u)
                 (fun i => v (transport Fin (nat_add_comm k 1) i)))))
      by (intro j; apply wedge_alt_sum_r).
    (** [Σⱼ ∂ⱼ φₗ dxⱼ] is [φ* (dyₗ)]. *)
    rewrite sum_fin_swap. apply sum_fin_ext. intro l. rewrite wedge_alt_combine. reflexivity.
  Qed.

  (** The same for a family [P] of partials of [φ* w] on [U]. *)
  Corollary pullback_ext_deriv_on `{lem : ExcludedMiddle} `{ua : Univalence}
      (hPphi : forall i, prod (IsIteratedPartialsOn U 2 (fun y => phi y i) (Pphi i))
                            (PartialsContinuousOn U 2 (Pphi i)))
      (hPw : IsFormPartialsOn V 1 w Pw) (P : list (Fin n) -> form n k)
    (hP : IsFormPartialsOn U 1 (pullback phi Jac w) P) (y : fvec (R := R) n) (uy : U y)
    : ext_deriv (fun j => P [j]) y = pullback phi Jac (ext_deriv (fun l => Pw [l])) y.
  Proof.
    apply (pullback_ext_deriv hPphi hPw); [exact uy |]. intros v j.
    exact (rpartial_eq_on U oU (fun z => P nil z v) _ y uy j _ (fst (fst (hP v)))
             (snd (fst (hP v)) nil _ y uy j)).
  Qed.

End PullbackPartials.
