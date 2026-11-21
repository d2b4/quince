(** Systems of ordinary equations, [u_j' = f_j (z, u)], [u_j (0) = e_j] (docs/hints/28-pde.md,
    The Cauchy–Kowalevski theorem by majorants, sub-node (e)): the Cauchy–Kowalevski theorem
    of [CauchyKowalevskiGeneral] with no spatial variable, [n' = 0]. For a bijective slot map
    [σ] onto the slots [z] and [u_1, …, u_m], right sides [f_j] given by their coefficients at
    [(0, e)], with [|(f_j)_β| r^|β| ≤ M], there is [ε > 0] and a solution on [|z| < ε] with
    [u_j (0) = e_j], [u_j' (z) = f_j (z, u (z) − e)], and [u_j − e_j] the sum of the formal
    solution, a power series in [z] ([cauchy_kowalevski_ode]); and a solution on some
    [|z| < t] whose [u_j − e_j] is the sum of a family bounded at [t] has the formal solution's
    coefficients ([cauchy_kowalevski_ode_unique]).

    Written here, following T. Gantumur, MATH 580 Lecture Notes 2: The Cauchy–Kovalevskaya
    theorem (McGill, 2011), Theorem 15, p. 8. Differences: real variables in place of complex
    ones; [f_j] is a family of coefficients at [(0, e)], with [|(f_j)_β| r^|β| ≤ M], in place of
    a function analytic at [0] (the hint's reading of the hypothesis: [f_j] is expanded at
    [(0, e)], and [u − e] is the unknown); a power series in [z] is a family over one index;
    the radius [ε] is shown to exist, not computed; and uniqueness is among solutions that are
    sums of families bounded at some radius, as in both sources "analytic at 0".

    Layer: PDE.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics.
From HoTT Require Import Types.
From HoTT Require Import ExcludedMiddle.
From Quince.Hierarchy Require Import Notations.
From Quince.Hierarchy Require Import FinSets.
From Quince.Hierarchy Require Import CRingTactic.
From Quince.Algebra Require Import FreeModule.
From Quince.Reals Require Import Axioms.
From Quince.Reals Require Import Derived.
From Quince.Reals Require Import Abs.
From Quince.Reals Require Import Pow.
From Quince.Combinatorics Require Import ListSum.
From Quince.Analysis Require Import Derivatives.
From Quince.Analysis Require Import ChainRule.
From Quince.Analysis Require Import PartialIncrement.
From Quince.Analysis Require Import MultiIndex.
From Quince.Analysis Require Import MultiPowerSeries.
From Quince.PDE Require Import CauchyKowalevskiFormal.
From Quince.PDE Require Import CauchyKowalevskiZero.
From Quince.PDE Require Import CauchyKowalevskiUnique.
From Quince.PDE Require Import CauchyKowalevskiGeneral.
Local Open Scope hierarchy_scope.

(** * 1. One variable as [Fin 1] *)

(** The line through [(z)] in the direction of the only coordinate. *)
Lemma ck_ode_line `{ua : Univalence} (z t : R)
  : (fun _ : Fin 1 => z) + Module.scalar t (fbasis 1 (inr tt)) = (fun _ : Fin 1 => z + t).
Proof.
  apply path_forall. intros [[] | []].
  change (z + t * kronecker 1 (inr tt) (inr tt) = z + t). rewrite kronecker_refl. cring_paths.
Qed.

Lemma ck_ode_D `{lem : ExcludedMiddle} `{ua : Univalence} (x : Fin 1 -> R)
  : sum_fin 1 (fun i => Rabs (x i)) = Rabs (x (inr tt)).
Proof. cbn. cring_paths. Qed.

Lemma ck_ode_const `{Funext} (x : Fin 1 -> R) : (fun _ : Fin 1 => x (inr tt)) = x.
Proof. apply path_forall. intros [[] | []]. reflexivity. Qed.

Lemma ck_ode_line_fun `{ua : Univalence} (g : R -> R) (z : R)
  : (fun t => g (((fun _ : Fin 1 => z) + Module.scalar t (fbasis 1 (inr tt))) (inr tt)))
    = (fun t => g (z + t)).
Proof. apply path_forall. intros t. rewrite ck_ode_line. reflexivity. Qed.

(** A partial derivative in one variable is a derivative. *)
Lemma ck_ode_of_rpartial `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R) (z l : R)
  (h : rpartial (fun x : Fin 1 -> R => g (x (inr tt))) (fun _ => z) (inr tt) l)
  : derivable_pt_lim g z l.
Proof.
  apply derivable_unshift. unfold rpartial in h. rewrite ck_ode_line_fun in h. exact h.
Qed.

Lemma ck_ode_rpartial_of `{lem : ExcludedMiddle} `{ua : Univalence} (g : R -> R)
  (x : Fin 1 -> R) (i : Fin 1) (l : R) (h : derivable_pt_lim g (x (inr tt)) l)
  : rpartial (fun x : Fin 1 -> R => g (x (inr tt))) x i l.
Proof.
  destruct i as [[] | []]. rewrite <- (ck_ode_const x). unfold rpartial. rewrite ck_ode_line_fun.
  refine (derivable_pt_lim_shift g _ 0 l _). rewrite Rplus_0_r. exact h.
Qed.

(** * 2. The theorem *)

Section Ode.
  Context `{lem : ExcludedMiddle} `{ua : Univalence} {m N : nat}
    (σ : Fin N <~> ck_slot 0 m) (M r : R) (hM : 0 < M) (hr : 0 < r)
    (f : Fin m -> (Fin N -> nat) -> R)
    (hfM : forall j β, Rabs (f j β) * pow r (mdeg β) ≤ M) (e : Fin m -> R).

  (** The arguments of [f_j]: [z] at the slot [z], [w_k] at the slot [u_k]; there are no
      slots [p]. *)
  Local Notation arg z w
    := (fun t => ck_arg (fun _ : Fin 1 => z) w (fun l _ => Empty_rec l) (σ t)).

  (** Theorem 15, existence: on [|z| < ε], [u_j − e_j] is the sum of the formal solution,
      [u_j (0) = e_j], and [u_j' (z)] is the sum of [f_j] at [(z, u (z) − e)]. *)
  Theorem cauchy_kowalevski_ode
    : {ε : R & ((0 < ε) * {u : Fin m -> R -> R &
       ((forall j z, Rabs z < ε -> mps_sum (ck_coef σ f j) (fun _ => z) (u j z - e j))
        * (forall j, u j 0 = e j)
        * (forall j z, Rabs z < ε -> {l : R & (derivable_pt_lim (u j) z l
             * mps_sum (f j) (arg z (fun k => u k z - e k)) l)%type}))%type})%type}.
  Proof.
    destruct (cauchy_kowalevski σ M r hM hr f hfM) as [ε [hε [uf [pf [[[hs hp] he] hd]]]]].
    exists ε. split; [exact hε|]. exists (fun j z => uf j (fun _ => z) + e j).
    refine (_, _, _).
    - intros j z hz.
      assert (q : uf j (fun _ => z) + e j - e j = uf j (fun _ => z)) by cring_paths.
      rewrite q. refine (hs j _ _). rewrite ck_ode_D. exact hz.
    - intros j.
      assert (h0 : sum_fin 1 (fun i => Rabs ((fun _ : Fin 1 => 0) i)) < ε)
        by (rewrite ck_ode_D, Rabs_R0; exact hε).
      rewrite (hd j (fun _ => 0) h0 idpath). cring_paths.
    - intros j z hz.
      assert (hx : sum_fin 1 (fun i => Rabs ((fun _ : Fin 1 => z) i)) < ε)
        by (rewrite ck_ode_D; exact hz).
      exists (pf j (inr tt) (fun _ => z)). split.
      + assert (hg : (fun x : Fin 1 -> R => uf j (fun _ => x (inr tt))) = uf j)
          by (apply path_forall; intros x; rewrite ck_ode_const; reflexivity).
        pose proof (hp j (inr tt) _ hx) as h. rewrite <- hg in h.
        pose proof (derivable_pt_lim_plus _ _ _ _ _
                      (ck_ode_of_rpartial (fun w => uf j (fun _ => w)) z _ h)
                      (derivable_pt_lim_const (e j) z)) as h2.
        rewrite Rplus_0_r in h2. exact h2.
      + assert (hpt : arg z (fun k => uf k (fun _ => z) + e k - e k)
                = (fun t => ck_arg (fun _ : Fin 1 => z) (fun k => uf k (fun _ => z))
                              (fun l k => pf k (inl l) (fun _ => z)) (σ t))).
        { apply path_forall. intros t.
          destruct (σ t) as [l | k | l k]; [reflexivity | cbn; cring_paths | destruct l]. }
        rewrite hpt. exact (he j _ hx).
  Qed.

  (** Theorem 15, uniqueness: a solution on [|z| < t] whose [u_j − e_j] is the sum of a
      family [b_j] with [|(b_j)_α| t^|α| ≤ C] has [b_j] the formal solution. *)
  Theorem cauchy_kowalevski_ode_unique (b : Fin m -> (Fin 1 -> nat) -> R) (C t : R)
    (ht : 0 < t) (hbC : forall j α, Rabs (b j α) * pow t (mdeg α) ≤ C)
    (u du : Fin m -> R -> R)
    (hu : forall j z, Rabs z < t -> mps_sum (b j) (fun _ => z) (u j z - e j))
    (hdu : forall j z, Rabs z < t -> derivable_pt_lim (u j) z (du j z))
    (heq : forall j z, Rabs z < t -> mps_sum (f j) (arg z (fun k => u k z - e k)) (du j z))
    (h0 : forall j, u j 0 = e j)
    (j : Fin m) (α : Fin 1 -> nat)
    : b j α = ck_coef σ f j α.
  Proof.
    refine (cauchy_kowalevski_unique σ f M r hr hfM b C t ht hbC
              (fun j x => u j (x (inr tt)) - e j) (fun j _ x => du j (x (inr tt))) _ _ _ _ j α).
    - intros j' x hx. rewrite ck_ode_D in hx. pose proof (hu j' _ hx) as h.
      rewrite (ck_ode_const x) in h. exact h.
    - intros j' i x hx. rewrite ck_ode_D in hx.
      refine (ck_ode_rpartial_of (fun w => u j' w - e j') x i _ _).
      pose proof (derivable_pt_lim_minus _ _ _ _ _ (hdu j' _ hx)
                    (derivable_pt_lim_const (e j') (x (inr tt)))) as h.
      assert (q : du j' (x (inr tt)) - 0 = du j' (x (inr tt))) by cring_paths.
      rewrite q in h. exact h.
    - intros j' x hx. rewrite ck_ode_D in hx.
      assert (hpt : (fun k => ck_arg x (fun k => u k (x (inr tt)) - e k)
                                (fun l k => du k (x (inr tt))) (σ k))
                    = arg (x (inr tt)) (fun k => u k (x (inr tt)) - e k)).
      { apply path_forall. intros k.
        destruct (σ k) as [[[] | []] | k' | l k']; [reflexivity | reflexivity | destruct l]. }
      rewrite hpt. exact (heq j' _ hx).
    - intros j' x hx h. rewrite h, h0. cring_paths.
  Qed.

End Ode.
