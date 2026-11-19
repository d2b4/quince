(** The fundamental theorem along a path: if [F' = f] at each point of a
    piecewise C¹ path from [g a] to [g b], then the integral of [f] along it
    is [F (g b) - F (g a)], and [0] on a closed path. The modulus of an
    integral along a path is at most a bound of [|f|] on it times its length.

    Original. M. Beck, G. Marchesi, D. Pixton and L. Sabalka, A First Course
    in Complex Analysis, edition 1.6 (August 2025), Proposition 4.1.8 (d)
    (p. 63), Theorem 4.2.5 and Corollary 4.2.7 (p. 65), read in the authors'
    PDF on the rendered pages. The book takes [F] an antiderivative of [f] on
    a region; here [F] need only be differentiable at the path's points, and
    [f] continuous at them. The length is a relation, [path_length], as the
    integral is, and the book's maximum of [|f|] is any bound [M].

    Contents:
    1. The fundamental theorem for [R -> C]
    2. Along a piece, and along a piecewise C¹ path
    3. Closed paths
    4. The length, and the bound

    Layer: Complex/ (above Analysis/).

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import List Operations Notations Monoid Ring
  Field CRingTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Abs.
From Quince.Analysis Require Import Sequences Integral IntegralLinear IntegralAdditive FTC Complex
  ComplexModulus.
From Quince.Complex Require Import CLimit CDerivative CIntegral CPath CPathIntegral.
Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Primitive.

  (** * 1. The fundamental theorem for [R -> C] *)

  Theorem C_has_integral_FTC `{lem : ExcludedMiddle} `{ua : Univalence}
    (G G' : R -> C) (a b : R) (pr : C_integrable G' a b)
    (hd : forall t, a ≤ t -> t ≤ b -> path_deriv G t (G' t))
    : C_has_integral G' a b (G b - G a).
  Proof.
    exists pr. apply path_C.
    - exact (FTC_Riemann (fun s => Re (G s)) (fun s => Re (G' s)) a b (fst pr)
               (fun x x1 x2 => fst (hd x x1 x2))).
    - exact (FTC_Riemann (fun s => Im (G s)) (fun s => Im (G' s)) a b (snd pr)
               (fun x x1 x2 => snd (hd x x1 x2))).
  Qed.

  (** * 2. Along a piece, and along a piecewise C¹ path *)

  Lemma piece_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : C -> C) (g g' : R -> C) (a b : R) (hg : IsC1Piece g g' a b)
    (hF : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim F (g t) (f (g t)))
    (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : has_path_integral f g g' a b (F (g b) - F (g a)).
  Proof.
    pose proof (piece_integrable f g g' a b hg hf) as pr.
    exists pr. destruct hg as [hab Ext].
    refine (Trunc_rec _ Ext). intros [h [h' [[c1 e] e']]].
    assert (hF' : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim F (h t) (f (h t))).
    { intros t t1 t2. rewrite <- (e t t1 t2). exact (hF t t1 t2). }
    assert (hf' : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (h t)).
    { intros t t1 t2. rewrite <- (e t t1 t2). exact (hf t t1 t2). }
    pose proof (C_continuous_integrable _ a b hab (path_integrand_continuous f h h' a b c1 hf'))
      as ph.
    pose proof (C_has_integral_FTC (fun s => F (h s)) (fun t => f (h t) * h' t) a b ph
                  (fun t t1 t2 => path_deriv_comp F _ h t _ (fst c1 t t1 t2) (hF' t t1 t2))) as I.
    cbn beta in I.
    rewrite <- (e b hab (Rle_refl b)), <- (e a (Rle_refl a) hab) in I.
    refine (C_has_integral_unique _ a b _ _ (pr; idpath)
              (C_has_integral_agree_open _ _ a b _ hab (fun t t1 t2 => _) I)).
    rewrite (e t (Rlt_le_incl _ _ t1) (Rlt_le_incl _ _ t2)), (e' t t1 t2). reflexivity.
  Qed.

  Theorem path_integral_primitive `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : C -> C) (g g' : R -> C) (a b : R) (ts : list R)
    (hg : IsPiecewiseC1 g g' a ts b)
    (hF : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim F (g t) (f (g t)))
    (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : has_path_integral f g g' a b (F (g b) - F (g a)).
  Proof.
    revert a hg hF hf. induction ts as [|c ts IH]; intros a hg hF hf.
    - exact (piece_primitive F f g g' a b hg hF hf).
    - destruct hg as [h1 h2].
      pose proof (fst h1) as ac. pose proof (IsPiecewiseC1_le g g' ts c b h2) as cb.
      pose proof (piece_primitive F f g g' a c h1
                    (fun t t1 t2 => hF t t1 (Rle_trans _ _ _ t2 cb))
                    (fun t t1 t2 => hf t t1 (Rle_trans _ _ _ t2 cb))) as P.
      pose proof (IH c h2 (fun t t1 t2 => hF t (Rle_trans _ _ _ ac t1) t2)
                    (fun t t1 t2 => hf t (Rle_trans _ _ _ ac t1) t2)) as Q.
      pose proof (path_integral_concat _ _ _ a c b _ _ P Q) as R0.
      assert (e : F (g c) - F (g a) + (F (g b) - F (g c)) = F (g b) - F (g a)) by cring_paths.
      rewrite e in R0. exact R0.
  Qed.

  (** * 3. Closed paths *)

  Corollary path_integral_primitive_closed `{lem : ExcludedMiddle} `{ua : Univalence}
    (F f : C -> C) (g g' : R -> C) (a b : R) (ts : list R)
    (hg : IsPiecewiseC1 g g' a ts b) (hcl : g b = g a)
    (hF : forall t, a ≤ t -> t ≤ b -> C_derivable_pt_lim F (g t) (f (g t)))
    (hf : forall t, a ≤ t -> t ≤ b -> C_continuous_at f (g t))
    : has_path_integral f g g' a b 0.
  Proof.
    pose proof (path_integral_primitive F f g g' a b ts hg hF hf) as P.
    assert (e : F (g b) - F (g a) = 0).
    { rewrite hcl. cring_paths. }
    rewrite e in P. exact P.
  Qed.
End Primitive.

(** * 4. The length, and the bound *)

(** The length of a path with derivative [g'], as a relation. *)
Definition path_length `{lem : ExcludedMiddle} `{ua : Univalence} (g' : R -> C) (a b L : R) : Type
  := {pr : Riemann_integrable (fun t => Cmod (g' t)) a b & RiemannInt _ a b pr = L}.

Example path_length_one `{lem : ExcludedMiddle} `{ua : Univalence}
  (a b : R) (hab : a ≤ b) : path_length (fun _ => 1) a b (b - a).
Proof.
  assert (e : Cmod 1 = 1).
  { pose proof (Cmod_C_of_R 1) as E. refine (E @ Rabs_right _ _). apply Rlt_le_incl, Rlt_0_1. }
  unshelve eexists.
  - exact (Riemann_integrable_const _ a b hab).
  - refine (RiemannInt_const _ a b _ @ _). rewrite e. cring_paths.
Qed.

Theorem path_integral_bound `{lem : ExcludedMiddle} `{ua : Univalence}
  (f : C -> C) (g g' : R -> C) (a b M L : R) (I : C) (hab : a ≤ b)
  (h : has_path_integral f g g' a b I) (hL : path_length g' a b L)
  (hM : forall t, a ≤ t -> t ≤ b -> Cmod (f (g t)) ≤ M)
  : Cmod I ≤ M * L.
Proof.
  destruct hL as [pr eL].
  pose proof (Riemann_integrable_scal M _ a b pr) as pw.
  refine (Rle_rewrite_r _ (C_has_integral_mod_le _ a b I h _ pw hab (fun t t1 t2 => _))).
  - rewrite (RiemannInt_scal M _ a b pr pw), eL. reflexivity.
  - rewrite Cmod_mult. exact (Rmult_le_compat_r _ _ _ (Cmod_nonneg _) (hM t t1 t2)).
Qed.
