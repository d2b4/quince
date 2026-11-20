(** Urysohn's lemma for metric spaces. Disjoint closed subsets [A] and
    [B] of a metric space have a continuous [f : X -> [0, 1]] with
    [A = f⁻¹(0)] and [B = f⁻¹(1)] ([urysohn_metric]): [f] is
    [ρ(x, A) / (ρ(x, A) + ρ(x, B))], where [ρ(x, A)] is the distance to
    [A] (Topology/DistSet), zero exactly on [A]. The denominator is
    positive, since a point at distance zero from both would lie in
    both. Badzioch's distance is an infimum over [A], which needs [A]
    inhabited; here an empty subset is at distance [1] from every point
    ([dist_or_one]), still zero exactly on the subset, so one formula
    serves every case, and excluded middle decides which holds.

    Original, following Badzioch, MTH 427/527 Introduction to Topology I
    (lecture notes, University at Buffalo, dated 2018-08-07): the proof
    of Theorem 9.14 (pp. 63-64) and Corollary 9.19 (p. 64).

    Contents:
    1. The distance, or one for an empty subset
    2. The Urysohn function
    3. Urysohn's lemma for metric spaces

    Layer: Topology.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Truncations.Core ExcludedMiddle Types.Universe.
From Quince.Hierarchy Require Import Notations CRingTactic CFieldTactic.
From Quince.Reals Require Import Axioms Derived Order Inequalities Dist.
From Quince.Numbers Require Import Linarith.
From Quince.Topology Require Import Space Compact Metric RealMetric RealSpace RealSpaceMult
  DistSet.

Local Open Scope hierarchy_scope.

Section MetricUrysohn.

  Context `{Funext} {X : Type} (d : X -> X -> R) `{!IsMetric d}.

  #[local] Instance open_X : Open X := open_metric d.
  #[local] Existing Instance open_R.

  (** * 1. The distance, or one for an empty subset *)

  Definition dist_or_one `{lem : ExcludedMiddle} `{ua : Univalence} (A : X -> HProp) : X -> R
    := match LEM (merely {a : X & A a}) _ with
       | inl ne => dist_set d A ne
       | inr _ => fun _ => 1
       end.

  Lemma dist_or_one_nonneg `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (x : X) : 0 ≤ dist_or_one A x.
  Proof.
    unfold dist_or_one. destruct (LEM _ _) as [ne | _].
    - exact (dist_set_nonneg d A ne x).
    - exact (Rlt_le_incl _ _ Rlt_0_1).
  Qed.

  Lemma continuous_dist_or_one `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) : IsContinuous (dist_or_one A).
  Proof.
    unfold dist_or_one. destruct (LEM _ _) as [ne | _].
    - exact (continuous_dist_set d A ne).
    - exact (continuous_const (IsTopology0 := istopology_metric d) (1 : R)).
  Qed.

  Lemma dist_or_one_zero_iff `{lem : ExcludedMiddle} `{ua : Univalence}
      (A : X -> HProp) (cA : closed A) (x : X)
    : dist_or_one A x = 0 <-> A x.
  Proof.
    unfold dist_or_one. destruct (LEM _ _) as [ne | e].
    - exact (dist_set_zero_iff d A ne cA x).
    - split.
      + intro z. elim (Rlt_neq 1 Rlt_0_1 z).
      + intro a. elim (e (tr (x; a))).
  Qed.

  (** * 2. The Urysohn function *)

  Definition urysohn_fun `{lem : ExcludedMiddle} `{ua : Univalence} (A B : X -> HProp) (x : X) : R
    := dist_or_one A x / (dist_or_one A x + dist_or_one B x).

  Section Disjoint.

    Context (A B : X -> HProp) (cA : closed A) (cB : closed B)
      (disj : forall x, A x -> B x -> Empty).

    Local Notation dA := (dist_or_one A).
    Local Notation dB := (dist_or_one B).

    Lemma urysohn_denom_pos `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : 0 < dA x + dB x.
    Proof.
      pose proof (dist_or_one_nonneg A x). pose proof (dist_or_one_nonneg B x).
      destruct (Rle_lt_dec (dA x + dB x) 0) as [le | lt]; [| exact lt].
      assert (za : dA x = 0) by (apply Rle_antisym; linarith).
      assert (zb : dB x = 0) by (apply Rle_antisym; linarith).
      elim (disj x (fst (dist_or_one_zero_iff A cA x) za) (fst (dist_or_one_zero_iff B cB x) zb)).
    Qed.

    Local Lemma denom_ne `{lem : ExcludedMiddle} `{ua : Univalence} (x : X) : dA x + dB x <> 0.
    Proof. exact (Rlt_neq _ (urysohn_denom_pos x)). Qed.

    Lemma continuous_urysohn_fun `{lem : ExcludedMiddle} `{ua : Univalence}
        : IsContinuous (urysohn_fun A B).
    Proof.
      apply (continuous_space_div (H0 := istopology_metric d)).
      - exact (continuous_dist_or_one A).
      - exact (continuous_space_plus (H0 := istopology_metric d) _ _ (continuous_dist_or_one A)
                 (continuous_dist_or_one B)).
      - exact denom_ne.
    Qed.

    (** [f x (dA x + dB x) = dA x], and [(1 - f x) (dA x + dB x) = dB x]. *)
    Local Lemma urysohn_mult `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : urysohn_fun A B x * (dA x + dB x) = dA x.
    Proof. unfold urysohn_fun. cfield_paths. exact (denom_ne x). Qed.

    Local Lemma urysohn_one_minus `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : (1 - urysohn_fun A B x) * (dA x + dB x) = dB x.
    Proof. unfold urysohn_fun. cfield_paths. exact (denom_ne x). Qed.

    Lemma urysohn_fun_bounds `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : (0 ≤ urysohn_fun A B x) * (urysohn_fun A B x ≤ 1).
    Proof.
      pose proof (urysohn_denom_pos x) as p. pose proof (urysohn_mult x) as m.
      pose proof (urysohn_one_minus x) as m'.
      pose proof (dist_or_one_nonneg A x). pose proof (dist_or_one_nonneg B x).
      split.
      - apply (Rmult_le_reg_r _ _ _ p). rewrite m. linarith.
      - assert (h : 0 ≤ 1 - urysohn_fun A B x).
        { apply (Rmult_le_reg_r _ _ _ p). rewrite m'. linarith. }
        linarith.
    Qed.

    Lemma urysohn_fun_zero_iff `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : urysohn_fun A B x = 0 <-> A x.
    Proof.
      refine (iff_compose _ (dist_or_one_zero_iff A cA x)). split.
      - intro z. rewrite <- (urysohn_mult x), z. cring_paths.
      - intro z. unfold urysohn_fun. rewrite z. cring_paths.
    Qed.

    Lemma urysohn_fun_one_iff `{lem : ExcludedMiddle} `{ua : Univalence}
        (x : X) : urysohn_fun A B x = 1 <-> B x.
    Proof.
      refine (iff_compose _ (dist_or_one_zero_iff B cB x)). split.
      - intro z. rewrite <- (urysohn_one_minus x), z. cring_paths.
      - intro z. unfold urysohn_fun. rewrite z.
        pose proof (urysohn_denom_pos x) as p. rewrite z in p. rewrite Rplus_0_r in *.
        cfield_paths. exact (Rlt_neq _ p).
    Qed.

  End Disjoint.

  (** * 3. Urysohn's lemma for metric spaces *)

  (** Badzioch's Corollary 9.19. *)
  Theorem urysohn_metric `{lem : ExcludedMiddle} `{ua : Univalence}
      (A B : X -> HProp) (cA : closed A) (cB : closed B)
    (disj : forall x, A x -> B x -> Empty)
    : {f : X -> R & IsContinuous f * (forall x, (0 ≤ f x) * (f x ≤ 1))
                    * (forall x, f x = 0 <-> A x) * (forall x, f x = 1 <-> B x)}%type.
  Proof.
    exact (urysohn_fun A B; (continuous_urysohn_fun A B cA cB disj,
             urysohn_fun_bounds A B cA cB disj, urysohn_fun_zero_iff A B cA cB disj,
             urysohn_fun_one_iff A B cA cB disj)).
  Defined. (* data: the function is the witness *)

End MetricUrysohn.

(** On [R], the Urysohn function of [{0}] and [{1}] is [|x| / (|x| + |x - 1|)]. *)
Example urysohn_fun_R `{lem : ExcludedMiddle} `{ua : Univalence} `{Funext} (x : R)
  : urysohn_fun Rdist (fun y => Build_HProp (y = 0)) (fun y => Build_HProp (y = 1)) x
    = Rdist x 0 / (Rdist x 0 + Rdist x 1).
Proof.
  unfold urysohn_fun, dist_or_one. destruct (LEM _ _) as [n0 | e0]; [| elim (e0 (tr (0; idpath)))].
  destruct (LEM _ _) as [n1 | e1]; [| elim (e1 (tr (1; idpath)))].
  rewrite (dist_set_point Rdist _ 0 (fun y => (idmap, idmap)) n0 x),
    (dist_set_point Rdist _ 1 (fun y => (idmap, idmap)) n1 x).
  reflexivity.
Qed.
