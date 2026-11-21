(** The finite extensions behind the Hahn–Banach theorem for any real
    normed space: a linear functional on a subspace [U], dominated there
    by [c · ‖·‖], extends to [U] plus the span of any finite list of
    vectors with the same bound, and the sets of such extensions form a
    family no finite meet of which is empty.

    [span_list U l] is [U + span l], built one line at a time, and
    [extend_list] extends the functional to it by finitely many
    one-line steps, so no choice is made. [extension_set l] is the set
    of maps [V -> R] linear and dominated on [span_list U l] that agree
    with the functional on [U]; a map in [extension_set (l₁ ++ ⋯ ++ lₖ)]
    lies in every [extension_set lᵢ], so the meet of finitely many is
    inhabited ([extension_set_meet]).

    Written here. Axler, *Measure, Integration & Real Analysis* (2020),
    proves the Hahn–Banach Theorem 6.69, p. 179, by Zorn's lemma over
    the Extension Lemma 6.63, p. 178; this file proves no part of 6.69
    itself, only the finite stage, finitely many applications of 6.63.
    The bound is any [c ≥ 0] in place of Axler's [‖ψ‖], and the
    functional on [U] is a map on the whole space, linear and bounded
    on [U].

    Contents:
    1. The subspaces along a list
    2. The extensions along a list
    3. The family of extension sets
    4. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle.
From Quince.Hierarchy Require Import Operations Notations List Subsets LatticeHom.
From Quince.Reals Require Import Axioms.
From Quince.Algebra Require Import Module Submodule.
From Quince.Functional Require Import Normed HahnBanachStep.

Local Open Scope hierarchy_scope.
Local Open Scope list_scope.

Section Finite.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c).

  (** * 1. The subspaces along a list *)

  (** [U + span l]. *)
  Fixpoint span_list (U : V -> Type) (l : list V) : V -> Type
    := match l with
       | nil => U
       | h :: m => add_line (span_list U m) h
       end.

  Global Instance issubmodule_span_list (U : V -> Type) `{!IsSubmodule (R := R) U}
    (l : list V) : IsSubmodule (R := R) (span_list U l).
  Proof.
    induction l as [|h m IH]; [exact _ | exact (issubmodule_add_line _ h)].
  Defined. (* computes: at [nil] it is [U]'s instance, which [extend_list_one] reads *)

  Lemma add_line_mono (A B : V -> Type) (sub : forall v, A v -> B v) (h v : V)
    (p : add_line A h v) : add_line B h v.
  Proof.
    revert p. apply Trunc_functor. intros [u [a [hu e]]]. exact (u; a; (sub u hu, e)).
  Qed.

  Lemma span_list_base (U : V -> Type) (l : list V) (v : V) (hv : U v) : span_list U l v.
  Proof.
    induction l as [|h m IH]; [exact hv | exact (add_line_incl _ _ _ IH)].
  Qed.

  Lemma span_list_app_l (U : V -> Type) (l m : list V) (v : V) (hv : span_list U l v)
    : span_list U (l ++ m) v.
  Proof.
    revert v hv. induction l as [|h l IH]; intros v hv.
    - exact (span_list_base U m v hv).
    - exact (add_line_mono _ _ IH h v hv).
  Qed.

  Lemma span_list_app_r (U : V -> Type) (l m : list V) (v : V) (hv : span_list U m v)
    : span_list U (l ++ m) v.
  Proof.
    induction l as [|h l IH]; [exact hv | exact (add_line_incl _ _ _ IH)].
  Qed.

  (** * 2. The extensions along a list *)

  Context (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on nrm c U phi).

  (** The extension to [span_list U l], with its linearity and bound,
      which the next step consumes. *)
  Fixpoint extend_list_data (l : list V)
    : {phi' : V -> R & prod (linear_on (span_list U l) phi')
                         (dominated_on nrm c (span_list U l) phi')}
    := match l with
       | nil => (phi; (lp, dp))
       | h :: m =>
           let p := extend_list_data m in
           (extend_line nrm c hc (span_list U m) p.1 (fst p.2) (snd p.2) h;
            (extend_line_linear nrm c hc (span_list U m) p.1 (fst p.2) (snd p.2) h,
             extend_line_dominated nrm c hc (span_list U m) p.1 (fst p.2) (snd p.2) h))
       end.

  Definition extend_list (l : list V) : V -> R := (extend_list_data l).1.

  Theorem extend_list_on (l : list V) (u : V) (hu : U u) : extend_list l u = phi u.
  Proof.
    induction l as [|h m IH]; [reflexivity |].
    exact (extend_line_on nrm c hc (span_list U m) _ _ _ h u (span_list_base U m u hu) @ IH).
  Qed.

  (** * 3. The family of extension sets *)

  Definition extension_set (l : list V) : (V -> R) -> HProp
    := fun phi' => Build_HProp (merely (prod (prod (linear_on (span_list U l) phi')
         (dominated_on nrm c (span_list U l) phi')) (forall u, U u -> phi' u = phi u))).

  Lemma extension_set_extend_list (l : list V) : extension_set l (extend_list l).
  Proof.
    exact (tr ((fst (extend_list_data l).2, snd (extend_list_data l).2), extend_list_on l)).
  Qed.

  Lemma extension_set_inhabited (l : list V) : {phi' : V -> R & extension_set l phi'}.
  Proof.
    exact (extend_list l; extension_set_extend_list l).
  Defined. (* data: the extension itself *)

  (** An extension to a larger subspace restricts to a smaller one. *)
  Lemma extension_set_restrict (l m : list V)
    (sub : forall v, span_list U l v -> span_list U m v) (phi' : V -> R)
    (p : extension_set m phi') : extension_set l phi'.
  Proof.
    revert p. apply Trunc_functor. intros [[lp' dp'] e]. refine ((_, _), e).
    - intros a b v w hv hw. exact (lp' a b v w (sub v hv) (sub w hw)).
    - intros v hv. exact (dp' v (sub v hv)).
  Qed.

  (** A map in [extension_set m], where [m] contains the concatenation of
      [ls], lies in the meet of the [extension_set l] for [l] in [ls]. *)
  Lemma list_meet_extension_set (ls : list (list V)) (m : list V)
    (sub : forall v, span_list U (fold_right app nil ls) v -> span_list U m v)
    (phi' : V -> R) (p : extension_set m phi')
    : list_meet extension_set ls phi'.
  Proof.
    induction ls as [|l ls IH]; [exact tt |].
    refine (extension_set_restrict l m _ phi' p, IH _).
    - intros v hv. exact (sub v (span_list_app_l U l _ v hv)).
    - intros v hv. exact (sub v (span_list_app_r U l _ v hv)).
  Qed.

  Theorem extension_set_meet (ls : list (list V)) : list_meet extension_set ls <> ⊥.
  Proof.
    intros e. set (m := fold_right app nil ls).
    pose proof (list_meet_extension_set ls m (fun v hv => hv) (extend_list m)
                  (extension_set_extend_list m)) as q.
    exact (transport (fun S : (V -> R) -> HProp => S (extend_list m)) e q).
  Qed.

End Finite.

(** * 4. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c) (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on nrm c U phi).

  (** The subspaces and extensions along the empty list and a
      one-vector list, by computation. *)
  Example span_list_nil : span_list U nil = U := idpath.

  Example span_list_one (h : V) : span_list U (h :: nil) = add_line U h := idpath.

  Example extend_list_nil : extend_list nrm c hc U phi lp dp nil = phi := idpath.

  Example extend_list_one (h : V)
    : extend_list nrm c hc U phi lp dp (h :: nil) = extend_line nrm c hc U phi lp dp h
    := idpath.

  (** The functional itself is in [extension_set nil]. *)
  Example extension_set_nil : extension_set nrm c U phi nil phi
    := tr ((lp, dp), fun _ _ => idpath).

  (** The witness of [extension_set_inhabited] is [extend_list]. *)
  Example extension_set_inhabited_map (l : list V)
    : (extension_set_inhabited nrm c hc U phi lp dp l).1 = extend_list nrm c hc U phi lp dp l
    := idpath.

End Examples.
