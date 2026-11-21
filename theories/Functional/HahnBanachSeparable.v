(** The Hahn–Banach theorem for separable real normed spaces, without a
    choice principle: a linear functional on a subspace [U], dominated
    there by [c · ‖·‖], extends to a linear functional on the whole
    space with the same bound.

    Along a dense sequence [s], [span_seq U s n] is
    [U + span(s₀, …, s_{n−1})], and [extend_seq] extends the functional
    to it one line at a time; each step is determined,
    so the sequence of extensions is a definition, not a choice, and
    later extensions agree with earlier ones ([extend_seq_agree]). On the
    union [span_union], which is dense, they define one functional
    ([extend_union]), and the McShane formula extends it to the whole
    space ([hahn_banach_seq]). The separability witness is only merely
    given, and the theorem's conclusion is truncated accordingly
    ([hahn_banach_separable]).

    Written here, following Axler, *Measure, Integration & Real
    Analysis* (2020), 6.69 (Hahn–Banach Theorem), p. 179, for the
    statement, and exercise 6D.17, p. 183, which asks for the separable
    case without results that depend on the Axiom of Choice. This is
    the special case of 6.69 for real scalars and separable spaces;
    Axler also treats complex scalars. The bound is any [c ≥ 0] in
    place of Axler's [‖ψ‖], so the extension's norm is at most [c], and
    the functional on [U] is a map on the whole space, linear and
    bounded on [U]. The proofs take [ExcludedMiddle] and [Univalence],
    and no choice principle.

    Contents:
    1. The subspaces along a sequence
    2. The extensions along a sequence
    3. The functional on the union
    4. The theorem
    5. Examples

    Layer: Functional.

    Provenance: original.

    License: MIT (this repository's LICENSE). Written here. *)

From HoTT Require Import Basics Types Truncations.Core ExcludedMiddle Spaces.Nat.Core.
From Quince.Hierarchy Require Import Operations Notations Monoid.
From Quince.Reals Require Import Axioms Abs.
From Quince.Algebra Require Import Module Subgroup Submodule ModuleHom.
From Quince.Topology Require Import Dense.
From Quince.Functional Require Import Normed HahnBanachStep McShane.

Local Open Scope hierarchy_scope.

Section Sequence.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c).

  (** * 1. The subspaces along a sequence *)

  (** [U + span(s₀, …, s_{n−1})]. *)
  Fixpoint span_seq (U : V -> Type) (s : nat -> V) (n : nat) : V -> Type
    := match n with
       | O => U
       | S m => add_line (span_seq U s m) (s m)
       end.

  Global Instance issubmodule_span_seq (U : V -> Type) `{!IsSubmodule (R := R) U}
    (s : nat -> V) (n : nat) : IsSubmodule (R := R) (span_seq U s n).
  Proof.
    induction n as [|n IH]; [exact _ | exact (issubmodule_add_line _ (s n))].
  Defined. (* computes: at [n = 0] it is [U]'s instance, which [extend_seq_one] reads *)

  Lemma span_seq_plus (U : V -> Type) (s : nat -> V) (m k : nat) (v : V)
    (hv : span_seq U s m v) : span_seq U s (k + m)%nat v.
  Proof.
    induction k as [|k IH]; [exact hv | exact (add_line_incl _ _ _ IH)].
  Qed.

  (** [sₙ] lies in [span_seq U s (n + 1)]. *)
  Lemma span_seq_term (U : V -> Type) `{!IsSubmodule (R := R) U} (s : nat -> V) (n : nat)
    : span_seq U s (S n) (s n).
  Proof.
    exact (tr (0; 1; (subgroup_unit _, (monoid_unit_l _)^ @ ap (plus 0) (scalar_one _)^))).
  Qed.

  (** * 2. The extensions along a sequence *)

  Context (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on nrm c U phi) (s : nat -> V).

  (** The extension to [span_seq U s n], with its linearity and bound,
      which the next step consumes. *)
  Fixpoint extend_seq_data (n : nat)
    : {phi' : V -> R & prod (linear_on (span_seq U s n) phi')
                         (dominated_on nrm c (span_seq U s n) phi')}
    := match n with
       | O => (phi; (lp, dp))
       | S m =>
           let p := extend_seq_data m in
           (extend_line nrm c hc (span_seq U s m) p.1 (fst p.2) (snd p.2) (s m);
            (extend_line_linear nrm c hc (span_seq U s m) p.1 (fst p.2) (snd p.2) (s m),
             extend_line_dominated nrm c hc (span_seq U s m) p.1 (fst p.2) (snd p.2) (s m)))
       end.

  Definition extend_seq (n : nat) : V -> R := (extend_seq_data n).1.

  Lemma extend_seq_succ (n : nat) (v : V) (hv : span_seq U s n v)
    : extend_seq (S n) v = extend_seq n v.
  Proof.
    exact (extend_line_on nrm c hc (span_seq U s n) _ _ _ (s n) v hv).
  Qed.

  Theorem extend_seq_agree (m k : nat) (v : V) (hv : span_seq U s m v)
    : extend_seq (k + m)%nat v = extend_seq m v.
  Proof.
    induction k as [|k IH]; [reflexivity |].
    exact (extend_seq_succ (k + m)%nat v (span_seq_plus U s m k v hv) @ IH).
  Qed.

  Lemma extend_seq_agree2 (m n : nat) (v : V) (hm : span_seq U s m v) (hn : span_seq U s n v)
    : extend_seq m v = extend_seq n v.
  Proof.
    refine ((extend_seq_agree m n v hm)^ @ _ @ extend_seq_agree n m v hn).
    exact (ap (fun k => extend_seq k v) (nat_add_comm n m)).
  Qed.

  (** * 3. The functional on the union *)

  Definition span_union (v : V) : Type := merely {n : nat & span_seq U s n v}.

  (** Two members of the union lie in one [span_seq U s (n + m)]. *)
  Lemma span_union_common (v w : V) (m n : nat) (hv : span_seq U s m v) (hw : span_seq U s n w)
    : prod (span_seq U s (n + m)%nat v) (span_seq U s (n + m)%nat w).
  Proof.
    refine (span_seq_plus U s m n v hv, _).
    exact (transport (fun k => span_seq U s k w) (nat_add_comm m n) (span_seq_plus U s n m w hw)).
  Qed.

  Global Instance issubmodule_span_union : IsSubmodule (R := R) span_union.
  Proof.
    apply issubmodule_criterion; [exact _ | exact (tr (0%nat; subgroup_unit U)) | |].
    - intros v w pv pw. strip_truncations. destruct pv as [m hv], pw as [n hw].
      destruct (span_union_common v w m n hv hw) as [hv' hw'].
      exact (tr ((n + m)%nat; subgroup_op _ v w hv' hw')).
    - intros r v pv. strip_truncations. destruct pv as [n hv].
      exact (tr (n; submodule_scalar _ r v hv)).
  Qed.

  (** The value at a member of the union, the same along every [n] that
      reaches it, so it can be read off the mere index. *)
  Definition union_value_type (v : V) : Type
    := {r : R & merely {n : nat & prod (span_seq U s n v) (r = extend_seq n v)}}.

  Lemma ishprop_union_value (v : V) : IsHProp (union_value_type v).
  Proof.
    apply hprop_allpath. intros [r p] [r' p']. apply path_sigma_hprop; cbn.
    strip_truncations. destruct p as [m [hm e]], p' as [n [hn e']].
    exact (e @ extend_seq_agree2 m n v hm hn @ e'^).
  Qed.

  Definition union_value (v : V) (p : span_union v) : union_value_type v
    := Trunc_rec (IsTrunc0 := ishprop_union_value v)
         (fun nh => (extend_seq nh.1 v; tr (nh.1; (nh.2, idpath)))) p.

  (** The extensions' common value on the union, and [0] off it. *)
  Definition extend_union (v : V) : R
    := match LEM (span_union v) _ with
       | inl p => (union_value v p).1
       | inr _ => 0
       end.

  Lemma extend_union_at (n : nat) (v : V) (hv : span_seq U s n v)
    : extend_union v = extend_seq n v.
  Proof.
    unfold extend_union. destruct (LEM (span_union v) _) as [p | np].
    - exact (ap pr1 (path_ishprop (H := ishprop_union_value v) (union_value v p)
                       (extend_seq n v; tr (n; (hv, idpath))))).
    - destruct (np (tr (n; hv))).
  Qed.

  Theorem extend_union_on (u : V) (hu : U u) : extend_union u = phi u.
  Proof.
    exact (extend_union_at 0 u hu).
  Qed.

  Theorem extend_union_linear : linear_on span_union extend_union.
  Proof.
    intros a b v w pv pw. strip_truncations. destruct pv as [m hv], pw as [n hw].
    destruct (span_union_common v w m n hv hw) as [hv' hw'].
    assert (hc' : span_seq U s (n + m)%nat (scalar a v + scalar b w))
      by exact (subgroup_op _ _ _ (submodule_scalar _ a v hv') (submodule_scalar _ b w hw')).
    rewrite (extend_union_at _ _ hc'), (extend_union_at _ _ hv'), (extend_union_at _ _ hw').
    exact (fst (extend_seq_data (n + m)%nat).2 a b v w hv' hw').
  Qed.

  Theorem extend_union_dominated : dominated_on nrm c span_union extend_union.
  Proof.
    intros v pv. strip_truncations. destruct pv as [n hv].
    rewrite (extend_union_at _ _ hv). exact (snd (extend_seq_data n).2 v hv).
  Qed.

  (** A dense sequence puts members of the union near every vector. *)
  Lemma span_union_dense (hs : IsDenseSeq (norm_dist nrm) s) (v : V) (e : R) (he : 0 < e)
    : merely {w : V & prod (span_union w) (nrm (v - w) < e)}.
  Proof.
    pose proof (hs v e he) as p. strip_truncations. destruct p as [n hn].
    exact (tr (s n; (tr (S n; span_seq_term U s n), hn))).
  Qed.

End Sequence.

(** * 4. The theorem *)

Section HahnBanach.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c) (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on nrm c U phi).

  (** The extension along a given dense sequence: McShane's formula over
      the union of the [span_seq U s n]. *)
  Definition hahn_banach_map (s : nat -> V) : V -> R
    := mcshane nrm c hc (span_union U s) (extend_union nrm c hc U phi lp dp s)
         (extend_union_linear nrm c hc U phi lp dp s)
         (extend_union_dominated nrm c hc U phi lp dp s).

  Theorem hahn_banach_seq (s : nat -> V) (hs : IsDenseSeq (norm_dist nrm) s)
    : prod (prod (IsModuleHom (R := R) (hahn_banach_map s))
                 (forall u, U u -> hahn_banach_map s u = phi u))
           (forall v, Rabs (hahn_banach_map s v) ≤ c * nrm v).
  Proof.
    refine ((_, _), _).
    - apply (mcshane_modulehom nrm c hc). intros v e he.
      eapply span_union_dense; eassumption.
    - intros u hu. unfold hahn_banach_map.
      rewrite (mcshane_on nrm c hc _ _ _ _ u (tr (0%nat; hu))).
      exact (extend_union_on nrm c hc U phi lp dp s u hu).
    - exact (mcshane_dominated nrm c hc _ _ _ _).
  Qed.

  (** Axler's 6.69 for a separable space, with the bound [c] for [‖ψ‖]. *)
  Theorem hahn_banach_separable
    (sep : merely {s : nat -> V & IsDenseSeq (norm_dist nrm) s})
    : merely {Phi : V -> R & prod (prod (IsModuleHom (R := R) Phi)
                                        (forall u, U u -> Phi u = phi u))
                                  (forall v, Rabs (Phi v) ≤ c * nrm v)}.
  Proof.
    strip_truncations. destruct sep as [s hs].
    exact (tr (hahn_banach_map s; hahn_banach_seq s hs)).
  Qed.

End HahnBanach.

(** * 5. Examples *)

Section Examples.

  Context `{lem : ExcludedMiddle} `{ua : Univalence} {V : Type}
    `{Plus V, Zero V, Neg V, Scalar R V} (nrm : V -> R) `{!IsNormed V nrm}
    (c : R) (hc : 0 ≤ c) (U : V -> Type) `{!IsSubmodule (R := R) U} (phi : V -> R)
    (lp : linear_on U phi) (dp : dominated_on nrm c U phi) (s : nat -> V).

  (** The first two subspaces along [s], by computation. *)
  Example span_seq_zero : span_seq U s 0 = U := idpath.

  Example span_seq_one : span_seq U s 1 = add_line U (s 0%nat) := idpath.

  (** The first two extensions, by computation. *)
  Example extend_seq_zero : extend_seq nrm c hc U phi lp dp s 0 = phi := idpath.

  Example extend_seq_one
    : extend_seq nrm c hc U phi lp dp s 1 = extend_line nrm c hc U phi lp dp (s 0%nat)
    := idpath.

  (** Each vector of [U] lies in the union, at [n = 0]. *)
  Example span_union_of (u : V) (hu : U u) : span_union U s u := tr (0%nat; hu).

  (** The union value read off index [0] is [φ u]. *)
  Example union_value_zero (u : V) (hu : U u)
    : (union_value nrm c hc U phi lp dp s u (tr (0%nat; hu))).1 = phi u
    := idpath.

  (** The extension along [s] is [φ] on [U]. *)
  Example hahn_banach_map_on (hs : IsDenseSeq (norm_dist nrm) s) (u : V) (hu : U u)
    : hahn_banach_map nrm c hc U phi lp dp s u = phi u
    := snd (fst (hahn_banach_seq nrm c hc U phi lp dp s hs)) u hu.

End Examples.
