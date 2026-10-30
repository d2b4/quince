(** Functions computable in the weak call-by-value λ-calculus L within
    a time bound. A function is computable in time [T] when one program
    applied to the encoding of any input reaches the encoding of its
    value within [T (|x|)] steps. The identity is computable in one
    step, a bound may be raised, and two computable functions compose
    with their times added and one step more. Negation and the test for
    the empty string are computed on the Scott encodings.

    Original, following Forster, Kunze and Roth, "The weak call-by-value
    λ-calculus is reasonable for both time and space", arXiv
    1902.07515v1 (2019), p. 3: [f] is computable by L in time [T] when
    some [s_f] has [s_f ⌜x⌝ ≻* ⌜f(x)⌝] in at most [T(|x|)] steps; the
    space bound of that definition is not kept. Gäher and Kunze,
    "Mechanising complexity theory: the Cook-Levin theorem in Coq", ITP
    2021, Definition 2 (p. 5), builds polynomial time on it. The proofs
    are original.

    Contents:
    1. Steps onto abstractions
    2. Computability within a time bound
    3. Two programs

    Layer: Complexity.
    Dependencies: Complexity WeakCbv, WeakCbvMeasures, ScottEncoding;
    TypeTheory Binding, Substitution; Combinatorics GraphPaths;
    Hierarchy List; HoTT Basics, Types, Spaces.Nat.Core.

    License: MIT (this repository's LICENSE). *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import List.
From Quince.Combinatorics Require Import GraphPaths.
From Quince.TypeTheory Require Import Binding Substitution.
From Quince.Complexity Require Import WeakCbv WeakCbvMeasures ScottEncoding.

Local Open Scope nat_scope.
Local Open Scope list_scope.

(** * 1. Steps onto abstractions *)

(** A step whose target is given up to a path. *)
Definition lstep_to {s t t' : Ter 0} (h : lstep s t) (p : t = t') : lstep s t'
  := transport (lstep s) p h.

(** The redex step for an argument known to be an abstraction. *)
Definition lstep_beta_abs (s : Ter 1) {t : Ter 0} (a : IsAbs t)
  : lstep (lam_app (lam_abs s) t) (inst s t)
  := transport (fun u => lstep (lam_app (lam_abs s) u) (inst s u)) a.2^ (lstep_beta s a.1).

Example lstep_beta_abs_id : lstep (lam_app lam_id (enc_bool true)) (enc_bool true)
  := lstep_beta_abs (tvar var0) (isabs_enc_bool true).

(** * 2. Computability within a time bound *)

(** [f] is computable in time [T], for encodings [encX] and [encY] and
    an input size [size]: one program [λ s] reaches [⌜f x⌝] from
    [(λ s) ⌜x⌝] in at most [T (size x)] steps, for every [x]. This is
    Forster, Kunze and Roth's computability in time (p. 3) without its
    space bound; the program is taken to be an abstraction, so that
    running it after another program is a run inside an argument. *)
Definition IsLComputableIn {X Y : Type} (encX : X -> Ter 0) (encY : Y -> Ter 0)
  (size : X -> nat) (f : X -> Y) (T : nat -> nat) : Type
  := {s : Ter 1 & forall x : X,
        {k : nat & (time_bs (lam_app (lam_abs s) (encX x)) (encY (f x)) k
                    * (k <= T (size x)))%type}}.

(** The identity, [λx. x], takes one step. *)
Definition lcomputable_id {X : Type} (encX : X -> Ter 0) (size : X -> nat)
  (a : forall x, IsAbs (encX x))
  : IsLComputableIn encX encX size idmap (fun _ => 1)
  := (tvar var0;
      fun x => (1; ((lsteps_one (lstep_beta_abs (tvar var0) (a x)), a x), leq_refl 1))).

Example lcomputable_id_bool_time
  : ((lcomputable_id enc_bool (fun _ => 0) isabs_enc_bool).2 true).1 = 1
  := idpath.

(** A time bound may be raised. *)
Definition lcomputable_mono {X Y : Type} {encX : X -> Ter 0} {encY : Y -> Ter 0}
  {size : X -> nat} {f : X -> Y} {T T' : nat -> nat} (hT : forall n, T n <= T' n)
  (c : IsLComputableIn encX encY size f T) : IsLComputableIn encX encY size f T'
  := (c.1; fun x => ((c.2 x).1; (fst (c.2 x).2, leq_trans (snd (c.2 x).2) (hT _)))).

(** The program of [f ∘ g] from those of [f] and [g]:
    [λx. (λ s_f) ((λ s_g) x)]. *)
Definition lam_compose (sf sg : Ter 1) : Ter 1
  := lam_app (wk0 (lam_abs sf)) (lam_app (wk0 (lam_abs sg)) (tvar var0)).

Example lam_tree_compose_id
  : lam_tree (lam_compose (tvar var0) (tvar var0))
    = lt_app (lt_abs (lt_var 0)) (lt_app (lt_abs (lt_var 0)) (lt_var 0))
  := idpath.

Section Compose.

  Context `{Funext}.

  Lemma inst_lam_compose (sf sg : Ter 1) (u : Ter 0)
    : inst (lam_compose sf sg) u = lam_app (lam_abs sf) (lam_app (lam_abs sg) u).
  Proof.
    unfold inst, lam_compose. refine (subst_lam_app _ _ _ @ _).
    refine (ap011 lam_app (subst_wk0 _ _) (subst_lam_app _ _ _ @ _)).
    exact (ap (fun v => lam_app v u) (subst_wk0 _ _)).
  Qed.

  (** Running [g], then [f], takes one step to enter the composite,
      then the two times. *)
  Theorem lcomputable_compose {X Y Z : Type} {encX : X -> Ter 0} {encY : Y -> Ter 0}
    {encZ : Z -> Ter 0} {sizeX : X -> nat} {sizeY : Y -> nat} {f : Y -> Z} {g : X -> Y}
    {Tf Tg T : nat -> nat} (a : forall x, IsAbs (encX x))
    (hT : forall x, 1 + Tg (sizeX x) + Tf (sizeY (g x)) <= T (sizeX x))
    (cf : IsLComputableIn encY encZ sizeY f Tf) (cg : IsLComputableIn encX encY sizeX g Tg)
    : IsLComputableIn encX encZ sizeX (f o g) T.
  Proof.
    exists (lam_compose cf.1 cg.1). intro x.
    destruct (cg.2 x) as [kg [[pg _] lg]], (cf.2 (g x)) as [kf [[pf af] lf]].
    exists (1 + (kg + kf)). split; [split|].
    - refine (gpaths_of_length_concat _ (gpaths_of_length_concat (lsteps_appr kg cf.1 pg) pf)).
      exact (lsteps_one (lstep_to (lstep_beta_abs _ (a x)) (inst_lam_compose _ _ _))).
    - exact af.
    - exact (leq_trans (leq_succ (nat_add_monotone lg lf)) (hT x)).
  Qed.

  (** With the size of [g]'s values bounded by [r] and [Tf] monotone,
      the time of [f ∘ g] is [1 + T_g(n) + T_f(r(n))]. *)
  Corollary lcomputable_compose_bounded {X Y Z : Type} {encX : X -> Ter 0}
    {encY : Y -> Ter 0} {encZ : Z -> Ter 0} {sizeX : X -> nat} {sizeY : Y -> nat}
    {f : Y -> Z} {g : X -> Y} {Tf Tg : nat -> nat} (r : nat -> nat)
    (a : forall x, IsAbs (encX x)) (hr : forall x, sizeY (g x) <= r (sizeX x))
    (hmono : forall n m, n <= m -> Tf n <= Tf m)
    (cf : IsLComputableIn encY encZ sizeY f Tf) (cg : IsLComputableIn encX encY sizeX g Tg)
    : IsLComputableIn encX encZ sizeX (f o g) (fun n => 1 + Tg n + Tf (r n)).
  Proof.
    refine (lcomputable_compose a _ cf cg). intro x.
    exact (leq_succ (nat_add_l_monotone _ (hmono _ _ (hr x)))).
  Qed.

End Compose.

(** * 3. Two programs *)

(** Negation, [λb. b ⌜false⌝ ⌜true⌝]. *)
Definition lam_negb : Ter 1
  := lam_app (lam_app (tvar var0) (enc_bool_at false)) (enc_bool_at true).

Example lam_tree_negb
  : lam_tree lam_negb
    = lt_app (lt_app (lt_var 0) (bool_tree false)) (bool_tree true)
  := idpath.

(** The test for the empty string, and its program
    [λx. x ⌜true⌝ (λht. ⌜false⌝)]. *)
Definition is_nil (x : list Bool) : Bool := match x with nil => true | _ :: _ => false end.

Example is_nil_one : is_nil [true] = false := idpath.

Definition lam_is_nil : Ter 1
  := lam_app (lam_app (tvar var0) (enc_bool_at true)) (lam_abs (lam_abs (enc_bool_at false))).

Example lam_tree_is_nil
  : lam_tree lam_is_nil
    = lt_app (lt_app (lt_var 0) (bool_tree true)) (lt_abs (lt_abs (bool_tree false)))
  := idpath.

Section Programs.

  Context `{Funext}.

  Lemma inst_app2 {n : nat} (a b c : Ter (S n)) (u : Ter n)
    : inst (lam_app (lam_app a b) c) u = lam_app (lam_app (inst a u) (inst b u)) (inst c u).
  Proof.
    unfold inst. refine (subst_lam_app _ _ _ @ _).
    exact (ap (fun v => lam_app v _) (subst_lam_app _ _ _)).
  Qed.

  (** Negation takes three steps. *)
  Theorem lcomputable_negb : IsLComputableIn enc_bool enc_bool (fun _ => 0) negb (fun _ => 3).
  Proof.
    exists lam_negb. intro b. exists 3. split; [split|].
    - refine (_; (lstep_to (lstep_beta_abs lam_negb (isabs_enc_bool b)) (inst_app2 _ _ _ _), _)).
      destruct b.
      + exact (_; (lstep_appl _ _ _ (lstep_beta (lam_abs (tvar var1)) (lam_abs (tvar var0))),
                   (_; (lstep_beta (enc_bool_at false) (lam_abs (tvar var1)), idpath)))).
      + exact (_; (lstep_appl _ _ _ (lstep_beta (lam_abs (tvar var0)) (lam_abs (tvar var0))),
                   (_; (lstep_beta (tvar var0) (lam_abs (tvar var1)), idpath)))).
    - exact (isabs_enc_bool _).
    - exact (leq_refl 3).
  Qed.

  (** The test for the empty string takes three steps on [nil] and five
      on any other string. *)
  Theorem lcomputable_is_nil : IsLComputableIn enc_list enc_bool length is_nil (fun _ => 5).
  Proof.
    exists lam_is_nil. intro x. destruct x as [| b y].
    - exists 3. split; [split|].
      + refine (_; (lstep_to (lstep_beta_abs lam_is_nil (isabs_enc_list nil))
                      (inst_app2 _ _ _ _), _)).
        exact (_; (lstep_appl _ _ _ (lstep_beta (lam_abs (tvar var1)) (lam_abs (tvar var1))),
                   (_; (lstep_beta (enc_bool_at true) (lam_abs (enc_bool_at false)), idpath)))).
      + exact (isabs_enc_bool _).
      + exact _.
    - (* [x] is [λab. b ⌜b⌝ ⌜y⌝], with body [c], and [k] is [λht. ⌜false⌝]. *)
      pose (c := lam_app (lam_app (tvar var0) (enc_bool_at b)) (enc_list_at y) : Ter 2).
      pose (c' := lam_app (lam_app (tvar var0) (enc_bool_at b)) (enc_list_at y) : Ter 1).
      pose (k := lam_abs (lam_abs (enc_bool_at false)) : Ter 0).
      exists 5. split; [split|].
      + refine (_; (lstep_to (lstep_beta_abs lam_is_nil (isabs_enc_list (b :: y)))
                      (inst_app2 _ _ _ _), _)).
        refine (_; (lstep_to (t' := lam_app (lam_abs c') k)
                      (lstep_appl _ _ _ (lstep_beta (lam_abs c) (lam_abs (tvar var1)))) _, _)).
        { change (lam_app (lam_abs (subst c (lift_sub 1 (inst_sub (enc_bool true))))) k
                  = lam_app (lam_abs c') k).
          refine (ap (fun v => lam_app (lam_abs v) k) _).
          refine (subst_lam_app _ _ _ @ _).
          refine (ap011 lam_app (subst_lam_app _ _ _ @ _) (subst_enc_list_at _ _)).
          exact (ap (lam_app (tvar var0)) (subst_enc_bool_at b _)). }
        refine (_; (lstep_to (t' := lam_app (lam_app k (enc_bool b)) (enc_list y))
                      (lstep_beta c' (lam_abs (enc_bool_at false))) _, _)).
        { refine (inst_app2 _ _ _ _ @ _).
          exact (ap011 (fun u v => lam_app (lam_app k u) v)
                   (subst_enc_bool_at b _) (subst_enc_list_at y _)). }
        refine (_; (lstep_appl _ _ _ (lstep_beta (lam_abs (enc_bool_at false))
                                        (lam_abs (tvar (if b then var1 else var0)))), _)).
        exact (_; (lstep_beta_abs (enc_bool_at false) (isabs_enc_list y), idpath)).
      + exact (isabs_enc_bool _).
      + exact (leq_refl 5).
  Qed.

End Programs.
