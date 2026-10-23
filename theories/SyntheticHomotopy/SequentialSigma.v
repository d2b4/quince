(** Sequential colimits commute with sigma types. For a sequence [B]
    fibered over [A], the colimit of the sigma sequence is the total
    space of the type family [fib_seq_to_type_fam B] over [Colimit A]
    ([equiv_seq_colim_sum_to_sum_seq_colim]), over the projections to
    [Colimit A] ([seq_colim_sum_to_sum_seq_colim_fst]). The proof gives
    the total space an induction principle whose cases are those of the
    colimit of sigmas ([seq_colim_sum_ind], by a nested induction over
    the base and the fibre colimits, and [seq_colim_sum_rec]). Theorem
    5.1 and Lemmas 5.2 to 5.4 (pages 6–7) of Sojakova, van Doorn and
    Rijke, "Sequential Colimits in Homotopy Type Theory", LICS '20 (the
    authors' PDF).

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Sequential
    (lines 371–578); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Contents:
    1. The induction principle of the sum of colimits
    2. Its recursion principle
    3. Sequential colimits commute with sigma types

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Diagram, Cocone, DiagramShapes,
    Colimit, SequentialColimit, SequentialShift, FibSequence; Categories Chain;
    Combinatorics Graph; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram Cocone DiagramShapes
  Colimit SequentialColimit SequentialShift FibSequence.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * 1. The induction principle of the sum of colimits *)

(** An induction principle for the total space of the type family, with
    the cases of the colimit of sigmas; Lemma 5.2 and Section 6. *)
Section SeqColimitSumInd.

  Context `{Univalence} {A} (B : FibSequence A).
  Context (E : sig (fib_seq_to_type_fam B) -> Type).
  Context (e : forall n a b,
    E (seq_colim_sum_to_sum_seq_colim B (inj (sig_seq B) n (a; b)))).
  Context (t : forall n a b,
    ap (seq_colim_sum_to_sum_seq_colim B) (glue (sig_seq B) n (a; b))
    # e (S n) (a^+) (b^+f) = e n a b).

  (** The point-point case of the nested induction; "h" in the paper. *)
  Local Definition Q k : forall n a b, E (inj _ n a; inj _ k b).
  Proof.
    induction k as [ | k h].
    - exact e.
    - intros n a b;
        exact (sig_path_coe _ (fib_seq_to_type_fam_beta_glue B n a) _
               # h (S n) (a^+) b).
  Defined. (* data: the point-point case; [F] computes with it *)

  (** The path-point case of the nested induction is reflexivity; "mu"
      in the paper. *)

  Local Definition Eta {X Y Z} {x : X} {y1 y2 : Y x} {z : sig Y} {p : y1 = y2}
    {q1 : z = (x; y1)} {q2 : z = (x; y2)} (theta : q2 = q1 @ ap _ p)
    : transport (Z o exist Y x) p o transport Z q1 == transport Z q2.
  Proof.
    symmetry in theta; destruct theta; destruct p; simpl; destruct q1.
    reflexivity.
  Defined. (* computes: by path induction; [Xi] reduces through it *)

  Local Definition Epsilon {X Y Z} {x1 x2 : X} {y1 y2} {F} (p : x1 = x2)
    {q : y1 = y2} {psi : coe (ap Y p) = F} {r : F y1 = F y2}
    (theta : ap F q = r)
    : transport (Z o exist Y x2) r o transport Z (sig_path_coe p psi y1) ==
      transport Z (sig_path_coe p psi y2) o transport (Z o exist Y x1) q.
  Proof.
    destruct theta; destruct q; reflexivity.
  Defined. (* computes: by path induction; [Phi] reduces through it *)

  (** The point-path case of the nested induction; "H" in the paper. *)
  Local Definition R k : forall n a b,
    transport (E o exist _ (inj A n a)) (glue _ k b) (Q (S k) n a (b^+))
    = Q k n a b.
  Proof.
    induction k as [ | k h].
    - intros n a b; srapply (_ @ t n a b).
      srapply (Eta (seq_colim_sum_to_sum_seq_colim_beta_glue B n a b)).
    - intros n a b; srefine (_ @ ap _ (h (S n) (a^+) b)).
      srapply (Epsilon (glue A n a) (colim_succ_seq_to_colim_seq_beta_glue _ _ _)).
  Defined. (* data: the point-path case; [F] computes with it *)

  (** The point case of the nested induction; "g" in the paper. *)
  Local Definition F n a : forall x, E (inj _ n a; x).
  Proof.
    srapply Colimit_ind.
    - exact (fun k => Q k n a).
    - intros k l p; destruct p; exact (R k n a).
  Defined. (* data: the point case, by the colimit's induction *)

  Local Definition F_beta_glue n a b : apD (F n a) (glue _ 0 b) = R 0 n a b.
  Proof.
    srapply Colimit_ind_beta_colimp.
  Defined. (* computes: rewritten with in seq_colim_sum_ind_beta_glue *)

  Local Definition Phi {X Y Z} {x1 x2 : X} {y1 y2} {F} (p : x1 = x2)
    {q : y1 = y2} {psi : coe (ap Y p) = F} {G1 : forall y, Z (x1; y)}
    {G2 : forall y, Z (x2; y)} {r : F y1 = F y2} (theta : ap F q = r)
    : forall u1 u2,
      apD G2 r @ u2 = ap (transport _ r) u1 @ Epsilon p theta (G1 y1) @
                      ap (transport Z (sig_path_coe p psi y2)) (apD G1 q)
      -> transport (fun y => G2 (F y) = sig_path_coe p psi y # G1 y) q u1 = u2.
  Proof.
    destruct theta; destruct q; intros u1 u2; rewrite ap_idmap, !concat_p1.
    simpl.
    intro s; destruct s; exact (concat_1p _).
  Defined. (* computes: by path induction; [G] reduces through it *)

  (** The path case of the nested induction; "omega" in the paper. *)
  Local Definition G n a : forall y,
    F n a _ = sig_path_coe _ (fib_seq_to_type_fam_beta_glue B n a) y
              # F (S n) (a^+) y.
  Proof.
    srapply Colimit_ind.
    - exact (fun k b => idpath).
    - intros k l p b; destruct p.
      snapply (Phi (glue A n a) (colim_succ_seq_to_colim_seq_beta_glue _ _ _)).
      rewrite (Colimit_ind_beta_colimp _ (fun k => Q k n a) _ _ _ idpath).
      rewrite (Colimit_ind_beta_colimp _ (fun k => Q k (S n) a^+) _ _ _ idpath).
      rewrite concat_p1, concat_1p; reflexivity.
  Defined. (* data: the path case; seq_colim_sum_ind_cur computes with it *)

  Local Definition I {X Y Z} {x1 x2 : X} {p : x1 = x2} {F}
    (psi : coe (ap Y p) = F) {G1 G2}
    : transport (fun x => forall y, Z (x; y)) p G1 = G2 <~>
      forall y, G2 (F y) = sig_path_coe p psi y # G1 y.
  Proof.
    destruct p; destruct psi.
    exact (transitivity (equiv_path_inverse _ _) (equiv_apD10 _ _ _)).
  Defined. (* data: an equivalence; seq_colim_sum_ind_cur applies its inverse *)

  (** The induction principle in curried form; the curried "G" of the
      paper. *)
  Definition seq_colim_sum_ind_cur : forall x y, E (x; y).
  Proof.
    srapply (Colimit_ind _ F); intros n m p a; destruct p.
    exact ((I (fib_seq_to_type_fam_beta_glue B n a))^-1 (G n a)).
  Defined. (* data: a section, by the colimit's induction *)

  (** Its computation rule. *)
  Definition seq_colim_sum_ind_cur_beta_glue n a :
    I (fib_seq_to_type_fam_beta_glue B n a) (apD seq_colim_sum_ind_cur (glue _ n a))
    = G n a.
  Proof.
    apply moveR_equiv_M; srapply Colimit_ind_beta_colimp.
  Defined. (* computes: rewritten with in seq_colim_sum_ind_beta_glue *)

  (** The induction principle; "G" in the paper. *)
  Definition seq_colim_sum_ind : forall x, E x.
  Proof.
    intros [x y]; apply seq_colim_sum_ind_cur.
  Defined. (* data: a section; its values are computed with *)

  Example seq_colim_sum_ind_inj n a b
    : seq_colim_sum_ind (seq_colim_sum_to_sum_seq_colim B (inj (sig_seq B) n (a; b)))
      = e n a b
    := idpath.

  Local Definition Xi {X Y Z} G {x : X} {y1 y2 : Y x} {z : sig Y} {p : y1 = y2}
    {q1 : z = (x; y1)} {q2 : z = (x; y2)} (theta : q2 = q1 @ ap _ p)
    : apD (G o exist Y x) p =
      ap (transport (Z o exist Y x) p) (apD G q1)^ @ Eta theta (G z) @ apD G q2.
  Proof.
    revert theta; srapply (equiv_ind (equiv_path_inverse _ _)). intro s; destruct s.
    revert q1; srapply (equiv_ind (equiv_path_inverse _ _)); intro s; destruct s.
    destruct p; reflexivity.
  Defined. (* computes: a path rewritten with below *)

  Local Definition Mu {X Y Z} {x1 x2 : X} (p : x1 = x2) {F} (G : forall z, Z z)
    {psi : coe (ap Y p) = F} {q}
    (theta : I psi (apD (fun x y => G (x; y)) p) = q) y
    : apD G (sig_path_coe p psi y) = (q y)^.
  Proof.
    destruct p; destruct psi; destruct theta; reflexivity.
  Defined. (* computes: a path rewritten with below *)

  (** The computation rule of the induction principle. *)
  Definition seq_colim_sum_ind_beta_glue : forall n a b,
    apD seq_colim_sum_ind
      (ap (seq_colim_sum_to_sum_seq_colim B) (glue (sig_seq B) n _))
    = t n a b.
  Proof.
    intros n a b; pose (h := F_beta_glue n a b).
    rewrite (Xi seq_colim_sum_ind (seq_colim_sum_to_sum_seq_colim_beta_glue B n a b)) in h.
    rewrite (Mu (glue _ n a) seq_colim_sum_ind (seq_colim_sum_ind_cur_beta_glue n a)) in h.
    rewrite concat_1p in h; exact (cancelL _ _ _ h).
  Defined. (* computes: seq_colim_sum_rec_beta_glue is a path through it *)

End SeqColimitSumInd.

(** * 2. Its recursion principle *)

(** A recursion principle for the total space of the type family;
    Lemma 5.3. *)
Section SeqColimitSumRec.

  Context `{Univalence} {A} (B : FibSequence A).
  Context E (e : forall n a, B (n; a) -> E).
  Context (t : forall n a (b : B (n; a)), e (S n) (a^+) (b^+f) = e n a b).

  Definition seq_colim_sum_rec : sig (fib_seq_to_type_fam B) -> E.
  Proof.
    exact (seq_colim_sum_ind B _ e (fun n a b => transport_const _ _ @ t n a b)).
  Defined. (* data: a map; computed with below *)

  Example seq_colim_sum_rec_inj n a b
    : seq_colim_sum_rec (seq_colim_sum_to_sum_seq_colim B (inj (sig_seq B) n (a; b)))
      = e n a b
    := idpath.

  Definition seq_colim_sum_rec_beta_glue : forall n a b,
    ap seq_colim_sum_rec
      (ap (seq_colim_sum_to_sum_seq_colim B) (glue (sig_seq B) n (a; b)))
    = t n a b.
  Proof.
    intros n a b; srapply (cancelL _ _ _ ((apD_const _ _)^ @ _)).
    srapply seq_colim_sum_ind_beta_glue.
  Defined. (* computes: rewritten with in isequiv_seq_colim_sum_to_sum_seq_colim *)

End SeqColimitSumRec.

(** * 3. Sequential colimits commute with sigma types *)

(** Two maps out of the total space agree when they agree after the map
    from the colimit of sigmas; Lemma 5.4. *)
Definition seq_colimit_sum_uniq `{Univalence} {A} (B : FibSequence A) E
  (F G : sig (fib_seq_to_type_fam B) -> E)
  : F o (seq_colim_sum_to_sum_seq_colim B) == G o (seq_colim_sum_to_sum_seq_colim B) ->
    F == G.
Proof.
  intro h; srapply (seq_colim_sum_ind B _ (fun _ _ _ => h _)); intros n a b.
  srapply ((transport_compose _ _ _ _)^ @ _); exact (apD h (glue (sig_seq B) n (a; b))).
Defined. (* data: a homotopy, by seq_colim_sum_ind *)

(** The map from the colimit of sigmas to the total space is an
    equivalence; Theorem 5.1. *)
#[export] Instance isequiv_seq_colim_sum_to_sum_seq_colim `{Univalence} {A}
  (B : FibSequence A)
  : IsEquiv (seq_colim_sum_to_sum_seq_colim B).
Proof.
  assert (L : {G : _ & G o seq_colim_sum_to_sum_seq_colim B == idmap}).
  - srapply (_; _).
    + srapply seq_colim_sum_rec.
      * exact (fun n a b => inj (sig_seq B) n (a; b)).
      * exact (fun n a b => glue (sig_seq B) n (a; b)).
    + srapply seq_colimit_uniq.
      * exact (fun n a => idpath).
      * intros n a; rewrite concat_1p, concat_p1, ap_compose, ap_idmap.
        rewrite seq_colim_sum_rec_beta_glue; reflexivity.
  - srapply (isequiv_adjointify _ L.1 _ L.2); srapply seq_colimit_sum_uniq.
    intro x; rewrite L.2; reflexivity.
Defined. (* data: the inverse map, seq_colim_sum_rec *)

Definition equiv_seq_colim_sum_to_sum_seq_colim `{Univalence} {A}
  (B : FibSequence A)
  : Colimit (sig_seq B) <~> sig (fib_seq_to_type_fam B)
  := Build_Equiv _ _ _ (isequiv_seq_colim_sum_to_sum_seq_colim B).

Example equiv_seq_colim_sum_to_sum_seq_colim_inv `{Univalence} {A}
  (B : FibSequence A) (n : nat) (a : A n) (b : B (n; a))
  : (equiv_seq_colim_sum_to_sum_seq_colim B)^-1
      (inj A n a; inj (fib_seq_to_seq B (n; a)) 0 b)
    = inj (sig_seq B) n (a; b)
  := idpath.

(** The equivalence commutes with the projections to [Colimit A];
    Theorem 5.1. *)
Definition seq_colim_sum_to_sum_seq_colim_fst `{Univalence} {A}
  (B : FibSequence A)
  : pr1 o (seq_colim_sum_to_sum_seq_colim B) == seq_colim_sum_to_seq_colim_fst B.
Proof.
  srapply seq_colimit_uniq.
  - exact (fun n a => idpath).
  - intros n [a b]; rewrite concat_1p, concat_p1, ap_compose, !Colimit_rec_beta_colimp.
    rewrite ap_pp, (sig_path_coe_proj _ (fib_seq_to_type_fam_beta_glue B n a)).
    srapply (whiskerL _ _ @ concat_p1 _); rewrite (ap_compose _ _ _)^; simpl.
    rewrite ap_const; reflexivity.
Defined. (* data: a homotopy, by seq_colimit_uniq *)
