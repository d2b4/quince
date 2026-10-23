(** The successor and shifted sequences. Dropping the first type of a
    sequence, or the first [n], does not change its colimit
    ([equiv_colim_succ_seq_to_colim_seq],
    [equiv_colim_shift_seq_to_colim_seq]); Lemmas 3.6 and 3.7 (page 5)
    of Sojakova, van Doorn and Rijke, "Sequential Colimits in Homotopy
    Type Theory", LICS '20 (the authors' PDF). [coe_ap_natural], the
    naturality of transport in a family over [nat] along [S], is used
    again by FibSequence and SequentialPaths.

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Sequential
    (lines 125–245); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Diagram, DiagramEquiv, Cocone,
    DiagramShapes, Colimit, ColimitFunctor, SequentialColimit;
    Categories Chain; Combinatorics Graph; HoTT Basics, Types,
    Spaces.Nat.Core.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone
  DiagramShapes Colimit ColimitFunctor SequentialColimit.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** The successor sequence; Lemma 3.6. *)
Definition succ_seq (A : Sequence) : Sequence
  := Build_Sequence (fun k => A (S k)) (fun k a => a^+).

(** The shifted sequence; Lemma 3.7. *)
Definition shift_seq (A : Sequence) n : Sequence
  := Build_Sequence (fun k => A (k + n)) (fun k a => a^+).

Example shift_seq_obj (A : Sequence) (n k : nat)
  : shift_seq A n k = A (k + n)
  := idpath.

(** The canonical map from the colimit of the successor sequence to the
    colimit of the sequence; Lemma 3.6. *)
Definition colim_succ_seq_to_colim_seq A : Colimit (succ_seq A) -> Colimit A.
Proof.
  srapply Colimit_rec; srapply Build_Cocone.
  + exact (fun n a => inj _ (S n) a).
  + intros n m p; destruct p; exact (glue A (S n)).
Defined. (* data: a map; computed with below *)

Example colim_succ_seq_to_colim_seq_inj (A : Sequence) (n : nat) (a : A (S n))
  : colim_succ_seq_to_colim_seq A (inj (succ_seq A) n a) = inj A (S n) a
  := idpath.

Definition colim_succ_seq_to_colim_seq_beta_glue A n a
  : ap (colim_succ_seq_to_colim_seq A) (glue (succ_seq A) n a) = glue A (S n) a.
Proof.
  srapply Colimit_rec_beta_colimp.
Defined. (* computes: FibSequence's type family rewrites with it *)

Definition colim_succ_seq_to_colim_seq_ap_inj A n (a1 a2 : succ_seq A n)
  (p : a1 = a2)
  : ap (colim_succ_seq_to_colim_seq A) (ap (inj _ n) p) = ap (inj _ (S n)) p.
Proof.
  destruct p; reflexivity.
Defined. (* computes: a path by path induction, rewritten with below *)

#[export] Instance isequiv_colim_succ_seq_to_colim_seq A
  : IsEquiv (colim_succ_seq_to_colim_seq A).
Proof.
  srapply isequiv_adjointify.
  + srapply Colimit_rec; srapply Build_Cocone.
    * exact (fun n a => inj (succ_seq A) n a^+).
    * intros n m p a; destruct p; exact (glue (succ_seq A) n a^+).
  + srapply seq_colimit_uniq.
    * exact (fun n a => glue _ n a).
    * intros n a; rewrite ap_idmap, ap_compose, Colimit_rec_beta_colimp.
      rewrite colim_succ_seq_to_colim_seq_beta_glue; reflexivity.
  + srapply seq_colimit_uniq.
    * exact (fun n a => glue _ n a).
    * intros n a; rewrite ap_idmap, ap_compose, Colimit_rec_beta_colimp.
      rewrite (@Colimit_rec_beta_colimp _ A _ _ _ _ idpath); reflexivity.
Defined. (* data: the inverse map; computed with below *)

Definition equiv_colim_succ_seq_to_colim_seq A
  : Colimit (succ_seq A) <~> Colimit A
  := Build_Equiv _ _ (colim_succ_seq_to_colim_seq A) _.

Example equiv_colim_succ_seq_to_colim_seq_inv_inj (A : Sequence) (n : nat) (a : A n)
  : (equiv_colim_succ_seq_to_colim_seq A)^-1 (inj A n a)
    = inj (succ_seq A) n a^+
  := idpath.

(** The canonical map from the colimit of the shifted sequence to the
    colimit of the sequence; Lemma 3.7. *)
Definition colim_shift_seq_to_colim_seq A n
  : Colimit (shift_seq A n) -> Colimit A.
Proof.
  srapply Colimit_rec; srapply Build_Cocone.
  + exact (fun k a => inj A (k + n) a).
  + intros k l p; destruct p; exact (glue A (k + n)).
Defined. (* data: a map; computed with below *)

Example colim_shift_seq_to_colim_seq_inj (A : Sequence) (n k : nat) (a : A (k + n))
  : colim_shift_seq_to_colim_seq A n (inj (shift_seq A n) k a) = inj A (k + n) a
  := idpath.

Definition colim_shift_seq_to_colim_seq_beta_glue A n k a
  : ap (colim_shift_seq_to_colim_seq A n) (glue (shift_seq A n) k a)
    = glue A (k + n) a.
Proof.
  srapply Colimit_rec_beta_colimp.
Defined. (* computes: rewritten with below *)

Definition colim_shift_seq_to_colim_seq_ap_inj A n k (a1 a2 : shift_seq A n k)
  (p : a1 = a2)
  : ap (colim_shift_seq_to_colim_seq A n) (ap (inj _ k) p) = ap (inj _ (k + n)) p.
Proof.
  destruct p; reflexivity.
Defined. (* computes: a path by path induction, rewritten with below *)

(** Transport lemmas for the shifted sequence, local to upstream;
    upstream's [K] is [coe_ap_natural], used again by FibSequence and
    SequentialPaths. *)
Local Definition J {X Y Z} {x1 x2 : X} {y} {I : forall x, Y x -> Z} (p : x2 = x1)
  : I x2 y = I x1 (coe (ap Y p) y).
Proof.
  destruct p; reflexivity.
Defined. (* computes: by path induction; [L] reduces through it *)

Definition coe_ap_natural {X Y} {x1 x2 : X} {y} F G (p : x1 = x2) :
  G x2 (coe (ap Y p) y) = coe (ap Y (ap F p)) (G x1 y).
Proof.
  destruct p; reflexivity.
Defined. (* computes: by path induction; [L] reduces through it *)

Local Definition L {X Y Z} {x1 x2 : X} {y} {F G} {I : forall x, Y x -> Z}
  {p : x2 = x1} (Q : forall x y, I (F x) (G x y) = I x y)
  : Q x2 y @ J p =
    J (ap F p) @ (ap (I (F x1)) (coe_ap_natural F G p)^ @
    Q x1 (coe (ap Y p) y)).
Proof.
  destruct p; cbn.
  apply equiv_p1_1q.
  symmetry; apply concat_1p.
Defined. (* computes: a path rewritten with below *)

#[export] Instance isequiv_colim_shift_seq_to_colim_seq `{Funext} A n
  : IsEquiv (colim_shift_seq_to_colim_seq A n).
Proof.
  induction n as [ | n e]; srapply isequiv_homotopic'.
  - srapply equiv_functor_colimit; srapply Build_diagram_equiv.
    + srapply Build_DiagramMap.
      * exact (fun k => coe (ap A (nat_add_zero_r k))).
      * intros k l p a; destruct p.
        exact (coe_ap_natural S (fun n a => a^+) _).
    + exact _.
  - symmetry; srapply seq_colimit_uniq.
    + intros k a; exact (J (nat_add_zero_r k)).
    + intros k a; rewrite !Colimit_rec_beta_colimp; exact (L (glue A)).
  - transitivity (Colimit (succ_seq (shift_seq A n))).
    + srapply equiv_functor_colimit; srapply Build_diagram_equiv.
      * srapply Build_DiagramMap.
        { exact (fun k => coe (ap A (nat_add_succ_r k n))). }
        { intros k l p a; destruct p.
          rapply (coe_ap_natural S (fun n a => a^+) (nat_add_succ_r k n)). }
      * exact _.
    + srefine (transitivity (equiv_colim_succ_seq_to_colim_seq _) (Build_Equiv _ _ _ e)).
  - symmetry; srapply seq_colimit_uniq.
    + intros k a; exact (J (nat_add_succ_r k n)).
    + intros k a; rewrite Colimit_rec_beta_colimp; simpl.
      rewrite 2(ap_compose' _ _ (glue _ k a)), Colimit_rec_beta_colimp, 2ap_pp.
      rewrite colim_succ_seq_to_colim_seq_ap_inj, colim_shift_seq_to_colim_seq_ap_inj.
      rewrite (colim_succ_seq_to_colim_seq_beta_glue (shift_seq A n)).
      rewrite colim_shift_seq_to_colim_seq_beta_glue; exact (L (glue A)).
Defined. (* data: the inverse map, by induction on [n] *)

Definition equiv_colim_shift_seq_to_colim_seq `{Funext} A n
  : Colimit (shift_seq A n) <~> Colimit A
  := Build_Equiv _ _ (colim_shift_seq_to_colim_seq A n) _.

Example equiv_colim_shift_seq_to_colim_seq_inj `{Funext} (A : Sequence) (n k : nat)
  (a : A (k + n))
  : equiv_colim_shift_seq_to_colim_seq A n (inj (shift_seq A n) k a)
    = inj A (k + n) a
  := idpath.
