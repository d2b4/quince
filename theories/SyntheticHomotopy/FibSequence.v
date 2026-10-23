(** Sequences fibered over a sequence. A fibered sequence [B] over [A]
    gives each point [x] of [sig A] a type [B x] and maps
    [B x -> B x^++]. Its sigma sequence [sig_seq B] has the types
    [{a : A n & B (n; a)}]; each [x] starts a sequence
    [fib_seq_to_seq B x], equivalent to the one of the types [B x^++k]
    ([equiv_fib_seq_to_seq]); by univalence the colimits of these form a
    type family over [Colimit A] ([fib_seq_to_type_fam]), and the
    colimit of the sigma sequence maps to its total space
    ([seq_colim_sum_to_sum_seq_colim]), which SequentialSigma shows is
    an equivalence. Definition 4.3 (page 5) and Lemma 7.1 (page 11) of
    Sojakova, van Doorn and Rijke, "Sequential Colimits in Homotopy Type
    Theory", LICS '20 (the authors' PDF); the map is the one of its
    Theorem 5.1.

    Adapted from Coq-HoTT (commit fd312335), module Colimits.Sequential
    (lines 266–370); the Coq-HoTT contributors. The module is outside the
    closed core of Coq-HoTT (docs/standards/kernel.md), so it is
    re-proved here.

    Contents:
    1. Fibered sequences and their sigma sequence
    2. The sequence at a point
    3. The type family over the colimit
    4. The map from the colimit of sigmas

    Layer: SyntheticHomotopy.
    Dependencies: SyntheticHomotopy Diagram, DiagramEquiv, Cocone,
    DiagramShapes, Colimit, SequentialColimit, SequentialShift;
    Categories Chain;
    Combinatorics Graph; HoTT Basics, Types.

    License: BSD 2-clause; adapted from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From Quince.Combinatorics Require Import Graph.
From Quince.Categories Require Import Chain.
From Quince.SyntheticHomotopy Require Import Diagram DiagramEquiv Cocone
  DiagramShapes Colimit SequentialColimit SequentialShift.

Local Open Scope nat_scope.
Local Open Scope path_scope.
Local Open Scope diagram_scope.

(** * 1. Fibered sequences and their sigma sequence *)

(** A sequence fibered over [A]; Section 4. *)
Record FibSequence (A : Sequence) := {
  fibSequence : sig A -> Type;
  fibSequenceArr x : fibSequence x -> fibSequence x^++
}.

Coercion fibSequence : FibSequence >-> Funclass.

Arguments fibSequence {A}.
Arguments fibSequenceArr {A}.

Notation "b ^+f" := (fibSequenceArr _ _ b).

(** The sigma of a fibered sequence; Definition 4.3. *)
Definition sig_seq {A} (B : FibSequence A) : Sequence.
Proof.
  srapply Build_Sequence.
  - exact (fun n => {a : A n & B (n; a)}).
  - intros n [a b]; exact (a^+; b^+f).
Defined. (* data: a sequence; its maps are computed with *)

Example sig_seq_arr {A} (B : FibSequence A) (n : nat) (a : A n) (b : B (n; a))
  : sig_seq B _f (idpath (S n)) (a; b) = (a^+; b^+f)
  := idpath.

(** The projection from the colimit of the sigma sequence to the colimit
    of the base; Definition 4.3. *)
Definition seq_colim_sum_to_seq_colim_fst {A} (B : FibSequence A)
  : Colimit (sig_seq B) -> Colimit A.
Proof.
  srapply Colimit_rec; srapply Build_Cocone.
  - intros n [a _]; exact (inj _ n a).
  - intros n m p [a b]; destruct p; exact (glue _ n a).
Defined. (* data: a map; computed with below *)

Example seq_colim_sum_to_seq_colim_fst_inj {A} (B : FibSequence A) (n : nat)
  (a : A n) (b : B (n; a))
  : seq_colim_sum_to_seq_colim_fst B (inj (sig_seq B) n (a; b)) = inj A n a
  := idpath.

(** * 2. The sequence at a point *)

(** Each point [x : sig A] starts a sequence; Section 4. *)
Definition fib_seq_to_seq {A} (B : FibSequence A) (x : sig A) : Sequence.
Proof.
  srapply Build_Sequence; intro k; revert x; induction k as [ | k h].
  * exact (fun x => B x).
  * exact (fun x => h x^++).
  * exact (fun x b => b^+f).
  * exact (fun x => h x^++).
Defined. (* data: a sequence; its types are computed with *)

Example fib_seq_to_seq_zero {A} (B : FibSequence A) (x : sig A)
  : fib_seq_to_seq B x 0 = B x
  := idpath.

(** The same sequence, by shifting; Lemma 7.1. *)
Definition fib_seq_to_seq' {A} (B : FibSequence A) (x : sig A) : Sequence
  := Build_Sequence (fun k => B x^++k) (fun k b => b^+f).

Definition equiv_fib_seq_to_seq {A} (B : FibSequence A) (x : sig A)
  : fib_seq_to_seq B x ~d~ fib_seq_to_seq' B x.
Proof.
  srapply Build_diagram_equiv.
  + srapply Build_DiagramMap.
    * intro n; revert x; induction n as [ | n e].
      - exact (fun _ => idmap).
      - exact (fun x => coe (ap B (seq_pair_shift_assoc x n)) o e x^++).
    * intros n m p; destruct p; revert x; induction n as [ | n p].
      - exact (fun _ _ => idpath).
      - exact (fun x b => coe_ap_natural _ _ _ @ (ap _ (p (x^++) b))).
  + intro n; revert x; induction n as [ | n e].
    * exact (fun _ => isequiv_idmap _).
    * intro x; rapply isequiv_compose.
Defined. (* data: an equivalence of sequences; its maps are computed with *)

Example equiv_fib_seq_to_seq_zero {A} (B : FibSequence A) (x : sig A) (b : B x)
  : DiagramMap_obj (equiv_fib_seq_to_seq B x) 0 b = b
  := idpath.

(** * 3. The type family over the colimit *)

(** A fibered sequence defines a type family over the colimit of the
    base; Section 4. *)
Definition fib_seq_to_type_fam `{Univalence} {A} (B : FibSequence A)
  : Colimit A -> Type.
Proof.
  srapply Colimit_rec; srapply Build_Cocone.
  - exact (fun n a => Colimit (fib_seq_to_seq B (n; a))).
  - intros n m p a; destruct p; apply path_universe_uncurried.
    exact (equiv_colim_succ_seq_to_colim_seq (fib_seq_to_seq B (n; a))).
Defined. (* data: a type family; its fibres are computed with *)

Example fib_seq_to_type_fam_inj `{Univalence} {A} (B : FibSequence A) (n : nat)
  (a : A n)
  : fib_seq_to_type_fam B (inj A n a) = Colimit (fib_seq_to_seq B (n; a))
  := idpath.

Definition fib_seq_to_type_fam_beta_glue `{Univalence} {A} B n a :
  coe (ap (fib_seq_to_type_fam B) (glue A n a)) =
  colim_succ_seq_to_colim_seq (fib_seq_to_seq B (n; a)).
Proof.
  srapply (ap _ (Colimit_rec_beta_colimp _ _ _ _ _ _) @ _).
  exact (transport_idmap_path_universe_uncurried _).
Defined. (* computes: SequentialSigma's induction transports along it *)

(** A path in a total space from a path in the base and a map of the
    fibres that transport is; local to upstream, used again by
    SequentialSigma. *)
Definition sig_path_coe {X Y} {x1 x2 : X} {F} (p : x1 = x2)
  (psi : coe (ap Y p) = F) y
  : (x1; y) = (x2; F y).
Proof.
  destruct p; destruct psi; reflexivity.
Defined. (* computes: by path induction; SequentialSigma reduces through it *)

Definition sig_path_coe_proj {X Y} {x1 x2 : X} {F} (p : x1 = x2)
  (psi : coe (ap Y p) = F) y
  : ap pr1 (sig_path_coe p psi y) = p.
Proof.
  destruct p; destruct psi; reflexivity.
Defined. (* computes: a path rewritten with in SequentialSigma *)

(** * 4. The map from the colimit of sigmas *)

(** The canonical map from the colimit of the sigma sequence to the
    total space of the type family; Theorem 5.1. *)
Definition seq_colim_sum_to_sum_seq_colim `{Univalence} {A} (B : FibSequence A)
  : Colimit (sig_seq B) -> sig (fib_seq_to_type_fam B).
Proof.
  srapply Colimit_rec; srapply Build_Cocone.
  - intros n [a b]; exact (inj A n a; inj (fib_seq_to_seq _ _) 0 b).
  - intros n m p [a b]; destruct p;
      srefine (_ @ ap _ (glue (fib_seq_to_seq _ _) 0 b)).
    srapply (sig_path_coe _ (fib_seq_to_type_fam_beta_glue B n a)).
Defined. (* data: a map; computed with below *)

Example seq_colim_sum_to_sum_seq_colim_inj `{Univalence} {A} (B : FibSequence A)
  (n : nat) (a : A n) (b : B (n; a))
  : seq_colim_sum_to_sum_seq_colim B (inj (sig_seq B) n (a; b))
    = (inj A n a; inj (fib_seq_to_seq B (n; a)) 0 b)
  := idpath.

Definition seq_colim_sum_to_sum_seq_colim_beta_glue `{Univalence} {A} B n a b :
  ap (seq_colim_sum_to_sum_seq_colim B) (glue (sig_seq B) n (a; b)) =
  sig_path_coe _ (fib_seq_to_type_fam_beta_glue B n a) (inj _ _ _) @
  ap (exist _ (inj A n a)) (glue (fib_seq_to_seq _ _) 0 b).
Proof.
  srapply Colimit_rec_beta_colimp.
Defined. (* computes: SequentialSigma's induction rewrites with it *)
