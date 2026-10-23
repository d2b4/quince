(** The closed modality of a proposition [U], [X ↦ U * X] (the join
    [JoinT U X]): its modal types are those contractible under [U]
    ([equiv_inO_closed]); it is accessible, as nullification at the
    family [fun _ : U => Empty], hence topological and, under
    univalence, lex. HoTT Book, Exercise 7.13(ii).

    Re-proved from Coq-HoTT (commit fd312335), module
    Modalities.Closed; the Coq-HoTT contributors. The module is outside
    the closed core of Coq-HoTT (docs/standards/kernel.md); upstream's
    [Join] and [push (inr a)] are Quince's [JoinT] and [joinr a], over
    SyntheticHomotopy/JoinCore.

    Contents:
    1. The modal types
    2. Definition
    3. Accessibility, topology and lexness

    Layer: SyntheticHomotopy.
    Dependencies: JoinCore, JoinTrunc, Nullification, LexModality,
    TopologicalModality; HoTT Basics, Types, Extensions,
    Colimits.Pushout, Modalities (Modality, Accessible).

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types.
From HoTT Require Import Extensions Colimits.Pushout.
From HoTT Require Import Modalities.Modality Modalities.Accessible.
From Quince.SyntheticHomotopy Require Import JoinCore JoinTrunc Nullification
  LexModality TopologicalModality.

Local Open Scope nat_scope.
Local Open Scope path_scope.

(** * 1. The modal types *)

(** A type is contractible under [U] exactly when its inclusion into
    the join with [U] is an equivalence. *)
Definition equiv_inO_closed (U : HProp) (A : Type)
  : (U -> Contr A) <-> IsEquiv (fun a:A => joinr a : JoinT U A).
Proof.
  split.
  - intros uac.
    simple refine (isequiv_adjointify _ _ _ _).
    * simple refine (Pushout_rec A _ _ _).
      + intros u; pose (uac u); exact (center A).
      + intros a; assumption.
      + intros [u a]. simpl.
        pose (uac u). apply contr.
    * intros z. pattern z.
      simple refine (Pushout_ind _ _ _ _ z).
      + intros u.
        pose (contr_inhabited_hprop U u).
        apply path_contr.
      + intros a; reflexivity.
      + intros [u a]; pose (contr_inhabited_hprop U u).
        apply path_contr.
    * intros a. reflexivity.
  - intros ? u.
    refine (contr_equiv (JoinT U A) (fun a:A => joinr a)^-1).
    pose (contr_inhabited_hprop U u).
    exact _.
Defined. (* data: the maps of the logical equivalence *)

(** * 2. Definition *)

(** Exercise 7.13(ii): closed modalities. *)
Definition Cl (U : HProp) : Modality.
Proof.
  snapply Build_Modality.
  - intros X; exact (U -> Contr X).
  - exact _.
  - intros T B T_inO f feq.
    cbn; intros u; pose (T_inO u).
    exact (contr_equiv _ f).
  - intros X; exact (JoinT U X).
  - intros T u.
    pose (contr_inhabited_hprop _ u).
    exact _.
  - intros T x.
    exact (joinr x).
  - intros A B B_inO f z.
    srefine (Pushout_ind B _ _ _ z).
    + intros u; apply center, B_inO, u.
    + intros a; apply f.
    + intros [u a].
      pose (B_inO (joinr a) u).
      apply path_contr.
  - intros; reflexivity.
  - intros A A_inO z z' u.
    pose (A_inO u).
    apply contr_paths_contr.
Defined. (* data: the modality *)

(** The reflection of [X] is the join [JoinT U X], and its unit [joinr]. *)
Example O_reflector_closed (U : HProp) (X : Type)
  : O_reflector (Cl U) X = JoinT U X
  := idpath.

Example to_closed (U : HProp) (X : Type) (x : X)
  : to (Cl U) X x = joinr x
  := idpath.

(** * 3. Accessibility, topology and lexness *)

(** The closed modality is accessible. *)
Instance accmodality_closed (U : HProp)
  : IsAccModality (Cl U).
Proof.
  unshelve econstructor.
  - econstructor.
    exact (fun _:U => Empty).
  - intros X; split.
    + intros X_inO u.
      pose (X_inO u).
      apply ooextendable_contr; exact _.
    + intros ext u.
      apply (Build_Contr _ ((fst (ext u 1%nat) Empty_rec).1 tt)); intros x.
      unfold const in ext.
      exact ((fst (snd (ext u 2) (fst (ext u 1%nat) Empty_rec).1
                       (fun _ => x)) (Empty_ind _)).1 tt).
Defined. (* data: its generators *)

(** In fact, it is topological, and therefore (assuming univalence)
    lex. As for topological modalities generally, these need not be
    global instances; they are local instances here, for exposition. *)
Local Instance topological_closed (U : HProp)
  : Topological (Cl U)
  := _.

Instance lex_closed `{Univalence} (U : HProp)
  : Lex (Cl U).
Proof.
  rapply lex_topological.
Defined. (* data: the descent data *)

(** Thus, it also has the following alternative version. *)
Definition Cl' (U : HProp) : Modality
  := Nul (Build_NullGenerators U (fun _ => Empty)).

(** Under [U], the reflection of every type is contractible. *)
Example contr_closed_reflector (U : HProp) (u : U) (X : Type)
  : Contr (O_reflector (Cl U) X)
  := O_inO (O:=Cl U) X u.
