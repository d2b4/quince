(** The long exact sequence of homotopy groups of a fibre sequence. For
    a purely exact [F -> X -> Y] ([IsExact purely], [F] the fibre of
    [f : X ->* Y]), the iterated loop maps [iloops_fun n i],
    [iloops_fun n f] are purely exact again; with the connecting maps
    [connecting_loops n : Ω^(n+1) Y ->* Ω^n F], [Ω^n] of
    SyntheticHomotopy/ConnectingMap's [connecting_map i f] after
    unfolding [Ω^(n+1) Y] to [Ω^n (Ω Y)], the truncated sequence
    [... -> π_(n+1) Y -> π_n F -> π_n X -> π_n Y -> ... -> π_0 Y] is
    exact as pointed sets at every place, [Pi_les]. Its maps as group
    homomorphisms are SyntheticHomotopy/HomotopyLESGroups.

    Re-proved from Coq-HoTT Homotopy.HomotopyGroup (section [PiLES]:
    [pi_carrier], [pi_connecting_map], [pi_les_fn], [Pi_les],
    [isexact_pi_fiber], [isexact_pi_total], [isexact_pi_base]) over
    Quince's re-proof of Homotopy.ExactSequence
    (SyntheticHomotopy/FiberSequence's [isexact_iterated_loops] and
    [isexact_ptr_purely], ConnectingMap's [connecting_map] and
    [isexact_connect_R], ExactSequence's [isexact_equiv_i] and
    [isexact_equiv_fiber]). Upstream transports [Pi_les_pset]
    (SyntheticHomotopy/LongExactSequence) along pointed equivalences,
    its connecting map at level [n] the connecting map of the [n]-fold
    looped sequence; here the sequence is built on Quince's [pi_fmap]
    directly, and the connecting map is the [n]-fold loops of the one
    at level [0], so that it is a loop map from [n = 1] on. Every map
    of the sequence is Hierarchy/PointedTrunc's [ptr_fmap 0] of a map of
    iterated loop spaces, so exactness after truncation is
    [isexact_ptr_purely]'s.

    Contents:
    1. Iterated loops of a fibre sequence
    2. Truncation
    3. The long exact sequence

    Layer: SyntheticHomotopy.

    Provenance: Coq-HoTT; module HoTT.Homotopy.HomotopyGroup (section PiLES:
    pi_carrier, pi_connecting_map, pi_les_fn, Pi_les, isexact_pi_fiber,
    isexact_pi_total, isexact_pi_base); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 465 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops
  Truncations.Core.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import LoopsFunctor HomotopyGroup SuccessorStructure
  IdentityModality ExactSequence FiberSequence ConnectingMap LongExactSequence.

Local Open Scope pointed_scope.

(** * 1. Iterated loops of a fibre sequence *)

(** The iterated loops of a purely exact sequence are purely exact:
    SyntheticHomotopy/FiberSequence's [isexact_iterated_loops]. *)
Example isexact_iloops_zero {F X Y : pType} (i : F ->* X) (f : X ->* Y)
  `{E : IsExact purely F X Y i f}
  : @cx_isexact _ _ _ _ _ _ (isexact_iterated_loops i f 0) = cx_isexact
  := idpath.

(** * 2. Truncation *)

(** [pi_fmap n g] is [ptr_fmap 0] of [g]'s [n]-fold loops, so a purely
    exact sequence truncates to one exact in the sense of [Tr (-1)]
    (what goes to the point is merely in the image) by FiberSequence's
    [isexact_ptr_purely (-1)]. *)
Example pi_fmap_ptr_fmap (n : nat) {A B : pType} (g : A ->* B)
  : pi_fmap n g = ptr_fmap 0 (iloops_fun n g) := idpath.

(** * 3. The long exact sequence *)

Section PiLES.
  Context `{Univalence} {F X Y : pType} (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}.

  (** The connecting map of the [n]-fold looped sequence: [Ω^n] of the
      ConnectingMap's [connecting_map i f : Ω Y ->* F], after [Ω^(n+1) Y] is
      unfolded to [Ω^n (Ω Y)]. From [n = 1] it is [ploops_fun] of a
      map, so it respects concatenation. *)
  Definition connecting_loops (n : nat) : iterated_loops (S n) Y ->* iterated_loops n F
    := iloops_fun n (connecting_map i f) o* iloops_unfold n Y.

  Example connecting_loops_zero (p : loops Y) : connecting_loops 0 p = connecting_map i f p
    := idpath.

  (** [Ω Y -> F -> X] and [Ω X -> Ω Y -> F] are purely exact
      (FiberSequence's [isexact_purely_fiberseq], ConnectingMap's
      [isexact_connect_R]), and so are their [n]-fold loops. *)
  Definition isexact_connecting_fiber (n : nat)
    : IsExact purely (connecting_loops n) (iloops_fun n i)
    := isexact_equiv_fiber purely _ _ (pequiv_iloops_unfold n Y)
         (E := @isexact_iterated_loops _ _ _ _ _ (isexact_purely_fiberseq (connect_fiberseq i f)) n).

  Definition isexact_connecting_base (n : nat)
    : IsExact purely (iloops_fun (S n) f) (connecting_loops n)
    := @isexact_equiv_i purely _ _ _ _ _ (iloops_fun n (ploops_fun f)) (iloops_fun (S n) f)
         (pequiv_iloops_unfold n X) (pequiv_iloops_unfold n Y)
         (phomotopy_path (iloops_unfold_natural n f)) (iloops_fun n (connecting_map i f))
         (@isexact_iterated_loops _ _ _ _ _ (isexact_connect_R i f) n).

  (** The connecting map [π_(n+1) Y ->* π_n F]. *)
  Definition pi_connecting_map (n : nat) : pi_pset (S n) Y ->* pi_pset n F
    := ptr_fmap 0 (connecting_loops n).

  Example pi_connecting_map_tr (n : nat) (p : iterated_loops (S n) Y)
    : pi_connecting_map n (tr p) = tr (connecting_loops n p) := idpath.

  (** The three exactness statements of each level, named after the
      space whose homotopy set sits in the middle. *)

  Definition isexact_pi_fiber (n : nat)
    : IsExact (Tr (-1)) (pi_connecting_map n) (pi_fmap n i)
    := @isexact_ptr_purely _ (-1) _ _ _ _ _ (isexact_connecting_fiber n).

  Definition isexact_pi_total (n : nat) : IsExact (Tr (-1)) (pi_fmap n i) (pi_fmap n f)
    := isexact_ptr_purely (-1) (iloops_fun n i) (iloops_fun n f).

  Definition isexact_pi_base (n : nat)
    : IsExact (Tr (-1)) (pi_fmap (S n) f) (pi_connecting_map n)
    := @isexact_ptr_purely _ (-1) _ _ _ _ _ (isexact_connecting_base n).

  Local Open Scope succ_scope.

  (** The sequence indexed by [N3]: at level [n], [Y], then [X], then
      [F], whose successor is [Y] at level [n + 1]. *)
  Definition pi_carrier (m : N3) : pType
    := match m with
       | (n, inl (inl (inl x))) => match x with end
       | (n, inl (inl (inr tt))) => pi_pset n Y
       | (n, inl (inr tt)) => pi_pset n X
       | (n, inr tt) => pi_pset n F
       end.

  Example pi_carrier_fiber (n : nat) : pi_carrier (n, inr tt) = pi_pset n F := idpath.

  Definition pi_les_fn (m : N3) : pi_carrier m.+1 ->* pi_carrier m.
  Proof.
    destruct m as [n [[[[] | []] | []] | []]].
    - exact (pi_fmap n f).
    - exact (pi_fmap n i).
    - exact (pi_connecting_map n).
  Defined. (* computes: pi_les_fn_fiber *)

  Example pi_les_fn_fiber (n : nat) : pi_les_fn (n, inr tt) = pi_connecting_map n := idpath.

  Definition Pi_les : LongExactSequence (Tr (-1)) N3.
  Proof.
    snapply (Build_LongExactSequence (Tr (-1)) N3 pi_carrier pi_les_fn).
    intros [n [[[[] | []] | []] | []]].
    - exact (isexact_pi_total n).
    - exact (isexact_pi_fiber n).
    - exact (isexact_pi_base n).
  Defined. (* computes: Pi_les_fn_total *)

  Example Pi_les_fn_total (n : nat) : les_fn Pi_les (n, inl (inr tt)) = pi_fmap n i
    := idpath.

End PiLES.
