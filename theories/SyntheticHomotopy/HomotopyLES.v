(** The long exact sequence of homotopy groups of a fibre sequence. For
    a purely exact [F -> X -> Y] (the kernel's [IsExact purely], [F] the
    fibre of [f : X ->* Y]), the iterated loop maps [iloops_fun n i],
    [iloops_fun n f] are purely exact again; with the connecting maps
    [connecting_loops n : Ω^(n+1) Y ->* Ω^n F], [Ω^n] of the kernel's
    [connecting_map i f] after unfolding [Ω^(n+1) Y] to [Ω^n (Ω Y)],
    the truncated sequence
    [... -> π_(n+1) Y -> π_n F -> π_n X -> π_n Y -> ... -> π_0 Y] is
    exact as pointed sets at every place, [Pi_les]. Its maps as group
    homomorphisms are SyntheticHomotopy/HomotopyLESGroups.

    Re-proved from Coq-HoTT Homotopy.HomotopyGroup (section [PiLES]:
    [pi_carrier], [pi_connecting_map], [pi_les_fn], [Pi_les],
    [isexact_pi_fiber], [isexact_pi_total], [isexact_pi_base]) over the
    kernel's Homotopy.ExactSequence ([isexact_loops], [connecting_map],
    [isexact_connect_R], [isexact_ptr_purely], [isexact_equiv_i],
    [isexact_equiv_fiber]). Upstream transports the kernel's
    [Pi_les_pset] along pointed equivalences, its connecting map at
    level [n] the kernel's connecting map of the [n]-fold looped
    sequence; here the sequence is built on Quince's [pi_fmap]
    directly, and the connecting map is the [n]-fold loops of the one
    at level [0], so that it is a loop map from [n = 1] on. Each
    exactness is moved from the kernel's by a pointed homotopy or
    equivalence, so that no declaration of WildCat is named: the
    kernel's action of [loops] and of [pTr 0] on a pointed map agrees
    with [ploops_fun] and [ptr0_fmap] pointwise by reflexivity.

    Contents:
    1. Iterated loops of a fibre sequence
    2. Truncation
    3. The long exact sequence

    Layer: SyntheticHomotopy.
    Dependencies: Hierarchy PointedTrunc; SyntheticHomotopy
    LoopsFunctor, HomotopyGroup; HoTT Basics, Types, Pointed,
    Truncations, Modalities, Homotopy.ExactSequence,
    Homotopy.SuccessorStructure.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Pointed.Core Pointed.Loops Pointed.pEquiv
  Truncations.Core Modalities.Identity Homotopy.ExactSequence Homotopy.SuccessorStructure.
From Quince.Hierarchy Require Import PointedTrunc.
From Quince.SyntheticHomotopy Require Import LoopsFunctor HomotopyGroup.

Local Open Scope pointed_scope.

(** * 1. Iterated loops of a fibre sequence *)

(** [ploops_fun g] is the kernel's action of [loops] on [g], written out:
    the same function, and the same pointing path once [g]'s is reduced. *)
Definition ploops_fun_kernel {A B : pType} (g : A ->* B)
  : ploops_fun g ==* Build_pMap (fun p : loops A => (point_eq g)^ @ (ap g p @ point_eq g))
      (whiskerL (point_eq g)^ (concat_1p (point_eq g)) @ concat_Vp (point_eq g)).
Proof.
  snapply Build_pHomotopy.
  - intro p. reflexivity.
  - pointed_reduce. reflexivity.
Defined. (* computes: ploops_fun_kernel_apply *)

Example ploops_fun_kernel_apply {A B : pType} (g : A ->* B) (p : loops A)
  : ploops_fun_kernel g p = idpath := idpath.

Section Loops.
  Context {F X Y : pType} (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}.

  Global Instance isexact_iloops (n : nat) : IsExact purely (iloops_fun n i) (iloops_fun n f).
  Proof.
    induction n as [| n IH]; [exact _ |].
    pose proof (isexact_loops (iloops_fun n i) (iloops_fun n f)) as E.
    exact (@isexact_homotopic_i purely _ _ _ _ _ (ploops_fun_kernel _) _
             (@isexact_homotopic_f purely _ _ _ _ _ _ (ploops_fun_kernel _) E)).
  Defined. (* computes: isexact_iloops_zero *)

  Example isexact_iloops_zero
    : @cx_isexact _ _ _ _ _ _ (isexact_iloops 0) = cx_isexact := idpath.

End Loops.

(** * 2. Truncation *)

(** [pTr 0] on a pointed map; [pi_fmap n g] is [ptr0_fmap (iloops_fun n g)]. *)
Definition ptr0_fmap {A B : pType} (g : A ->* B) : pTr 0 A ->* pTr 0 B
  := Build_pMap (Trunc_rec (fun a => tr (g a) : pTr 0 B)) (ap tr (point_eq g)).

Example ptr0_fmap_tr {A B : pType} (g : A ->* B) (a : A) : ptr0_fmap g (tr a) = tr (g a)
  := idpath.

Example pi_fmap_ptr0_fmap (n : nat) {A B : pType} (g : A ->* B)
  : pi_fmap n g = ptr0_fmap (iloops_fun n g) := idpath.

(** Truncating a fibre sequence gives a sequence of pointed sets exact
    in the sense of [Tr (-1)]: what goes to the point is merely in the
    image. *)
Global Instance isexact_ptr0_fmap `{Univalence} {A B C : pType} (g : A ->* B) (h : B ->* C)
  `{IsExact purely A B C g h} : IsExact (Tr (-1)) (ptr0_fmap g) (ptr0_fmap h).
Proof.
  pose proof (isexact_ptr_purely (-1) g h) as E.
  refine (@isexact_homotopic_i _ _ _ _ _ _ (phomotopy_homotopy_hset _) _
            (@isexact_homotopic_f _ _ _ _ _ _ _ (phomotopy_homotopy_hset _) E));
    intro x; strip_truncations; reflexivity.
Defined. (* data: an exactness witness, as the kernel's are *)

(** * 3. The long exact sequence *)

Section PiLES.
  Context `{Univalence} {F X Y : pType} (i : F ->* X) (f : X ->* Y) `{IsExact purely F X Y i f}.

  (** The connecting map of the [n]-fold looped sequence: [Ω^n] of the
      kernel's [connecting_map i f : Ω Y ->* F], after [Ω^(n+1) Y] is
      unfolded to [Ω^n (Ω Y)]. From [n = 1] it is [ploops_fun] of a
      map, so it respects concatenation. *)
  Definition connecting_loops (n : nat) : iterated_loops (S n) Y ->* iterated_loops n F
    := iloops_fun n (connecting_map i f) o* iloops_unfold n Y.

  Example connecting_loops_zero (p : loops Y) : connecting_loops 0 p = connecting_map i f p
    := idpath.

  (** [Ω Y -> F -> X] and [Ω X -> Ω Y -> F] are purely exact (the
      kernel's [isexact_purely_fiberseq], [isexact_connect_R]), and so
      are their [n]-fold loops. *)
  Definition isexact_connecting_fiber (n : nat)
    : IsExact purely (connecting_loops n) (iloops_fun n i)
    := isexact_equiv_fiber purely _ _ (pequiv_iloops_unfold n Y)
         (E := @isexact_iloops _ _ _ _ _ (isexact_purely_fiberseq (connect_fiberseq i f)) n).

  Definition isexact_connecting_base (n : nat)
    : IsExact purely (iloops_fun (S n) f) (connecting_loops n)
    := @isexact_equiv_i purely _ _ _ _ _ (iloops_fun n (ploops_fun f)) (iloops_fun (S n) f)
         (pequiv_iloops_unfold n X) (pequiv_iloops_unfold n Y)
         (phomotopy_path (iloops_unfold_natural n f)) (iloops_fun n (connecting_map i f))
         (@isexact_iloops _ _ _ _ _
            (@isexact_homotopic_i purely _ _ _ _ _ (ploops_fun_kernel f) _
               (isexact_connect_R i f)) n).

  (** The connecting map [π_(n+1) Y ->* π_n F]. *)
  Definition pi_connecting_map (n : nat) : pi_pset (S n) Y ->* pi_pset n F
    := ptr0_fmap (connecting_loops n).

  Example pi_connecting_map_tr (n : nat) (p : iterated_loops (S n) Y)
    : pi_connecting_map n (tr p) = tr (connecting_loops n p) := idpath.

  (** The three exactness statements of each level, named after the
      space whose homotopy set sits in the middle. *)

  Definition isexact_pi_fiber (n : nat)
    : IsExact (Tr (-1)) (pi_connecting_map n) (pi_fmap n i)
    := @isexact_ptr0_fmap _ _ _ _ _ _ (isexact_connecting_fiber n).

  Definition isexact_pi_total (n : nat) : IsExact (Tr (-1)) (pi_fmap n i) (pi_fmap n f)
    := isexact_ptr0_fmap (iloops_fun n i) (iloops_fun n f).

  Definition isexact_pi_base (n : nat)
    : IsExact (Tr (-1)) (pi_fmap (S n) f) (pi_connecting_map n)
    := @isexact_ptr0_fmap _ _ _ _ _ _ (isexact_connecting_base n).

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
