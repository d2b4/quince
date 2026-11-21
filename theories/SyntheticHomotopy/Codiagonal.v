(** The codiagonal of a map. For [f : A -> B] the codiagonal
    [codiagonal_map f : Pushout f f -> B] is the map out of the pushout of
    [f] along itself given by the identity on both legs and the trivial
    homotopy. Its fibre over [b] is the suspension of the fibre of [f]
    over [b] ([equiv_hfiber_codiagonal]); so the codiagonal is an
    equivalence exactly when every fibre of [f] has a contractible
    suspension ([isequiv_codiagonal_iff]).

    The fibres are computed by writing the pushout of [f] along itself
    as the pushout of the map [{b : B & hfiber f b} -> {b : B & Unit}]
    along itself, which the kernel's [equiv_sigma_pushout] turns into
    [{b : B & Susp (hfiber f b)}]; over this the codiagonal is the first
    projection ([codiag_sigma_pr1]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.codiagonals-of-maps ([codiagonal-map],
    [equiv-fiber-codiagonal-map-suspension-fiber]); Fredrik Bakke,
    Egbert Rijke, Tom de Jong and the agda-unimath contributors. Upstream computes the
    fibre by descent for the pushout; here it is computed through the
    kernel's [equiv_sigma_pushout].

    Contents:
    1. The codiagonal
    2. The pushout over the fibres
    3. The fibres of the codiagonal

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.codiagonals-of-maps (`codiagonal-map`,
    `equiv-fiber-codiagonal-map-suspension-fiber`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 157 upstream lines; adapted.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types HFiber Colimits.Pushout.
From Quince.Hierarchy Require Import Suspension.
From Quince.SyntheticHomotopy Require Import SuspensionFunctor.

(** * 1. The codiagonal *)

Definition codiagonal_map {A B : Type} (f : A -> B) : Pushout f f -> B
  := Pushout_rec B idmap idmap (fun _ => idpath).

Example codiagonal_pushl {A B : Type} (f : A -> B) (b : B) : codiagonal_map f (pushl b) = b
  := idpath.

Example codiagonal_pushr {A B : Type} (f : A -> B) (b : B) : codiagonal_map f (pushr b) = b
  := idpath.

Definition codiagonal_beta_pglue {A B : Type} (f : A -> B) (a : A)
  : ap (codiagonal_map f) (pglue a) = idpath
  := Pushout_rec_beta_pglue _ _ _ _ a.

Section CodiagonalFibres.
  Context {A B : Type} (f : A -> B).

  (** * 2. The pushout over the fibres *)

  (** The span [f, f] is equivalent to the span of the maps
      [{b : B & hfiber f b} -> {b : B & Unit}] over [B]. *)
  Definition codiag_sigma_pushout
    : Pushout (functor_sigma (Q := fun _ : B => Unit) idmap (fun b => const_tt (hfiber f b)))
              (functor_sigma (Q := fun _ : B => Unit) idmap (fun b => const_tt (hfiber f b)))
      <~> Pushout f f.
  Proof.
    snapply equiv_pushout.
    - exact (equiv_inverse (equiv_fibration_replacement f)).
    - exact (equiv_sigma_contr (fun _ : B => Unit)).
    - exact (equiv_sigma_contr (fun _ : B => Unit)).
    - intros [b [a p]]; exact p^.
    - intros [b [a p]]; exact p^.
  Defined. (* data: the equivalence *)

  (** The pushout of [f] along itself is the total space of the
      suspensions of the fibres of [f]. *)
  Definition codiag_sigma : {b : B & Susp (hfiber f b)} <~> Pushout f f
    := codiag_sigma_pushout oE equiv_sigma_pushout _ _ _ _ _.

  Example codiag_sigma_north (b : B) : codiag_sigma (b; North) = pushl b
    := idpath.

  (** Over [codiag_sigma] the codiagonal is the first projection. *)
  Definition codiag_sigma_pr1 (x : {b : B & Susp (hfiber f b)})
    : codiagonal_map f (codiag_sigma x) = x.1.
  Proof.
    destruct x as [b s]. revert s.
    snapply Susp_ind; [reflexivity | reflexivity | ].
    intro x.
    refine (transport_paths_Fl (f := fun y => codiagonal_map f (codiag_sigma (b; y))) _ _ @ _).
    apply moveR_Vp. rewrite concat_p1. symmetry.
    rewrite (ap_compose (exist (fun b => Susp (hfiber f b)) b)
               (fun z => codiagonal_map f (codiag_sigma z)) (merid x)).
    rewrite (ap_exist (fun b => Susp (hfiber f b)) b _ _ (merid x)).
    unfold codiag_sigma; cbn [equiv_fun equiv_compose'].
    rewrite (ap_compose (fun z => codiag_sigma_pushout (Pushout.esp1 _ _ _ _ _ z))
               (codiagonal_map f)).
    rewrite (ap_compose (Pushout.esp1 _ _ _ _ _) codiag_sigma_pushout).
    rewrite (Pushout.esp1_beta_pglue (hfiber f) (fun _ : B => Unit) (fun _ : B => Unit)
               (fun b0 : B => const_tt (hfiber f b0)) (fun b0 : B => const_tt (hfiber f b0)) b x).
    unfold codiag_sigma_pushout.
    rewrite (equiv_pushout_pglue _ _ _ _ _ (b; x)).
    rewrite !ap_pp, codiagonal_beta_pglue.
    destruct x as [a p]; destruct p; reflexivity.
  Qed.

  (** * 3. The fibres of the codiagonal *)

  Definition equiv_hfiber_codiagonal (b : B)
    : Susp (hfiber f b) <~> hfiber (codiagonal_map f) b
    := equiv_sigma_contr _ oE hfiber_compose codiag_sigma (codiagonal_map f) b
       oE equiv_hfiber_homotopic pr1 (codiagonal_map f o codiag_sigma)
            (fun x => (codiag_sigma_pr1 x)^) b
       oE hfiber_fibration b (fun b => Susp (hfiber f b)).

  (** The north pole of the fibre over [f a] is [pushl (f a)]. *)
  Example equiv_hfiber_codiagonal_north (a : A)
    : (equiv_hfiber_codiagonal (f a) North).1 = pushl (f a)
    := idpath.

  Definition isequiv_codiagonal_iff
    : IsEquiv (codiagonal_map f) <-> (forall b, Contr (Susp (hfiber f b))).
  Proof.
    split.
    - intros e b. exact (contr_equiv' _ (equiv_hfiber_codiagonal b)^-1).
    - intro c. apply isequiv_contr_map; intro b.
      exact (contr_equiv' _ (equiv_hfiber_codiagonal b)).
  Qed.

End CodiagonalFibres.
