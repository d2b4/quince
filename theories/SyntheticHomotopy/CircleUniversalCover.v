(** The universal cover of the circle. It is the family of the descent
    data [(Int, int_succ)] (SyntheticHomotopy/CircleDescent), which is
    the kernel's [Circle_code]. The kernel's encode–decode makes
    [base = x] equivalent to its fibre over [x] ([equiv_circle_cover]),
    so its total space is contractible
    ([contr_circle_cover_total]): the universal cover is the
    identity family of [base]. Its fibres are sets, its sections are the
    fixed points of [int_succ], of which there are none
    ([circle_cover_no_sections]), and [loop] is not the constant loop
    ([loop_neq_idpath]).

    Adapted from agda-unimath (commit 75518656), module
    synthetic-homotopy-theory.universal-cover-circle
    ([is-set-universal-cover-circle], [is-torsorial-universal-cover-circle],
    [equiv-universal-cover-circle],
    [is-nontrivial-loop-dependent-universal-property-circle]); Fredrik
    Bakke, Egbert Rijke, Vojtěch Štěpančík and the agda-unimath
    contributors. Upstream proves the total space contractible first
    and derives the encode–decode; here the kernel's encode–decode
    ([Circle_encode], [Circle_encode_isequiv], Spaces/Circle) comes
    first and contractibility follows. Upstream states each result for
    any free loop with the dependent universal property; here the
    circle is the kernel's [Circle].

    Contents:
    1. The universal cover and paths from [base]
    2. Fibres, sections and the loop

    Layer: SyntheticHomotopy.

    Provenance: agda-unimath; module
    synthetic-homotopy-theory.universal-cover-circle
    (`is-set-universal-cover-circle`, `is-torsorial-universal-cover-circle`,
    `equiv-universal-cover-circle`,
    `is-nontrivial-loop-dependent-universal-property-circle`); commit
    75518656f287c203b41cb7f71df46e02b987a084; 633 upstream lines; reproved.

    License: MIT; adapted from agda-unimath, whose notice is kept
    verbatim in docs/sources/licenses/agda-unimath.md. *)

From HoTT Require Import Basics Types Spaces.Circle Spaces.Int.
From Quince.SyntheticHomotopy Require Import CircleDescent CircleSections.

Section UniversalCover.

  Context `{Univalence}.

  (** * 1. The universal cover and paths from [base] *)

  Definition circle_cover : Circle -> Type
    := circle_family circle_descent_data_int.

  Example circle_cover_code : circle_cover = Circle_code
    := idpath.

  Example circle_cover_base : circle_cover base = Int
    := idpath.

  (** Paths from [base] to [x] are the points of the fibre over [x]. *)
  Definition equiv_circle_cover (x : Circle) : (base = x) <~> circle_cover x
    := Build_Equiv _ _ (Circle_encode x) (Circle_encode_isequiv x).

  Example equiv_circle_cover_idpath : equiv_circle_cover base idpath = zero
    := idpath.

  (** The total space of the universal cover is contractible. *)
  Instance contr_circle_cover_total : Contr {x : Circle & circle_cover x}
    := contr_equiv' {x : Circle & base = x}
         (equiv_functor_sigma_id equiv_circle_cover).

  (** * 2. Fibres, sections and the loop *)

  Instance ishset_circle_cover (x : Circle) : IsHSet (circle_cover x)
    := istrunc_equiv_istrunc (base = x) (equiv_circle_cover x).

  Lemma int_succ_neq (z : Int) : int_succ z <> z.
  Proof.
    intro h.
    pose proof (ap (fun w => int_add (int_neg z) w) h) as h'; cbn beta in h'.
    rewrite int_add_succ_r, int_add_neg_l in h'.
    discriminate h'.
  Qed.

  (** The universal cover has no section: a section would be a fixed
      point of [int_succ]. *)
  Lemma circle_cover_no_sections : (forall x, circle_cover x) -> Empty.
  Proof.
    intro s.
    destruct ((equiv_circle_sections_fixed_points circle_descent_data_int)^-1 s)
      as [z h].
    exact (int_succ_neq z h).
  Qed.

  (** The loop of the circle is not the constant loop. *)
  Lemma loop_neq_idpath : loop <> idpath base.
  Proof.
    intro h.
    apply (int_succ_neq zero).
    refine ((transport_Circle_code_loop zero)^ @ _).
    exact (ap (fun q => Circle_encode base q) h).
  Qed.

End UniversalCover.
