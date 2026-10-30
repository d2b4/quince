(** The context [Γ × I], its ends, and the cofibration [(i = 0) ∨
    (i = 1)] on it. A point of [Γ × I] at [c] is a point [ρ] of [Γ] and
    a map [i : c → [1]], whose value [int_val i] is a dimension term in
    [c]. The cofibration [int_cof] holds along [f] when [i f] is an end,
    [0] or [1]; at a point of the restricted context [(Γ × I)|Φ] the
    term [i] itself is an end, its side [int_side], which restriction
    keeps ([int_side_mor]), so a natural line in [(Γ × I)|Φ] lies on
    one side ([int_side_line]). The end [e] of [Γ × I], [ρ ↦ (ρ, e)]
    ([ctx_end]), factors through [(Γ × I)|Φ] ([ctx_end_restr]), on the
    side [e].

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 7.3, page 24: [Φ (x, i) ≜ (i = 0) ∨ (i = 1)] on [Γ × I],
    and the step after (7.3), where by the axioms ax1 and ax2 a line in
    [(Γ × I)|Φ] has its interval coordinate [0] everywhere or [1]
    everywhere; here that holds because a natural line is determined by
    its generic point.

    Contents:
    1. The interval coordinate and the cofibration
    2. The side of a point
    3. The ends

    Layer: TypeTheory.
    Dependencies: PresheafCofType, KanFamily, CubicalSet, CubeCofibration,
    CubeSieve, CartesianCube, PresheafCwF, PresheafTypes; Categories
    Category, Functor, NaturalTransformation, Presheaf, Elements,
    Yoneda, RelativeKleisli; Hierarchy FinSets; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import FinSets.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  Yoneda RelativeKleisli.
From Quince.TypeTheory Require Import CartesianCube CubicalSet CubeSieve CubeCofibration
  PresheafTypes PresheafCwF PresheafCofType KanFamily.

Section IntervalCof.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation I := (cube_interval : Psh).

  (** * 1. The interval coordinate and the cofibration *)

  (** [Γ × I]. *)
  Definition ctx_int (Γ : Psh) : Psh := prod_presheaf cart_cube Γ I.

  Example ctx_int_ob (Γ : Psh) (c : cart_cube)
    : (ctx_int Γ c : Type) = (Γ c * hom c (cube 1))%type := idpath.

  (** The value of [i : c → [1]], a dimension term in [c]. *)
  Definition int_val {c : cart_cube} (i : hom c (cube 1)) : dim_term (rkl_ob c)
    := dim_subst (inl (inr tt) : dim_term 1) i.

  Example int_val_end (m : nat) (e : Bool)
    : int_val (c := cube m) (fun _ => inr e) = inr e := idpath.

  (** Whether a term is an end. *)
  Definition is_end {k : nat} (s : Fin k + Bool) : Bool
    := match s with inl _ => false | inr _ => true end.

  Example is_end_values
    : (is_end (inr true : dim_term 0) = true) * (is_end (inl (inr tt) : dim_term 1) = false)
    := (idpath, idpath).

  (** [(i = 0) ∨ (i = 1)]: the maps [f] along which [i f] is an end. *)
  Definition int_sieve {c : cart_cube} (i : hom c (cube 1)) : DSieve c.
  Proof.
    refine (Build_DSieve c (fun d f => is_end (int_val (cat_comp f i))) _).
    intros d d' g f. unfold int_val. rewrite <- (assoc g f i), !dim_subst_comp.
    destruct (dim_subst (dim_subst (inl (inr tt) : dim_term 1) i) f) as [k|e].
    - intro p. destruct (false_ne_true p).
    - intros _. reflexivity.
  Defined. (* data: [cof_at] of [int_cof] computes by it *)

  Lemma int_sieve_pull {c d : cart_cube} (u : hom d c) (i : hom c (cube 1))
    : ds_pull (int_sieve i) u = int_sieve (cat_comp u i).
  Proof.
    apply path_dsieve. intros d' f. exact (ap (fun g => is_end (int_val g)) (assoc f u i)^).
  Qed.

  (** [Φ] on [Γ × I]. *)
  Definition int_cof (Γ : Psh) : NatTrans (ctx_int Γ) cof_psh.
  Proof.
    snapply (Build_NatTrans _ _ (ctx_int Γ) cof_psh (fun c ρi => int_sieve (snd ρi))).
    intros c d u. apply path_forall; intro ρi. exact (int_sieve_pull u (snd ρi))^.
  Defined. (* data: the restricted context is computed with *)

  Example int_cof_at (Γ : Psh) (c : cart_cube) (ρ : Γ c) (i : hom c (cube 1))
    : cof_at (int_cof Γ) (c; (ρ, i)) = is_end (int_val (cat_comp (cat_id c) i)) := idpath.

  (** * 2. The side of a point *)

  (** At a point of [(Γ × I)|Φ], the end that [i] is. *)
  Definition int_side {Γ : Psh} {c : cart_cube} (z : Restr (ctx_int Γ) (int_cof Γ) c) : Bool
    := match int_val (snd z.1) with inl _ => false | inr e => e end.

  Lemma int_val_side {Γ : Psh} {c : cart_cube} (z : Restr (ctx_int Γ) (int_cof Γ) c)
    : int_val (snd z.1) = inr (int_side z).
  Proof.
    pose proof (El_cofc _ z.2) as p. change (is_end (int_val (cat_comp (cat_id c) (snd z.1)))
                                              = true) in p.
    rewrite (id_left (snd z.1)) in p. unfold int_side.
    destruct (int_val (snd z.1)) as [k|e].
    - destruct (false_ne_true p).
    - reflexivity.
  Qed.

  (** Restriction keeps the side. *)
  Lemma int_side_mor {Γ : Psh} {c d : cart_cube} (u : hom d c)
    (z : Restr (ctx_int Γ) (int_cof Γ) c)
    : int_side (@fmor _ _ (Restr (ctx_int Γ) (int_cof Γ)) c d u z) = int_side z.
  Proof.
    unfold int_side at 1.
    change (snd (fmor (Restr (ctx_int Γ) (int_cof Γ)) u z).1) with (cat_comp u (snd z.1)).
    unfold int_val. rewrite dim_subst_comp.
    change (dim_subst (inl (inr tt) : dim_term 1) (snd z.1)) with (int_val (snd z.1)).
    rewrite (int_val_side z). reflexivity.
  Qed.

  (** A natural line in [(Γ × I)|Φ] lies on the side of its generic
      point. *)
  Lemma int_side_line {Γ : Psh} {c : cart_cube}
    {x : GenEl (Γ := Restr (ctx_int Γ) (int_cof Γ)) c} (xn : IsNaturalEl x)
    (m : cart_cube) (f : hom m c)
    : int_side (x m f) = int_side (x c (cat_id c)).
  Proof.
    refine (ap (fun g => int_side (x m g)) (id_right f)^ @ _).
    refine (ap int_side (xn c m f (cat_id c))^ @ _).
    apply int_side_mor.
  Qed.

  (** * 3. The ends *)

  (** The end [e] of [Γ × I]: [ρ ↦ (ρ, e)]. *)
  Definition ctx_end (Γ : Psh) (e : Bool) : NatTrans Γ (ctx_int Γ).
  Proof.
    snapply (Build_NatTrans _ _ Γ (ctx_int Γ) (fun c ρ => (ρ, fun _ => inr e))).
    intros c d u. reflexivity.
  Defined. (* data: the ends of the Glue type are computed with *)

  Example ctx_end_value (Γ : Psh) (e : Bool) (m : nat) (ρ : Γ (cube m))
    : int_val (snd (ctx_end Γ e (cube m) ρ)) = inr e := idpath.

  (** It lands in [(Γ × I)|Φ]. *)
  Definition ctx_end_restr (Γ : Psh) (e : Bool) : NatTrans Γ (Restr (ctx_int Γ) (int_cof Γ)).
  Proof.
    snapply (Build_NatTrans _ _ Γ (Restr (ctx_int Γ) (int_cof Γ))
               (fun c ρ => (ctx_end Γ e c ρ;
                            (El_cofc (cof_at (int_cof Γ) (c; ctx_end Γ e c ρ)))^-1 idpath))).
    1: exact _.
    intros c d u. apply path_forall; intro ρ.
    assert (hp : forall b, IsHProp (El (cofc b)))
      by (intro b; exact (istrunc_equiv_istrunc _ (El_cofc b)^-1)).
    apply path_sigma_hprop. reflexivity.
  Defined. (* data: the ends of the Glue type are computed with *)

  Lemma ctx_end_restr_incl (Γ : Psh) (e : Bool)
    : nattrans_comp (ctx_end_restr Γ e) (psh_restrict_incl U El cofc El_cofc _ (int_cof Γ))
      = ctx_end Γ e.
  Proof. apply path_nattrans; intro c. reflexivity. Qed.

  Example int_side_end (Γ : Psh) (e : Bool) (c : cart_cube) (ρ : Γ c)
    : int_side (ctx_end_restr Γ e c ρ) = e := idpath.

End IntervalCof.
