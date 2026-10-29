(** The partial filler of [adjust_com]. Given a Kan structure [KP] on a
    type [A] over [Γ] restricted to [Γ, φ], and a composition problem
    over a line [x] of [Γ], the line restricted along [lift F] lies in
    [φ] at every map [F] where [∀z. φ] holds, so the restricted problem
    lifts to [Γ, φ] and [KP] composes it from [r] to any name. Read at
    each map [g] of [[n + 1]] whose weakening lies in [∀z. φ], at the name
    [g] gives the last name, these composites form a tube over [x] on
    [∀z. φ], natural in [g], that agrees with the problem's tube and its
    cap.

    Original, following Angiuli, Brunerie, Coquand, Harper, Hou and
    Licata, "Syntax and models of Cartesian cubical type theory", MSCS
    31(4) (2021), section 2.7, page 443: [adjust_com] adds the face
    [β ↦ z'. pcom^{z:r→z'}] of the partial composition structure to the
    tube. There [β] is a cofibration of the context under which the
    whole line lies; here it is [∀z. φ] along the line.

    Contents:
    1. The lifted problem
    2. The partial filler

    Layer: TypeTheory.
    Dependencies: GlueEquivFam, GlueEquivLift, GlueUnglueNat,
    PresheafCofType, KanPiApp, KanCoe, KanFill, KanStructure, KanFamily,
    CubeCofibration, CubeSieve, CartesianCube, PresheafCwF,
    PresheafTypes, CwF; Categories Category, Functor,
    NaturalTransformation, Presheaf, Elements, RelativeKleisli; HoTT
    Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor NaturalTransformation Presheaf Elements
  RelativeKleisli.
From Quince.TypeTheory Require Import CwF PresheafTypes PresheafCwF CartesianCube CubeSieve
  CubeCofibration KanFamily KanStructure KanFill KanPiApp KanCoe PresheafCofType GlueUnglueNat
  GlueEquivLift GlueEquivFam.

Section KanAdjustFill.

  Context `{Funext} (U : HSet) (El : U -> HSet)
    (cofc : Bool -> U) (El_cofc : forall b : Bool, El (cofc b) <~> (b = true)).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).
  Local Notation M := (psh_cwf U El cart_cube).
  Local Notation Ty := (cwf_ty M).
  Local Notation Restr := (psh_restrict U El cofc El_cofc).
  Local Notation incl := (psh_restrict_incl U El cofc El_cofc).
  Local Notation cof_lift := (cof_lift U El cofc El_cofc).
  Local Notation pfam_lift := (pfam_lift U El cofc El_cofc).

  #[local] Instance ishprop_El_cofc_adj (b : Bool) : IsHProp (El (cofc b))
    := istrunc_equiv_istrunc _ (El_cofc b)^-1.

  (** [g] is its last name instantiated in the lift of its weakening. *)
  Lemma line_at_name_lift {n : nat} {m : cart_cube} (g : hom m (cube (S n)))
    : cat_comp (line_at_name g) (cube_lift (cat_comp g (cube_wk n))) = g.
  Proof.
    apply path_forall. intros [i|[]]; [|reflexivity].
    cbn. destruct (g (inl i)) as [l|c]; reflexivity.
  Qed.

  Section Problem.

    (* One [Context] command (pitfalls, "Universes"). *)
    Context {Γ : Psh} (φ : NatTrans Γ cof_psh) {A : Ty Γ}
      (KP : KanStr (psh_ty_mor U El cart_cube (incl Γ φ) A))
      {n : nat} {x : GenEl (Γ := Γ) (cube (S n))} (xn : IsNaturalEl x)
      (r : dim_term n) (β : DSieve (cube n)) (t : Tube A x β) (b : Cap A x r)
      (a : PAgree (A := A) t b).

    Local Notation AP := (psh_ty_mor U El cart_cube (incl Γ φ) A).
    Local Notation Sx := (ds_forall (cof_sieve φ xn)).

    (** * 1. The lifted problem *)

    (** At [F] in [∀z. φ], the line [x ∘ lift F] in [Γ, φ]. *)
    Definition adj_line {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      : GenEl (Γ := Restr Γ φ) (cube (S (rkl_ob m)))
      := cof_lift φ xn (cube_lift F) p.

    Example adj_line_value {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      (l : cart_cube) (g : hom l (cube (S (rkl_ob m))))
      : (adj_line F p l g).1 = x l (cat_comp g (cube_lift F))
      := idpath.

    Definition adj_tube {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      : Tube AP (adj_line F p) (ds_pull β F).
    Proof.
      refine (pfam_mono (A := AP) _ (pfam_lift φ xn t (cube_lift F) p)).
      intros l f q. change (ds_mem β (cat_comp (cat_comp f (cube_wk _)) F) = true) in q.
      change (ds_mem β (cat_comp (cat_comp f (cube_lift F)) (cube_wk n)) = true).
      refine (transport (fun z => ds_mem β z = true) _ q).
      exact ((assoc _ _ _)^ @ ap (cat_comp f) (cube_lift_wk F)^ @ assoc _ _ _).
    Defined. (* data: the lifted tube is composed *)

    (** Its values are the tube's along [lift F]. *)
    Example adj_tube_value {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      (l : cart_cube) (f : hom l (cube (S (rkl_ob m))))
      (q : ds_holds (ds_pull (ds_pull β F) (cube_wk _)) f)
      (q' : ds_holds (ds_pull β (cube_wk n)) (cat_comp f (cube_lift F)))
      : (adj_tube F p).1 l f q = t.1 l (cat_comp f (cube_lift F)) q'.
    Proof. exact (ap (t.1 l _) (path_ishprop _ _)). Qed.

    Definition adj_cap {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      : Cap AP (adj_line F p) (dim_subst r F).
    Proof.
      refine (pfam_mono (A := AP) _ (pfam_lift φ xn b (cube_lift F) p)).
      intros l f q. exact (transport (fun S => ds_holds S f) (cap_sieve_pull F r)^ q).
    Defined. (* data: the lifted cap is composed *)

    Example adj_cap_value {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      (l : cart_cube) (f : hom l (cube (S (rkl_ob m))))
      (q : ds_holds (cap_sieve _ (dim_subst r F)) f)
      (q' : ds_holds (cap_sieve n r) (cat_comp f (cube_lift F)))
      : (adj_cap F p).1 l f q = b.1 l (cat_comp f (cube_lift F)) q'.
    Proof. exact (ap (b.1 l _) (path_ishprop _ _)). Qed.

    Lemma adj_agree {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      : PAgree (A := AP) (adj_tube F p) (adj_cap F p).
    Proof. intros l f q q'. apply a. Qed.

    (** [KP]'s composite of the lifted problem from [r F] to [s]. *)
    Definition adj_comp {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      (s : dim_term (rkl_ob m)) : Cap AP (adj_line F p) s
      := kan_comp KP (adj_line F p) (isnaturalel_cof_lift U El cofc El_cofc φ xn _ p)
           (dim_subst r F) s (ds_pull β F) (adj_tube F p) (adj_cap F p) (adj_agree F p).

    Example adj_comp_value {m : cart_cube} (F : hom m (cube n)) (p : ds_holds Sx F)
      (s : dim_term (rkl_ob m))
      : adj_comp F p s
        = kan_comp KP (adj_line F p) (isnaturalel_cof_lift U El cofc El_cofc φ xn _ p)
            (dim_subst r F) s (ds_pull β F) (adj_tube F p) (adj_cap F p) (adj_agree F p)
      := idpath.

    (** * 2. The partial filler *)

    (** At [g], the composite at [g ∘ wk] to [g]'s last name, read at
        that name. *)
    Definition pfill_val {m : cart_cube} (g : hom m (cube (S n)))
      (p : ds_holds (ds_pull Sx (cube_wk n)) g) : El (cpsh_ob A (m; x m g))
      := transport (fun w => El (cpsh_ob A (m; w))) (ap (x m) (line_at_name_lift g))
           ((adj_comp (cat_comp g (cube_wk n)) p (dim_subst (dim_last n) g)).1 m
              (line_at_name g) (cap_inst_holds _)).

    Example pfill_val_value {m : cart_cube} (g : hom m (cube (S n)))
      (p : ds_holds (ds_pull Sx (cube_wk n)) g)
      : elv (pfill_val g p)
        = elv ((adj_comp (cat_comp g (cube_wk n)) p (dim_subst (dim_last n) g)).1 m
                 (line_at_name g) (cap_inst_holds _))
      := elv_transport (fun w => cpsh_ob A (m; w)) _ _.

    (** The composite at [g0 F] to [s g0] is the composite at [F] to [s]
        restricted along [g0]. *)
    Lemma adj_comp_restrict {m k : cart_cube} (g0 : hom k m) (F : hom m (cube n))
      (F' : hom k (cube n)) (p : ds_holds Sx F) (p' : ds_holds Sx F') (eF : cat_comp g0 F = F')
      (s : dim_term (rkl_ob m)) (s' : dim_term (rkl_ob k)) (es : dim_subst s g0 = s')
      (l : cart_cube) (f : hom l (cube (S (rkl_ob k))))
      (h : ds_holds (cap_sieve _ (dim_subst s g0)) f) (h' : ds_holds (cap_sieve _ s') f)
      : elv ((adj_comp F' p' s').1 l f h') = elv ((cap_restrict g0 (adj_comp F p s)).1 l f h).
    Proof.
      refine (_ @ ap (fun c => elv (c.1 l f h)) (kan_comp_uniform KP g0 (adj_line F p)
                  (isnaturalel_cof_lift U El cofc El_cofc φ xn _ p) (dim_subst r F) s
                  (ds_pull β F) (adj_tube F p) (adj_cap F p) (adj_agree F p))).
      assert (QF : forall (l0 : cart_cube) (f0 : hom l0 (cube (S (rkl_ob k)))),
                 cat_comp (cat_comp f0 (cube_lift g0)) (cube_lift F) = cat_comp f0 (cube_lift F')).
      { intros l0 f0. refine ((assoc f0 _ _)^ @ ap (cat_comp f0) _).
        exact ((cube_lift_comp g0 F)^ @ ap cube_lift eF). }
      unshelve refine (kan_comp_elv KP _ _ _ _ es _ _ _ _ _ _ _ _ _ l f h h').
      - intros l0 f0. apply path_sigma_hprop. exact (ap (x l0) (QF l0 f0)).
      - exact ((dim_subst_comp r g0 F)^ @ ap (dim_subst r) eF).
      - exact ((ap10 (ds_pull_comp _ _ _ F g0) β)^ @ ap (ds_pull β) eF).
      - intros l0 f0 u u'. exact (elv_pfam (t : PFam A x (ds_pull β (cube_wk n))) (QF l0 f0)^ _ _).
      - intros l0 f0 u u'. exact (elv_pfam (b : PFam A x (cap_sieve n r)) (QF l0 f0)^ _ _).
    Qed.

    Lemma pfill_mor {m k : cart_cube} (g0 : hom k m) (g : hom m (cube (S n)))
      (g' : hom k (cube (S n))) (p : ds_holds (ds_pull Sx (cube_wk n)) g)
      (p' : ds_holds (ds_pull Sx (cube_wk n)) g') (e0 : fmor Γ g0 (x m g) = x k g')
      (q : cat_comp g0 g = g')
      : cpsh_mor A (a := (m; x m g)) (b := (k; x k g')) (g0; e0) (pfill_val g p)
        = pfill_val g' p'.
    Proof.
      apply elv_inj.
      pose (F := cat_comp g (cube_wk n)).
      pose (c := adj_comp F p (dim_subst (dim_last n) g)).
      pose (eR := isnaturalel_cof_lift U El cofc El_cofc φ xn (cube_lift F) p m k g0
                    (line_at_name g)).
      pose (Q0 := (assoc g0 _ _)^ @ ap (cat_comp g0) (line_at_name_lift g) @ q
                  : cat_comp (cat_comp g0 (line_at_name g)) (cube_lift F) = g').
      refine ((elv_cpsh_mor_incl U El cofc El_cofc A (g0; eR) (ap (x m) (line_at_name_lift g))
                 (ap (x k) Q0) (g0; e0) idpath
                 (elv_transport (fun w => cpsh_ob A (m; w)) _ _)^)^ @ _).
      refine (ap elv (c.2 m k g0 (line_at_name g) _ (cap_inst_holds _)
                        (ds_closed (cap_sieve _ _) g0 (line_at_name g) (cap_inst_holds _))
                        eR idpath) @ _).
      assert (es : dim_subst (dim_subst (dim_last n) g) g0 = dim_subst (dim_last n) g')
        by exact ((dim_subst_comp _ g0 g)^ @ ap (dim_subst (dim_last n)) q).
      pose (hh := transport (fun s => ds_holds (cap_sieve _ s) (line_at_name g')) es^
                    (cap_inst_holds _)).
      refine (elv_pfam (c : PFam AP (adj_line F p) (cap_sieve _ _)) (line_at_name_mor g0 g g' q)^ _
                (transport (fun S => ds_holds S (line_at_name g')) (cap_sieve_pull g0 _)^ hh)
              @ _).
      refine ((adj_comp_restrict g0 F (cat_comp g' (cube_wk n)) p p'
                 (assoc g0 g (cube_wk n) @ ap (fun z => cat_comp z (cube_wk n)) q) _ _ es
                 k (line_at_name g') hh (cap_inst_holds _))^ @ _).
      exact (elv_transport (fun w => cpsh_ob A (k; w)) _ _)^.
    Qed.

    (** The partial filler, a tube over [x] on [∀z. φ]. *)
    Definition pfill : Tube A x Sx.
    Proof.
      exists (fun m g p => pfill_val g p).
      intros m k g0 g g' p p' e0 q. exact (pfill_mor g0 g g' p p' e0 q).
    Defined. (* data: the filler extends the tube *)

    Example pfill_value {m : cart_cube} (g : hom m (cube (S n)))
      (p : ds_holds (ds_pull Sx (cube_wk n)) g)
      : pfill.1 m g p = pfill_val g p
      := idpath.

    (** It agrees with the tube, as [KP]'s composite does with the lifted tube. *)
    Lemma pfill_tube : PAgree (A := A) t pfill.
    Proof.
      intros m g h p. apply elv_inj.
      pose (F := cat_comp g (cube_wk n)).
      assert (hb : ds_holds (ds_pull (ds_pull β F) (cube_wk _)) (line_at_name g)).
      { change (ds_mem β (cat_comp (cat_comp (line_at_name g) (cube_wk _)) F) = true).
        refine (transport (fun z => ds_mem β z = true) _ h).
        exact ((ap (fun z => cat_comp z F) (dim_inst_wk _ _) @ id_left F)^). }
      refine (elv_pfam (t : PFam A x (ds_pull β (cube_wk n))) (line_at_name_lift g)^ h _ @ _).
      refine (ap elv (kan_comp_tube KP (adj_line F p) _ _ _ _ (adj_tube F p) (adj_cap F p)
                        (adj_agree F p) m (line_at_name g) hb (cap_inst_holds _)) @ _).
      exact (elv_transport (fun w => cpsh_ob A (m; w)) _ _)^.
    Qed.

    (** It agrees with the cap, as [KP]'s composite does with the lifted cap. *)
    Lemma pfill_cap : PAgree (A := A) b pfill.
    Proof.
      intros m g h p. apply elv_inj.
      pose (F := cat_comp g (cube_wk n)).
      assert (hc : ds_holds (cap_sieve _ (dim_subst r F)) (line_at_name g)).
      { apply (snd (ds_holds_eq _ _ _)). apply (fst (ds_holds_eq _ _ _)) in h.
        refine (h @ _). destruct r as [i|c]; [|reflexivity]. cbn.
        destruct (g (inl i)); reflexivity. }
      refine (elv_pfam (b : PFam A x (cap_sieve n r)) (line_at_name_lift g)^ h _ @ _).
      refine (ap elv (kan_comp_cap KP (adj_line F p) _ _ _ _ (adj_tube F p) (adj_cap F p)
                        (adj_agree F p) m (line_at_name g) hc (cap_inst_holds _)) @ _).
      exact (elv_transport (fun w => cpsh_ob A (m; w)) _ _)^.
    Qed.

  End Problem.

End KanAdjustFill.
