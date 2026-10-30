(** Application of families of the Π-type of the presheaf model of codes
    over a cubical set. Values of codes are compared in the total space
    [{u : U & El u}]: two values are equal there when one is the other
    moved along a path of codes, and since [U] is a set the path does
    not matter, so a chain of such moves is a chain of equalities. An
    element [v] of [Π(A, B)] at [(m, γ)] decodes to a term over the
    representable [y m], and [v] applied to [y] over [γ] is that term at
    [(id, y)]. Applying a partial family of [Π(A, B)] over a line [x]
    pointwise to a total family [F] of [A] over [x] gives a partial
    family of [B] over the line [(x, F)] of the comprehension, natural
    because the action of [Π(A, B)] is restriction of terms.

    Original, following Orton and Pitts, "Axioms for modelling cubical
    type theory in a topos", LMCS 14(4:23) (2018), arXiv 1712.04864v4,
    Theorem 5.12, (5.21), page 13: the partial element
    [f2 u i := f u i (f1 i)] applies the tube to the coerced point;
    Hofmann, "Syntax and semantics of dependent types" (1997), section
    4.2, for the fibres of [Π] as terms over representables.

    Contents:
    1. Values in the total space
    2. Application at the identity
    3. Families of applications

    Layer: TypeTheory.
    Dependencies: KanStructure, KanFamily, KanSigma, CubeSieve,
    CartesianCube, PresheafPiData, PresheafPi, PresheafPiLam,
    PresheafLift, PresheafCwF, PresheafTerms, PresheafTypes; Categories
    Category, Functor, Presheaf, Elements, Yoneda; HoTT Basics, Types.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Categories Require Import Category Functor Presheaf Elements Yoneda.
From Quince.TypeTheory Require Import CartesianCube CubeSieve PresheafTypes PresheafTerms
  PresheafCwF PresheafLift PresheafPiData PresheafPi PresheafPiLam KanFamily KanStructure
  KanSigma.

(** [psh_pi_ty] with its types read as presheaves of codes. *)
Definition psh_pi_cpsh `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory)
  (pshpic : forall I : K, PiData U El K (yoneda_obj K I) -> U)
  (El_pshpic : forall (I : K) (W : PiData U El K (yoneda_obj K I)),
      El (pshpic I W) <~> PiTm U El K W)
  {Γ : Functor (opposite K) hset_precategory} (A : CodePsh U El (elements Γ))
  (B : CodePsh U El (elements (psh_ext U El K Γ A))) : CodePsh U El (elements Γ)
  := psh_pi_ty U El K pshpic El_pshpic A B.

Example psh_pi_cpsh_ob `{Funext} (U : HSet) (El : U -> HSet) (K : PreCategory)
  (pshpic : forall I : K, PiData U El K (yoneda_obj K I) -> U)
  (El_pshpic : forall (I : K) (W : PiData U El K (yoneda_obj K I)),
      El (pshpic I W) <~> PiTm U El K W)
  {Γ : Functor (opposite K) hset_precategory} (A : CodePsh U El (elements Γ))
  (B : CodePsh U El (elements (psh_ext U El K Γ A))) (I : K) (γ : Γ I)
  : cpsh_ob (psh_pi_cpsh U El K pshpic El_pshpic A B) (I; γ)
    = pshpic I (psh_pi_data U El K A B (I; γ))
  := idpath.

Section KanPiApp.

  Context `{Funext} (U : HSet) (El : U -> HSet).

  Local Notation Psh := (Functor (opposite cart_cube) hset_precategory).

  (** * 1. Values in the total space *)

  Definition elv {u : U} (y : El u) : {u : U & El u} := (u; y).

  Example elv_code {u : U} (y : El u) : (elv y).1 = u := idpath.

  Lemma elv_inj {u : U} {y y' : El u} (p : elv y = elv y') : y = y'.
  Proof. exact ((transport_El_loop U El (pr1_path p) y)^ @ pr2_path p). Qed.

  Lemma elv_transport_El {u v : U} (l : u = v) (y : El u) : elv (transport El l y) = elv y.
  Proof. destruct l. reflexivity. Qed.
  Lemma elv_transport {X : Type} (P : X -> U) {w w' : X} (p : w = w') (y : El (P w))
    : elv (transport (fun z => El (P z)) p y) = elv y.
  Proof. destruct p. reflexivity. Qed.

  (** The action of a presheaf of codes, at equal points along the same arrow. *)
  Lemma elv_cpsh_mor {Θ : Psh} (C : CodePsh U El (elements Θ)) {m k : cart_cube}
    {γ γ' : Θ m} {δ δ' : Θ k} (P : γ = γ') (Q : δ = δ')
    (f : hom ((m; γ) : elements Θ) (k; δ)) (f' : hom ((m; γ') : elements Θ) (k; δ'))
    (ef : f.1 = f'.1) {y : El (cpsh_ob C (m; γ))} {y' : El (cpsh_ob C (m; γ'))}
    (ey : elv y = elv y')
    : elv (cpsh_mor C f y) = elv (cpsh_mor C f' y').
  Proof.
    destruct P, Q. destruct (elv_inj ey).
    apply (ap (fun g => elv (cpsh_mor C g y))). apply path_elem_mor. exact ef.
  Qed.

  (** Points of a comprehension with equal components. *)
  Lemma path_ext_pt {Θ : Psh} (X : CodePsh U El (elements Θ)) {L : cart_cube} {θ1 θ2 : Θ L}
    (p : θ1 = θ2) {x1 : El (cpsh_ob X (L; θ1))} {x2 : El (cpsh_ob X (L; θ2))}
    (hx : elv x1 = elv x2)
    : ((θ1; x1) : psh_ext_ob U El cart_cube Θ X L) = (θ2; x2).
  Proof. destruct p. destruct (elv_inj hx). reflexivity. Qed.

  (** A family's values at equal maps. *)
  Lemma elv_pfam {Θ : Psh} {C : CodePsh U El (elements Θ)} {c : cart_cube}
    {x : GenEl (Γ := Θ) c} {S : DSieve c} (t : PFam C x S) {m : cart_cube} {f f' : hom m c}
    (q : f = f') (h : ds_holds S f) (h' : ds_holds S f')
    : elv (t.1 m f h) = elv (t.1 m f' h').
  Proof. destruct q. exact (ap (fun z => elv (t.1 m f z)) (path_ishprop h h')). Qed.

  (** The values of a family carried along a path of presheaves of codes. *)
  Lemma elv_pfam_ty {Θ : Psh} {Z Z' : CodePsh U El (elements Θ)} (eZ : Z = Z') {c : cart_cube}
    {x : GenEl (Γ := Θ) c} {S : DSieve c} (t : PFam Z x S) (m : cart_cube) (f : hom m c)
    (h : ds_holds S f)
    : elv ((transport (fun W => PFam W x S) eZ t).1 m f h) = elv (t.1 m f h).
  Proof. destruct eZ. reflexivity. Qed.

  (** Composites of problems over equal lines, with the same ends and
      cofibration, whose tubes and caps have equal values. *)
  Lemma kan_comp_elv {Θ : Psh} {C : CodePsh U El (elements Θ)} (K : KanStr C) {n : nat}
    {x x' : GenEl (Γ := Θ) (cube (S n))} (xn : IsNaturalEl x) (xn' : IsNaturalEl x')
    (p : forall (m : cart_cube) (f : hom m (cube (S n))), x m f = x' m f)
    {r1 r2 r1' r2' : dim_term n} (er : r1 = r2) (er' : r1' = r2')
    {φ1 φ2 : DSieve (cube n)} (eφ : φ1 = φ2)
    (t1 : Tube C x φ1) (b1 : Cap C x r1) (a1 : PAgree (A := C) t1 b1)
    (t2 : Tube C x' φ2) (b2 : Cap C x' r2) (a2 : PAgree (A := C) t2 b2)
    (pt : forall m f h h', elv (t2.1 m f h') = elv (t1.1 m f h))
    (pb : forall m f h h', elv (b2.1 m f h') = elv (b1.1 m f h))
    (m : cart_cube) (f : hom m (cube (S n))) (h : ds_holds (cap_sieve n r1') f)
    (h' : ds_holds (cap_sieve n r2') f)
    : elv ((kan_comp K x' xn' r2 r2' φ2 t2 b2 a2).1 m f h')
      = elv ((kan_comp K x xn r1 r1' φ1 t1 b1 a1).1 m f h).
  Proof.
    assert (P : x = x').
    { apply path_forall; intro m0. apply path_forall; intro f0. exact (p m0 f0). }
    destruct P, er, er', eφ.
    assert (et : t2 = t1).
    { apply path_pfam; intros m0 f0 h0. exact (elv_inj (pt m0 f0 h0 h0)). }
    assert (eb : b2 = b1).
    { apply path_pfam; intros m0 f0 h0. exact (elv_inj (pb m0 f0 h0 h0)). }
    destruct et, eb, (path_ishprop xn xn'), (path_ishprop a1 a2).
    exact (ap (fun z => elv ((kan_comp K x xn r1 r1' φ1 t2 b2 a1).1 m f z)) (path_ishprop h' h)).
  Qed.

  (** * 2. Application at the identity *)

  Context {Γ : Psh} (A : CodePsh U El (elements Γ))
    (B : CodePsh U El (elements (psh_ext U El cart_cube Γ A))).

  Local Notation Ext := (psh_ext U El cart_cube Γ A).
  (** The code hypotheses take the types the Π-type at [A] and [B] asks for: written
      out, their [cart_cube] has universe instances that do not unify with [Γ]'s. *)
  Let pi_at := fun p e => @psh_pi_cpsh _ U El cart_cube p e Γ A B.

  Context (pshpic : ltac:(match type of pi_at with forall p : ?P, _ => exact P end))
    (El_pshpic : ltac:(match type of (pi_at pshpic) with forall e : ?E, _ => exact E end)).

  Local Notation PAB := (psh_pi_cpsh U El cart_cube pshpic El_pshpic A B).
  Local Notation data := (psh_pi_data U El cart_cube A B).

  (** [v] applied to [y]: the decoded term at [(id, y)]. *)
  Definition psh_pi_app {m : cart_cube} {γ : Γ m} (v : El (cpsh_ob PAB (m; γ)))
    (y : El (cpsh_ob A (m; γ))) : El (cpsh_ob B (m; (γ; y)))
    := transport El (psh_pi_lIB U El cart_cube A B m γ y)
         ((El_pshpic _ _ v).1
            (psh_ext_el U El cart_cube (data (m; γ)).1 (m; cat_id m)
               (transport El (psh_pi_lI U El cart_cube A m γ)^ y))).

  Example psh_pi_app_code {m : cart_cube} {γ : Γ m} (v : El (cpsh_ob PAB (m; γ)))
    (y : El (cpsh_ob A (m; γ))) : (elv (psh_pi_app v y)).1 = cpsh_ob B (m; (γ; y))
    := idpath.

  (** Applied after restriction along [g], [v] is its decoded term at [(g, y)]. *)
  Lemma psh_pi_app_restr {m k : cart_cube} {γ : Γ m} {δ : Γ k} (g : hom k m)
    (e : @fmor _ _ Γ m k g γ = δ) (v : El (cpsh_ob PAB (m; γ))) (y : El (cpsh_ob A (k; δ)))
    (y' : El (cpsh_ob A (k; @fmor _ _ Γ m k g γ))) (ey : elv y' = elv y)
    : elv (psh_pi_app (cpsh_mor PAB (a := (m; γ)) (b := (k; δ)) (g; e) v) y)
      = elv ((El_pshpic _ _ v).1 (psh_ext_el U El cart_cube (data (m; γ)).1 (k; g) y')).
  Proof.
    unfold psh_pi_app. refine (elv_transport_El _ _ @ _).
    refine (ap (fun T : PiTm U El cart_cube (data (k; δ)) =>
                  elv (T.1 (psh_ext_el U El cart_cube (data (k; δ)).1 (k; cat_id k)
                              (transport El (psh_pi_lI U El cart_cube A k δ)^ y))))
              (eisretr (El_pshpic _ _)
                 (psh_pi_restr U El cart_cube A B ((g; e) : hom ((m; γ) : elements Γ) (k; δ))
                    (El_pshpic _ _ v))) @ _).
    refine (ap elv (psh_pi_restr_value U El cart_cube A B _ _ k (cat_id k) _) @ _).
    refine (elv_transport_El _ _ @ _).
    match goal with
    | |- elv (?T.1 ?z1) = elv (?T.1 ?z2) => refine (ap (fun z => elv (T.1 z)) (_ : z1 = z2))
    end.
    snapply (path_ext_el U El cart_cube);
      [exact (id_left g) | exact (ap (fun h => cpsh_ob (data (m; γ)).1 (k; h)) (id_left g)) |].
    apply elv_inj.
    exact (elv_transport_El _ _ @ elv_transport_El _ _ @ elv_transport_El _ _ @ ey^).
  Qed.

  (** Application commutes with the actions along [g]. *)
  Lemma psh_pi_app_nat {m k : cart_cube} {γ : Γ m} {δ : Γ k} (g : hom k m)
    (e : @fmor _ _ Γ m k g γ = δ) (v : El (cpsh_ob PAB (m; γ))) (y : El (cpsh_ob A (m; γ)))
    (y2 : El (cpsh_ob A (k; δ))) (e2 : @fmor _ _ Ext m k g (γ; y) = (δ; y2))
    : elv (cpsh_mor B (a := (m; (γ; y))) (b := (k; (δ; y2))) (g; e2) (psh_pi_app v y))
      = elv (psh_pi_app (cpsh_mor PAB (a := (m; γ)) (b := (k; δ)) (g; e) v) y2).
  Proof.
    pose (yA := cpsh_mor A ((g; idpath) : hom ((m; γ) : elements Γ) (k; @fmor _ _ Γ m k g γ)) y).
    pose (ey' := ap (fun w : psh_ext_ob U El cart_cube Γ A k => elv w.2) e2 : elv yA = elv y2).
    refine (_ @ (psh_pi_app_restr g e v y2 yA ey')^).
    pose (y0 := transport El (psh_pi_lI U El cart_cube A m γ)^ y).
    (* the decoded term is natural along [g : (m, (id, y0)) -> (k, (g, yA))] *)
    snrefine (_ @ ap elv ((El_pshpic _ _ v).2
                            (psh_ext_el U El cart_cube (data (m; γ)).1 (m; cat_id m) y0)
                            (psh_ext_el U El cart_cube (data (m; γ)).1 (k; g) yA) (g; _))).
    2: { snapply path_sigma; [exact (id_right g) |].
         apply elv_inj. refine (elv_transport (fun h => cpsh_ob (data (m; γ)).1 (k; h)) _ _ @ _).
         refine (elv_cpsh_mor A (ap10 (fmor_id Γ m) γ) (ap (fun h => fmor Γ h γ) (id_right g))
                   _ _ _ (elv_transport_El _ _)).
         reflexivity. }
    clearbody ey'.
    refine (elv_cpsh_mor B (path_ext_pt A (ap10 (fmor_id Γ m) γ)^ (elv_transport_El _ _)^)
              (path_ext_pt A e^ ey'^) _ _ _ (elv_transport_El _ _)).
    reflexivity.
  Qed.

  Lemma elv_psh_pi_app {m : cart_cube} {γ γ' : Γ m} (P : γ = γ') {v : El (cpsh_ob PAB (m; γ))}
    {v' : El (cpsh_ob PAB (m; γ'))} (ev : elv v = elv v') {y : El (cpsh_ob A (m; γ))}
    {y' : El (cpsh_ob A (m; γ'))} (ey : elv y = elv y')
    : elv (psh_pi_app v y) = elv (psh_pi_app v' y').
  Proof. destruct P. destruct (elv_inj ev), (elv_inj ey). reflexivity. Qed.

  (** * 3. Families of applications *)

  (** [f ↦ s f (F f)], over the line [(x, F)]. *)
  Definition pfam_app {c : cart_cube} {x : GenEl (Γ := Γ) c} {S : DSieve c} (s : PFam PAB x S)
    (F : PFam A x (ds_top c)) : PFam B (ext_line F) S.
  Proof.
    exists (fun m f h => psh_pi_app (s.1 m f h) (F.1 m f idpath)).
    intros m k g f f' h h' e q. apply elv_inj.
    refine (psh_pi_app_nat g (ap pr1 e) _ _ _ e @ _).
    exact (ap (fun w => elv (psh_pi_app w _)) (s.2 m k g f f' h h' (ap pr1 e) q)).
  Defined. (* data: the applications are computed with *)

  Example pfam_app_value {c : cart_cube} {x : GenEl (Γ := Γ) c} {S : DSieve c}
    (s : PFam PAB x S) (F : PFam A x (ds_top c)) (m : cart_cube) (f : hom m c)
    (h : ds_holds S f)
    : (pfam_app s F).1 m f h = psh_pi_app (s.1 m f h) (F.1 m f idpath) := idpath.

  Lemma pagree_app {c : cart_cube} {x : GenEl (Γ := Γ) c} {S S' : DSieve c}
    {s : PFam PAB x S} {s' : PFam PAB x S'} (a : PAgree (A := PAB) s s')
    (F : PFam A x (ds_top c))
    : PAgree (A := B) (pfam_app s F) (pfam_app s' F).
  Proof. intros m f h h'. exact (ap (fun w => psh_pi_app w _) (a m f h h')). Qed.

End KanPiApp.

Arguments elv {U El u} y.
Arguments elv_inj {U El u y y'} p.
Arguments elv_transport_El {U El u v} l y.
Arguments elv_transport {U El X} P {w w'} p y.
Arguments elv_cpsh_mor {_ U El Θ} C {m k γ γ' δ δ'} P Q f f' ef {y y'} ey.
Arguments path_ext_pt {_ U El Θ} X {L θ1 θ2} p {x1 x2} hx.
Arguments elv_pfam {_ U El Θ C c x S} t {m f f'} q h h'.
Arguments kan_comp_elv {_ U El Θ C} K {n x x'} xn xn' p {r1 r2 r1' r2'} er er' {φ1 φ2} eφ
  t1 b1 a1 t2 b2 a2 pt pb m f h h'.
