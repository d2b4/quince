(** A tactic for identities in fields with an inverse defined
    everywhere ([IsDecField]). An expression with [/] denotes a fraction
    [n / d] of two ring expressions, provided every inverted
    subexpression is nonzero; two such expressions are equal when the
    cross products [n1 * d2] and [n2 * d1] have the same normal form
    under [CRingTactic]. The tactic [cfield_paths] proves [x = y] this
    way and leaves one goal in [Type]: the product of [t <> 0] over the
    distinct factors [t] of the inverted subterms of [x] and [y] (a
    factor [1] is discharged). Unlike Rocq's [field] it needs no Prop-valued equality.
    [cfield_lra] then discharges each [t <> 0] from a hypothesis [0 < t]
    or [t <> 0], as [field_lra] does over [Req].

    Original. The method of fractions with nonzero conditions is that of
    Rocq Stdlib's [field] (Field_theory, rocq-stdlib 9.1.0), whose
    [Field_correct] plays the part of [fnorm_sound]; nothing is copied.

    Contents:
    1. Fractions
    2. Soundness
    3. The tactic

    Layer: Algebra.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types.
From Quince.Hierarchy Require Import List Operations Notations Monoid Group
  Ring Field DecField Orders OrderedRing OrderedField.
From Quince.Algebra Require Import CRingNormal CRingTactic.

Local Open Scope list_scope.

(** * 1. Fractions *)

(** Field expressions over numbered atoms. *)
Inductive fexpr : Type :=
  | fvar (n : nat) | fzero | fone
  | fadd (e1 e2 : fexpr) | fmul (e1 e2 : fexpr) | fneg (e : fexpr)
  | finv (e : fexpr).

(** A product that drops a factor [1]. *)
Definition cmul1 (a b : cexpr) : cexpr :=
  match a, b with
  | cone, _ => b
  | _, cone => a
  | _, _ => cmul a b
  end.

(** The numerator and denominator of an expression. *)
Fixpoint ffrac (e : fexpr) : cexpr * cexpr :=
  match e with
  | fvar n => (cvar n, cone)
  | fzero => (czero, cone)
  | fone => (cone, cone)
  | fadd e1 e2 =>
      let (n1, d1) := ffrac e1 in let (n2, d2) := ffrac e2 in
      (cadd (cmul1 n1 d2) (cmul1 n2 d1), cmul1 d1 d2)
  | fmul e1 e2 =>
      let (n1, d1) := ffrac e1 in let (n2, d2) := ffrac e2 in
      (cmul1 n1 n2, cmul1 d1 d2)
  | fneg e => let (n, d) := ffrac e in (cneg n, d)
  | finv e => let (n, d) := ffrac e in (d, n)
  end.

Example ffrac_example
  : ffrac (fadd (fvar 0) (finv (fvar 1))) = (cadd (cmul (cvar 0) (cvar 1)) cone, cvar 1)
  := idpath.

(** * 2. Soundness *)

Section Fractions.

  Context {A : Type} `{IsDecField A} (env : list A).

  Local Open Scope hierarchy_scope.

  Lemma decfield_neg_nonzero (x : A) : x <> 0 -> - x <> 0.
  Proof.
    intros hx p. apply hx.
    refine ((ltac:(cring_paths) : x = - - x) @ _). rewrite p. cring_paths.
  Qed.

  Lemma decfield_mult_cancel_r (x y d : A) : d <> 0 -> x * d = y * d -> x = y.
  Proof.
    intros hd p.
    refine ((ltac:(cring_paths) : x = x * 1) @ _ @ (ltac:(cring_paths) : y * 1 = y)).
    rewrite <- (decfield_mult_inv d hd).
    refine ((ltac:(cring_paths) : x * (d / d) = x * d * / d) @ _
      @ (ltac:(cring_paths) : y * d * / d = y * (d / d))).
    rewrite p. reflexivity.
  Qed.

  Fixpoint fdenote (e : fexpr) : A :=
    match e with
    | fvar n => clookup env n | fzero => 0 | fone => 1
    | fadd e1 e2 => fdenote e1 + fdenote e2 | fmul e1 e2 => fdenote e1 * fdenote e2
    | fneg e => - fdenote e
    | finv e => / fdenote e
    end.

  (** Every inverted subexpression is nonzero. *)
  Fixpoint fconds (e : fexpr) : Type :=
    match e with
    | fvar _ | fzero | fone => Unit
    | fadd e1 e2 | fmul e1 e2 => fconds e1 * fconds e2
    | fneg e => fconds e
    | finv e => (fdenote e <> 0) * fconds e
    end.

  Example fconds_example (n : nat)
    : fconds (finv (fvar n)) = ((clookup env n <> 0) * Unit)
    := idpath.

  Lemma cdenote_cmul1 (a b : cexpr)
    : cdenote env (cmul1 a b) = cdenote env a * cdenote env b.
  Proof.
    destruct a; destruct b; cbn [cmul1 cdenote]; try reflexivity; cring_paths.
  Qed.

  (** Under its conditions, [e] times its denominator is its numerator,
      and the denominator is nonzero. *)
  Lemma ffrac_sound (e : fexpr)
    : fconds e ->
      (cdenote env (snd (ffrac e)) <> 0)
      * (fdenote e * cdenote env (snd (ffrac e)) = cdenote env (fst (ffrac e))).
  Proof.
    induction e as [n | | | e1 IH1 e2 IH2 | e1 IH1 e2 IH2 | e IH | e IH]; cbn [fconds ffrac].
    - intros _. split; [exact decfield_nontrivial | cbn; cring_paths].
    - intros _. split; [exact decfield_nontrivial | cbn; cring_paths].
    - intros _. split; [exact decfield_nontrivial | cbn; cring_paths].
    - intros [c1 c2]. destruct (IH1 c1) as [h1 p1], (IH2 c2) as [h2 p2].
      destruct (ffrac e1) as [n1 d1], (ffrac e2) as [n2 d2]. cbn in *.
      rewrite !cdenote_cmul1. split; [exact (decfield_mult_nonzero _ _ h1 h2) |].
      rewrite <- p1, <- p2. cring_paths.
    - intros [c1 c2]. destruct (IH1 c1) as [h1 p1], (IH2 c2) as [h2 p2].
      destruct (ffrac e1) as [n1 d1], (ffrac e2) as [n2 d2]. cbn in *.
      rewrite !cdenote_cmul1. split; [exact (decfield_mult_nonzero _ _ h1 h2) |].
      rewrite <- p1, <- p2. cring_paths.
    - intro c. destruct (IH c) as [h p]. destruct (ffrac e) as [n d]. cbn in *.
      split; [exact h |]. rewrite <- p. cring_paths.
    - intros [hx c]. destruct (IH c) as [h p]. destruct (ffrac e) as [n d]. cbn in *.
      split.
      + rewrite <- p. exact (decfield_mult_nonzero _ _ hx h).
      + rewrite <- p.
        refine ((ltac:(cring_paths) : / fdenote e * (fdenote e * cdenote env d)
                 = / fdenote e * fdenote e * cdenote env d) @ _).
        rewrite (decfield_inv_l _ hx). cring_paths.
  Qed.

  Theorem fnorm_sound (e1 e2 : fexpr)
    : fconds e1 -> fconds e2 ->
      cnormalize (cmul (fst (ffrac e1)) (snd (ffrac e2)))
      = cnormalize (cmul (fst (ffrac e2)) (snd (ffrac e1))) ->
      fdenote e1 = fdenote e2.
  Proof.
    intros c1 c2 q. pose proof (cnorm_sound env _ _ q) as r. cbn [cdenote] in r.
    destruct (ffrac_sound e1 c1) as [h1 p1], (ffrac_sound e2 c2) as [h2 p2].
    apply (decfield_mult_cancel_r _ _ _ (decfield_mult_nonzero _ _ h1 h2)).
    refine ((ltac:(cring_paths) : fdenote e1 * (cdenote env (snd (ffrac e1)) * cdenote env (snd (ffrac e2)))
             = fdenote e1 * cdenote env (snd (ffrac e1)) * cdenote env (snd (ffrac e2))) @ _).
    rewrite p1, r, <- p2. cring_paths.
  Qed.

End Fractions.

(** * 3. The tactic *)

(** The atoms of a field expression: as [cring_atoms], through [/]. *)
Ltac cfield_atoms e l :=
  lazymatch e with
  | plus ?a ?b => let l := cfield_atoms a l in cfield_atoms b l
  | mult ?a ?b => let l := cfield_atoms a l in cfield_atoms b l
  | neg ?a => cfield_atoms a l
  | inv ?a => cfield_atoms a l
  | zero => l
  | one => l
  | _ => cring_add_atom e l
  end.

Ltac cfield_reify e l :=
  lazymatch e with
  | plus ?a ?b => let r1 := cfield_reify a l in let r2 := cfield_reify b l in constr:(fadd r1 r2)
  | mult ?a ?b => let r1 := cfield_reify a l in let r2 := cfield_reify b l in constr:(fmul r1 r2)
  | neg ?a => let r := cfield_reify a l in constr:(fneg r)
  | inv ?a => let r := cfield_reify a l in constr:(finv r)
  | zero => constr:(fzero)
  | one => constr:(fone)
  | _ => let n := cring_index e l in constr:(fvar n)
  end.

(** Adds to [D] the factors of [t] through products, [/] and [-], other
    than [1]. *)
Ltac cfield_factors t D :=
  lazymatch t with
  | mult ?a ?b => let D := cfield_factors a D in cfield_factors b D
  | inv ?a => cfield_factors a D
  | neg ?a => cfield_factors a D
  | one => D
  | _ => cring_add_atom t D
  end.

(** The factors of every inverted subterm of [e], innermost first. *)
Ltac cfield_dens e D :=
  lazymatch e with
  | plus ?a ?b => let D := cfield_dens a D in cfield_dens b D
  | mult ?a ?b => let D := cfield_dens a D in cfield_dens b D
  | neg ?a => cfield_dens a D
  | inv ?a => let D := cfield_dens a D in cfield_factors a D
  | _ => D
  end.

(** Proves [t <> 0] from the hypotheses on [t]'s factors. *)
Ltac cfield_nz :=
  lazymatch goal with
  | |- mult ?a ?b <> _ => refine (decfield_mult_nonzero a b _ _); cfield_nz
  | |- inv ?a <> _ => refine (decfield_inv_nonzero a _); cfield_nz
  | |- neg ?a <> _ => refine (decfield_neg_nonzero a _); cfield_nz
  | |- one <> _ => exact decfield_nontrivial
  | |- _ => assumption
  end.

Ltac cfield_conds :=
  lazymatch goal with
  | |- prod _ _ => split; cfield_conds
  | |- Unit => exact tt
  | |- _ => cfield_nz
  end.

Ltac cfield_main :=
  lazymatch goal with
  | |- @paths ?A ?x ?y =>
      let l := cfield_atoms x (@nil A) in
      let l := cfield_atoms y l in
      let e1 := cfield_reify x l in
      let e2 := cfield_reify y l in
      refine (fnorm_sound (A := A) l e1 e2 _ _ _);
      [ cbv beta iota delta [fconds fdenote clookup]; cfield_conds
      | cbv beta iota delta [fconds fdenote clookup]; cfield_conds
      | vm_compute; exact idpath ]
  end.

(** The product of [t <> 0] over the [t] of [D], nested to the right. *)
Ltac cfield_condtype D :=
  lazymatch D with
  | @cons ?A ?t (@nil _) => constr:(t <> @zero A _)
  | @cons ?A ?t ?D' => let T := cfield_condtype D' in constr:(prod (t <> @zero A _) T)
  end.

Ltac cfield_split_hyp h :=
  lazymatch type of h with
  | prod _ _ =>
      let h1 := fresh "hnz" in let h2 := fresh "hnz" in
      destruct h as [h1 h2]; cfield_split_hyp h2
  | _ => idtac
  end.

(** Proves [x = y] in an [IsDecField], leaving one goal: the product of
    [t <> 0] over the distinct factors [t] of inverted subterms, as
    Rocq's [field] leaves a conjunction. *)
Ltac cfield_paths :=
  cring_resolve;
  lazymatch goal with
  | |- @paths ?A ?x ?y =>
      let D := cfield_dens x (@nil A) in
      let D := cfield_dens y D in
      lazymatch D with
      | @nil _ => cfield_main
      | _ =>
          let T := cfield_condtype D in
          let h := fresh "hnz" in
          assert (h : T); [ | cfield_split_hyp h; cfield_main ]
      end
  end.

(** [cfield_paths], then each [t <> 0] from a hypothesis [t <> 0] or
    [0 < t]. *)
Ltac cfield_lra :=
  cfield_paths;
  repeat first [
    assumption |
    split |
    match goal with
    | |- ?t <> ?z => refine (fun p => ne_of_lt z t _ p^); assumption
    end ].

Local Open Scope hierarchy_scope.

Example cfield_paths_sum {A : Type} `{IsDecField A} (x y : A) (hx : x <> 0) (hy : y <> 0)
  : / x + / y = (x + y) / (x * y).
Proof. cfield_paths. exact (hx, hy). Qed.

Example cfield_paths_nested {A : Type} `{IsDecField A} (x : A) (hx : x <> 0)
  : / (/ x) = x.
Proof. cfield_paths. exact hx. Qed.

Example cfield_paths_cast {A : Type} `{IsDecField A} (x y : A) (hy : y <> 0)
  (h : x * / y = 1) : x = y.
Proof.
  rewrite (ltac:(cfield_paths; exact hy) : x = x * / y * y), h. cring_paths.
Qed.

Example cfield_lra_pos {A : Type} `{IsDecField A} `{Le A, Lt A} `{!IsStrictOrderedRing A}
  (x y : A) (hx : 0 < x) (hy : y <> 0)
  : x / (x * y) * y = 1.
Proof. cfield_lra. Qed.
