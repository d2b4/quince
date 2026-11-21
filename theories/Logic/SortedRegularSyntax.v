(** Butz's many-sorted regular language, with constants and named
    variables. A signature ([SortedSig]) has sorts with decidable
    equality, typed constants, function symbols [f : X₁ × ⋯ × Xₙ -> Y]
    and relation symbols [R ↣ X₁ × ⋯ × Xₘ]. A variable is a sort and a
    name, a natural number, so each sort has a countable list of
    variables. Terms ([sterm X], of sort [X]) are variables, constants
    and applications (T1)-(T3); formulas ([sform]) are equations
    between terms of one sort, relation atoms, [⊤], conjunctions and
    existentials binding a named variable (F1)-(F4).

    Free variables ([tfree], [ffree]) are predicates on variables.
    Substitution [sfsubst y b φ] of a term [b] for a variable [y]
    replaces the free occurrences of [y] and does not rename bound
    variables; Butz's side condition, that [b] is substitutable for [y]
    ("no free variable of b becomes bound"), is the predicate
    [Substitutable]. The free variables of [φ[b/y]] are those of [φ]
    but [y], and those of [b] ([ffree_sfsubst]). A context is a list of
    variables, with removal ([ctx_remove]) and the variables of a
    family ([svars], by [Hierarchy/ListPairs]'s [fin_list]) for the
    equality rules of [Logic/SortedRegularCalculus].

    Original, following Butz, "Regular categories and regular logic"
    (BRICS Lecture Series LS-98-2, October 1998), section 3, p. 12:
    typed signatures, the variables of each sort, terms (T1)-(T3),
    formulae (F1)-(F4) and free variables; and section 4, rule 1.4,
    p. 19, for substitutability. Differences: sorts have decidable
    equality, so that a variable can be compared with another; terms
    are typed by an index rather than by a separate judgement; a
    conjunction of a family ([sconj], Butz's [⋀ᵢ]) is [⊤] for the
    empty family and associates to the left.

    Contents:
    1. Signatures and variables
    2. Terms and formulas
    3. Free variables
    4. Substitution
    5. Contexts

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Spaces.Nat.Core.
From Quince.Hierarchy Require Import FinSets List ListPairs.
Local Open Scope list_scope.

(** * 1. Signatures and variables *)

Record SortedSig := {
  ss_sort : Type ;
  ss_sort_dec :: DecidablePaths ss_sort ;
  ss_const : Type ;
  ss_const_sort : ss_const -> ss_sort ;
  ss_func : Type ;
  ss_func_arity : ss_func -> nat ;
  ss_func_dom : forall f : ss_func, Fin (ss_func_arity f) -> ss_sort ;
  ss_func_cod : ss_func -> ss_sort ;
  ss_rel : Type ;
  ss_rel_arity : ss_rel -> nat ;
  ss_rel_dom : forall R : ss_rel, Fin (ss_rel_arity R) -> ss_sort }.

Arguments ss_const_sort {_} c.
Arguments ss_func_arity {_} f.
Arguments ss_func_dom {_} f k.
Arguments ss_func_cod {_} f.
Arguments ss_rel_arity {_} R.
Arguments ss_rel_dom {_} R k.

(** One sort, a constant, a binary function symbol and a unary
    relation symbol. *)
Definition pointed_magma_rsig : SortedSig
  := Build_SortedSig Unit _ Unit (fun _ => tt) Unit (fun _ => 2%nat) (fun _ _ => tt)
       (fun _ => tt) Unit (fun _ => 1%nat) (fun _ _ => tt).

(** Its sort. *)
Definition pm_sort : ss_sort pointed_magma_rsig := tt.

Example pointed_magma_rsig_arity : @ss_func_arity pointed_magma_rsig tt = 2%nat := idpath.

(** A variable: its sort and its name. *)
Definition SVar (Sg : SortedSig) : Type := ss_sort Sg * nat.

Definition dec_svar {Sg : SortedSig} (x y : SVar Sg) : Decidable (x = y).
Proof.
  destruct x as [X i], y as [Y j].
  destruct (dec_paths X Y) as [p | np].
  - destruct (dec_paths i j) as [q | nq].
    + left. exact (path_prod' p q).
    + right. intro e. exact (nq (ap snd e)).
  - right. intro e. exact (np (ap fst e)).
Defined. (* data: substitution computes with it *)

Global Instance decidablepaths_svar (Sg : SortedSig) : DecidablePaths (SVar Sg) := dec_svar.

Example svar_sort {Sg : SortedSig} (X : ss_sort Sg) (i : nat) : fst ((X, i) : SVar Sg) = X
  := idpath.

(** * 2. Terms and formulas *)

Inductive sterm (Sg : SortedSig) : ss_sort Sg -> Type :=
| stvar (X : ss_sort Sg) (i : nat) : sterm Sg X
| stconst (c : ss_const Sg) : sterm Sg (ss_const_sort c)
| stapp (f : ss_func Sg) : (forall k : Fin (ss_func_arity f), sterm Sg (ss_func_dom f k))
    -> sterm Sg (ss_func_cod f).

Arguments stvar {Sg} X i.
Arguments stconst {Sg} c.
Arguments stapp {Sg} f ts.

Inductive sform (Sg : SortedSig) : Type :=
| sfeq (X : ss_sort Sg) : sterm Sg X -> sterm Sg X -> sform Sg
| sfrel (R : ss_rel Sg) : (forall k : Fin (ss_rel_arity R), sterm Sg (ss_rel_dom R k)) -> sform Sg
| sftop : sform Sg
| sfand : sform Sg -> sform Sg -> sform Sg
| sfex (X : ss_sort Sg) (i : nat) : sform Sg -> sform Sg.

Arguments sfeq {Sg} X s t.
Arguments sfrel {Sg} R ts.
Arguments sftop {Sg}.
Arguments sfand {Sg} φ ψ.
Arguments sfex {Sg} X i φ.

(** The conjunction of a family, [⊤] when it is empty. *)
Fixpoint sconj {Sg : SortedSig} (k : nat) : (Fin k -> sform Sg) -> sform Sg
  := match k with
     | 0%nat => fun _ => sftop
     | S k => fun φs => sfand (sconj k (fun i => φs (inl i))) (φs (inr tt))
     end.

(** [x̄₁ = x̄₂]: the variables named [v₁ k] and [v₂ k], of sort [s k],
    equal componentwise. *)
Definition sveqs {Sg : SortedSig} {k : nat} (s : Fin k -> ss_sort Sg) (v₁ v₂ : Fin k -> nat)
  : sform Sg
  := sconj k (fun i => sfeq (s i) (stvar (s i) (v₁ i)) (stvar (s i) (v₂ i))).

(** [∃x. x = x] in the pointed magma signature: the sort is
    inhabited. *)
Example inhabited_sform : sform pointed_magma_rsig
  := sfex pm_sort 0 (sfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)).

Example sconj_two {Sg : SortedSig} (φs : Fin 2 -> sform Sg)
  : sconj 2 φs = sfand (sfand sftop (φs (inl (inr tt)))) (φs (inr tt)) := idpath.

Example sveqs_one {Sg : SortedSig} (s : Fin 1 -> ss_sort Sg) (v₁ v₂ : Fin 1 -> nat)
  : sveqs s v₁ v₂ = sfand sftop (sfeq (s (inr tt)) (stvar _ (v₁ (inr tt))) (stvar _ (v₂ (inr tt))))
  := idpath.

(** * 3. Free variables *)

Section Free.

  Context {Sg : SortedSig}.

  Fixpoint tfree {X : ss_sort Sg} (t : sterm Sg X) (x : SVar Sg) : Type
    := match t with
       | stvar Y i => (Y, i) = x
       | stconst _ => Empty
       | stapp f ts => {k : Fin (ss_func_arity f) & tfree (ts k) x}
       end.

  (** The variable bound by [∃] is not free. *)
  Fixpoint ffree (φ : sform Sg) (x : SVar Sg) : Type
    := match φ with
       | sfeq _ s t => tfree s x + tfree t x
       | sfrel R ts => {k : Fin (ss_rel_arity R) & tfree (ts k) x}
       | sftop => Empty
       | sfand φ ψ => ffree φ x + ffree ψ x
       | sfex Y i φ => ffree φ x * ((Y, i) <> x)
       end.

  Lemma ffree_sconj (k : nat) (φs : Fin k -> sform Sg) (x : SVar Sg)
    : ffree (sconj k φs) x -> {i : Fin k & ffree (φs i) x}.
  Proof.
    induction k as [|k IH].
    - intros [].
    - intros [h | h].
      + destruct (IH _ h) as [i hi]. exact (inl i; hi).
      + exact (inr tt; h).
  Defined. (* data: names the conjunct *)

End Free.

Example ffree_inhabited (x : SVar pointed_magma_rsig)
  : ffree inhabited_sform x
    = ((((pm_sort, 0%nat) = x) + ((pm_sort, 0%nat) = x)) * ((pm_sort, 0%nat) <> x))
  := idpath.

(** * 4. Substitution *)

Section Subst.

  Context {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y).

  (** [x[b/y]] for a variable [x = (X, i)] and [y = (Y, j)]. *)
  Definition svar_subst (X : ss_sort Sg) (i : nat) : sterm Sg X
    := match dec_paths X Y with
       | inl p => match dec_paths i j with
                  | inl _ => transport (sterm Sg) p^ b
                  | inr _ => stvar X i
                  end
       | inr _ => stvar X i
       end.

  Fixpoint stsubst {X : ss_sort Sg} (t : sterm Sg X) : sterm Sg X
    := match t with
       | stvar X i => svar_subst X i
       | stconst c => stconst c
       | stapp f ts => stapp f (fun k => stsubst (ts k))
       end.

  (** No renaming: under a binder of [y] nothing is substituted. *)
  Fixpoint sfsubst (φ : sform Sg) : sform Sg
    := match φ with
       | sfeq X s t => sfeq X (stsubst s) (stsubst t)
       | sfrel R ts => sfrel R (fun k => stsubst (ts k))
       | sftop => sftop
       | sfand φ ψ => sfand (sfsubst φ) (sfsubst ψ)
       | sfex X i φ => match dec_svar (X, i) (Y, j) with
                       | inl _ => sfex X i φ
                       | inr _ => sfex X i (sfsubst φ)
                       end
       end.

  (** Butz's "b is substitutable for y": no free variable of [b]
      becomes bound. Under [∃x], either [x] is [y], so nothing is
      substituted, or [x] is not free in [b] wherever [y] is free. *)
  Fixpoint Substitutable (φ : sform Sg) : Type
    := match φ with
       | sfeq _ _ _ | sfrel _ _ | sftop => Unit
       | sfand φ ψ => Substitutable φ * Substitutable ψ
       | sfex X i φ => ((X, i) = (Y, j))
                       + ((ffree φ (Y, j) -> ~ tfree b (X, i)) * Substitutable φ)
       end.

  Lemma tfree_svar_subst (X : ss_sort Sg) (i : nat) (x : SVar Sg)
    : tfree (svar_subst X i) x -> (((X, i) = x) * ((Y, j) <> x)) + tfree b x.
  Proof.
    unfold svar_subst.
    destruct (dec_paths X Y) as [p | np].
    - destruct p. destruct (dec_paths i j) as [q | nq].
      + intro h. exact (inr h).
      + intro h. left. refine (h, _). intro e. apply nq. exact (ap snd (h @ e^)).
    - intro h. left. refine (h, _). intro e. apply np. exact (ap fst (h @ e^)).
  Qed.

  (** The free variables of [t[b/y]] are those of [t] but [y], and
      those of [b]. *)
  Lemma tfree_stsubst {X : ss_sort Sg} (t : sterm Sg X) (x : SVar Sg)
    : tfree (stsubst t) x -> (tfree t x * ((Y, j) <> x)) + tfree b x.
  Proof.
    induction t as [X i | c | f ts IH].
    - exact (tfree_svar_subst X i x).
    - intros [].
    - intros [k h]. destruct (IH k h) as [[h' n] | h'].
      + exact (inl ((k; h'), n)).
      + exact (inr h').
  Qed.

  Lemma ffree_sfsubst (φ : sform Sg) (x : SVar Sg)
    : ffree (sfsubst φ) x -> (ffree φ x * ((Y, j) <> x)) + tfree b x.
  Proof.
    induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH].
    - intros [h | h].
      + destruct (tfree_stsubst s x h) as [[h' n] | h']; [exact (inl (inl h', n)) | exact (inr h')].
      + destruct (tfree_stsubst t x h) as [[h' n] | h']; [exact (inl (inr h', n)) | exact (inr h')].
    - intros [k h]. destruct (tfree_stsubst (ts k) x h) as [[h' n] | h'].
      + exact (inl ((k; h'), n)).
      + exact (inr h').
    - intros [].
    - intros [h | h].
      + destruct (IHφ h) as [[h' n] | h']; [exact (inl (inl h', n)) | exact (inr h')].
      + destruct (IHψ h) as [[h' n] | h']; [exact (inl (inr h', n)) | exact (inr h')].
    - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
      + intros [h n]. left. refine ((h, n), _). intro e'. exact (n (e @ e')).
      + intros [h n]. destruct (IH h) as [[h' n'] | h'].
        * exact (inl ((h', n), n')).
        * exact (inr h').
  Qed.

End Subst.

Arguments svar_subst {Sg Y} j b X i.
Arguments stsubst {Sg Y} j b {X} t.
Arguments sfsubst {Sg Y} j b φ.
Arguments Substitutable {Sg Y} j b φ.

(** [(x₀ = x₁)[x₂/x₁]] is [x₀ = x₂]. *)
Example sfsubst_eq
  : sfsubst 1 (stvar pm_sort 2) (sfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 1))
    = sfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 2)
  := idpath.

(** Under [∃x₁] nothing is substituted for [x₁]. *)
Example sfsubst_bound
  : sfsubst 1 (stvar pm_sort 2) (sfex pm_sort 1 (sfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 1)))
    = sfex pm_sort 1 (sfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 1))
  := idpath.

Example tsubst_const {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  (c : ss_const Sg) : stsubst j b (stconst c) = stconst c := idpath.

Example substitutable_top {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  : Substitutable j b sftop = Unit := idpath.

(** * 5. Contexts *)

(** Butz's finite sets [F] of variables, as lists. *)
Definition SortedCtx (Sg : SortedSig) : Type := list (SVar Sg).

(** [F \ {y}]. *)
Fixpoint ctx_remove {Sg : SortedSig} (y : SVar Sg) (F : SortedCtx Sg) : SortedCtx Sg
  := match F with
     | nil => nil
     | z :: F => match dec_svar z y with
                 | inl _ => ctx_remove y F
                 | inr _ => z :: ctx_remove y F
                 end
     end.

Lemma inlist_ctx_remove {Sg : SortedSig} (y x : SVar Sg) (F : SortedCtx Sg)
  : InList x F -> y <> x -> InList x (ctx_remove y F).
Proof.
  induction F as [|z F IH].
  - intros [].
  - intros h n. cbn. destruct (dec_svar z y) as [e | ne].
    + destruct h as [h | h].
      * destruct (n (e^ @ h)).
      * exact (IH h n).
    + destruct h as [h | h].
      * exact (inl h).
      * exact (inr (IH h n)).
Qed.

Lemma inlist_of_ctx_remove {Sg : SortedSig} (y x : SVar Sg) (F : SortedCtx Sg)
  : InList x (ctx_remove y F) -> InList x F.
Proof.
  induction F as [|z F IH].
  - intros [].
  - cbn. destruct (dec_svar z y) as [e | ne].
    + intro h. exact (inr (IH h)).
    + intros [h | h].
      * exact (inl h).
      * exact (inr (IH h)).
Qed.

(** Each value of a family is in its list ([Hierarchy/ListPairs]'s
    [inlist_fin_list] is the converse). *)
Lemma fin_list_inlist {A : Type} (k : nat) (v : Fin k -> A) (i : Fin k)
  : InList (v i) (fin_list k v).
Proof.
  induction k as [|k IH].
  - destruct i.
  - destruct i as [i | []].
    + exact (inr (IH (fun i => v (inl i)) i)).
    + exact (inl idpath).
Qed.

(** The variables named by [v], of sorts [s]. *)
Definition svars {Sg : SortedSig} {k : nat} (s : Fin k -> ss_sort Sg) (v : Fin k -> nat)
  : SortedCtx Sg
  := fin_list k (fun i => (s i, v i)).

Example ctx_remove_example
  : ctx_remove (pm_sort, 1%nat) [(pm_sort, 0%nat), (pm_sort, 1%nat), (pm_sort, 2%nat)]
    = [(pm_sort, 0%nat), (pm_sort, 2%nat)]
  := idpath.

Example svars_one {Sg : SortedSig} (s : Fin 1 -> ss_sort Sg) (v : Fin 1 -> nat)
  : svars s v = [(s (inr tt), v (inr tt))] := idpath.
