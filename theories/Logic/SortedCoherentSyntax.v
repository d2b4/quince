(** Jacobs's many-typed coherent formulas, over the signatures, terms
    and named variables of [Logic/SortedRegularSyntax]. A coherent
    formula ([scform]) is an equation between terms of one sort, a
    relation atom, [⊤], [∧], [∃] binding a named variable, [⊥] or [∨].

    Free variables ([scfree]) are a predicate on variables, as in
    [Logic/SortedRegularSyntax]. Substitution [scfsubst j b φ] of a
    term [b] for the variable [(Y, j)] replaces its free occurrences
    and does not rename bound variables; the side condition that no
    free variable of [b] becomes bound is [CSubstitutable]. The free
    variables of [φ[b/y]] are those of [φ] but [y], and those of [b]
    ([scfree_scfsubst]); every free variable of [φ] other than [y]
    stays free ([scfree_scfsubst_keep]); substituting a variable for
    itself changes nothing ([scfsubst_self]). The regular formulas of
    [Logic/SortedRegularSyntax] are coherent formulas
    ([scform_of_sform]), with the same free variables and the same
    substitutions.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.1: atomic propositions and the
    connectives, p. 223, and coherent logic as the fragment with
    [=, ∧, ⊤, ∨, ⊥, ∃], p. 227. Differences: Jacobs's predicate symbols
    are [Logic/SortedRegularSyntax]'s relation symbols, and its
    signatures have constants and sorts with decidable equality; Jacobs
    renames bound variables to make substitution total, where here a
    side condition is carried, as Butz's rule 1.4 does.

    Contents:
    1. Formulas
    2. Free variables
    3. Substitution
    4. Regular formulas as coherent ones

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets.
From Quince.Logic Require Import SortedRegularSyntax.

(** * 1. Formulas *)

Inductive scform (Sg : SortedSig) : Type :=
| scfeq (X : ss_sort Sg) : sterm Sg X -> sterm Sg X -> scform Sg
| scfrel (R : ss_rel Sg) : (forall k : Fin (ss_rel_arity R), sterm Sg (ss_rel_dom R k)) -> scform Sg
| scftop : scform Sg
| scfand : scform Sg -> scform Sg -> scform Sg
| scfex (X : ss_sort Sg) (i : nat) : scform Sg -> scform Sg
| scfbot : scform Sg
| scfor : scform Sg -> scform Sg -> scform Sg.

Arguments scfeq {Sg} X s t.
Arguments scfrel {Sg} R ts.
Arguments scftop {Sg}.
Arguments scfand {Sg} φ ψ.
Arguments scfex {Sg} X i φ.
Arguments scfbot {Sg}.
Arguments scfor {Sg} φ ψ.

(** [x₀ = x₀ ∨ ⊥] in the pointed magma signature. *)
Example refl_or_bot : scform pointed_magma_rsig
  := scfor (scfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)) scfbot.

(** * 2. Free variables *)

Fixpoint scfree {Sg : SortedSig} (φ : scform Sg) (x : SVar Sg) : Type
  := match φ with
     | scfeq _ s t => tfree s x + tfree t x
     | scfrel R ts => {k : Fin (ss_rel_arity R) & tfree (ts k) x}
     | scftop | scfbot => Empty
     | scfand φ ψ | scfor φ ψ => scfree φ x + scfree ψ x
     | scfex Y i φ => scfree φ x * ((Y, i) <> x)
     end.

Example scfree_refl_or_bot (x : SVar pointed_magma_rsig)
  : scfree refl_or_bot x = ((((pm_sort, 0%nat) = x) + ((pm_sort, 0%nat) = x)) + Empty)
  := idpath.

(** * 3. Substitution *)

Section Subst.

  Context {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y).

  (** No renaming: under a binder of [(Y, j)] nothing is substituted. *)
  Fixpoint scfsubst (φ : scform Sg) : scform Sg
    := match φ with
       | scfeq X s t => scfeq X (stsubst j b s) (stsubst j b t)
       | scfrel R ts => scfrel R (fun k => stsubst j b (ts k))
       | scftop => scftop
       | scfand φ ψ => scfand (scfsubst φ) (scfsubst ψ)
       | scfex X i φ => match dec_svar (X, i) (Y, j) with
                        | inl _ => scfex X i φ
                        | inr _ => scfex X i (scfsubst φ)
                        end
       | scfbot => scfbot
       | scfor φ ψ => scfor (scfsubst φ) (scfsubst ψ)
       end.

  (** No free variable of [b] becomes bound. *)
  Fixpoint CSubstitutable (φ : scform Sg) : Type
    := match φ with
       | scfeq _ _ _ | scfrel _ _ | scftop | scfbot => Unit
       | scfand φ ψ | scfor φ ψ => CSubstitutable φ * CSubstitutable ψ
       | scfex X i φ => ((X, i) = (Y, j))
                        + ((scfree φ (Y, j) -> ~ tfree b (X, i)) * CSubstitutable φ)
       end.

  (** The free variables of [φ[b/y]] are those of [φ] but [y], and
      those of [b]. *)
  Lemma scfree_scfsubst (φ : scform Sg) (x : SVar Sg)
    : scfree (scfsubst φ) x -> (scfree φ x * ((Y, j) <> x)) + tfree b x.
  Proof.
    induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ].
    - intros [h | h].
      + destruct (tfree_stsubst j b s x h) as [[h' n] | h'];
          [exact (inl (inl h', n)) | exact (inr h')].
      + destruct (tfree_stsubst j b t x h) as [[h' n] | h'];
          [exact (inl (inr h', n)) | exact (inr h')].
    - intros [k h]. destruct (tfree_stsubst j b (ts k) x h) as [[h' n] | h'].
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
    - intros [].
    - intros [h | h].
      + destruct (IHφ h) as [[h' n] | h']; [exact (inl (inl h', n)) | exact (inr h')].
      + destruct (IHψ h) as [[h' n] | h']; [exact (inl (inr h', n)) | exact (inr h')].
  Qed.

  Lemma tfree_stsubst_keep {X : ss_sort Sg} (t : sterm Sg X) (x : SVar Sg)
    : tfree t x -> (Y, j) <> x -> tfree (stsubst j b t) x.
  Proof.
    induction t as [X i | c | f ts IH].
    - intros h n. cbn. unfold svar_subst.
      destruct (dec_paths X Y) as [p | np].
      + destruct p. destruct (dec_paths i j) as [q | nq].
        * destruct q. destruct (n h).
        * exact h.
      + exact h.
    - intros [].
    - intros [k h] n. exact (k; IH k h n).
  Qed.

  (** A free variable other than [y] stays free. *)
  Lemma scfree_scfsubst_keep (φ : scform Sg) (x : SVar Sg)
    : scfree φ x -> (Y, j) <> x -> scfree (scfsubst φ) x.
  Proof.
    induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ];
      intros h n.
    - destruct h as [h | h];
        [exact (inl (tfree_stsubst_keep s x h n)) | exact (inr (tfree_stsubst_keep t x h n))].
    - destruct h as [k h]. exact (k; tfree_stsubst_keep (ts k) x h n).
    - destruct h.
    - destruct h as [h | h]; [exact (inl (IHφ h n)) | exact (inr (IHψ h n))].
    - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
      + exact h.
      + exact (IH (fst h) n, snd h).
    - destruct h.
    - destruct h as [h | h]; [exact (inl (IHφ h n)) | exact (inr (IHψ h n))].
  Qed.

End Subst.

Arguments scfsubst {Sg Y} j b φ.
Arguments CSubstitutable {Sg Y} j b φ.

(** [(x₀ = x₀ ∨ ⊥)[x₂/x₀]] is [x₂ = x₂ ∨ ⊥]. *)
Example scfsubst_refl_or_bot
  : scfsubst 0 (stvar pm_sort 2) refl_or_bot
    = scfor (scfeq pm_sort (stvar pm_sort 2) (stvar pm_sort 2)) scfbot
  := idpath.

Example csubstitutable_bot {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  : CSubstitutable j b scfbot = Unit := idpath.

(** Substituting [x] for [x] is the identity on terms. *)
Lemma stsubst_self `{Funext} {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) {X : ss_sort Sg}
  (t : sterm Sg X) : stsubst j (stvar Y j) t = t.
Proof.
  induction t as [X i | c | f ts IH].
  - cbn. unfold svar_subst. destruct (dec_paths X Y) as [p | np].
    + destruct p. destruct (dec_paths i j) as [q | nq].
      * destruct q. reflexivity.
      * reflexivity.
    + reflexivity.
  - reflexivity.
  - cbn. apply ap. funext k. exact (IH k).
Qed.

(** And on formulas. *)
Lemma scfsubst_self `{Funext} {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (φ : scform Sg)
  : scfsubst j (stvar Y j) φ = φ.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ].
  - cbn. rewrite !stsubst_self. reflexivity.
  - cbn. apply ap. funext k. exact (stsubst_self j (ts k)).
  - reflexivity.
  - cbn. rewrite IHφ, IHψ. reflexivity.
  - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
    + reflexivity.
    + rewrite IH. reflexivity.
  - reflexivity.
  - cbn. rewrite IHφ, IHψ. reflexivity.
Qed.

(** * 4. Regular formulas as coherent ones *)

Fixpoint scform_of_sform {Sg : SortedSig} (φ : sform Sg) : scform Sg
  := match φ with
     | sfeq X s t => scfeq X s t
     | sfrel R ts => scfrel R ts
     | sftop => scftop
     | sfand φ ψ => scfand (scform_of_sform φ) (scform_of_sform ψ)
     | sfex X i φ => scfex X i (scform_of_sform φ)
     end.

Example scform_of_inhabited
  : scform_of_sform inhabited_sform
    = scfex pm_sort 0 (scfeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0))
  := idpath.

Lemma scfree_of_sform {Sg : SortedSig} (φ : sform Sg) (x : SVar Sg)
  : scfree (scform_of_sform φ) x = ffree φ x.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH]; cbn.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHφ, IHψ. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma scfsubst_of_sform {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  (φ : sform Sg)
  : scfsubst j b (scform_of_sform φ) = scform_of_sform (sfsubst j b φ).
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH]; cbn.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHφ, IHψ. reflexivity.
  - destruct (dec_svar (X, i) (Y, j)) as [e | ne]; cbn.
    + reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma csubstitutable_of_sform {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  (φ : sform Sg)
  : CSubstitutable j b (scform_of_sform φ) = Substitutable j b φ.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH]; cbn.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IHφ, IHψ. reflexivity.
  - rewrite IH, scfree_of_sform. reflexivity.
Qed.
