(** Jacobs's many-typed first-order formulas, over the signatures,
    terms and named variables of [Logic/SortedRegularSyntax]. A
    first-order formula ([sfoform]) is a coherent formula of
    [Logic/SortedCoherentSyntax] or an implication [φ ⊃ ψ] or a
    universal quantification [∀x : σ. φ] binding a named variable.
    Negation [¬φ] is [φ ⊃ ⊥] ([sfo_not]).

    Free variables ([sfofree]) are a predicate on variables.
    Substitution [sfosubst j b φ] of a term [b] for the variable
    [(Y, j)] replaces its free occurrences and does not rename bound
    variables; the side condition that no free variable of [b] becomes
    bound is [FoSubstitutable]. The free variables of [φ[b/y]] are
    those of [φ] but [y], and those of [b] ([sfofree_sfosubst]); every
    free variable of [φ] other than [y] stays free
    ([sfofree_sfosubst_keep]); substituting a variable for itself
    changes nothing ([sfosubst_self]) and is always allowed
    ([fosubstitutable_self]). The coherent formulas are first-order
    ones ([sfoform_of_scform]), with the same free variables and the
    same substitutions.

    Original, following Jacobs, *Categorical Logic and Type Theory*
    (Elsevier, 1999), section 4.1: atomic propositions and the
    connectives [⊃], [∀] and the rest, p. 223, and negation [¬φ] as
    [φ ⊃ ⊥], p. 224. Differences: as in
    [Logic/SortedCoherentSyntax], Jacobs's predicate symbols are
    relation symbols, its signatures have constants and sorts with
    decidable equality, and substitution does not rename bound
    variables but carries a side condition.

    Contents:
    1. Formulas
    2. Free variables
    3. Substitution
    4. Coherent formulas as first-order ones

    Layer: Logic.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics.
From Quince.Hierarchy Require Import FinSets.
From Quince.Logic Require Import SortedRegularSyntax SortedCoherentSyntax.

(** * 1. Formulas *)

Inductive sfoform (Sg : SortedSig) : Type :=
| sfoeq (X : ss_sort Sg) : sterm Sg X -> sterm Sg X -> sfoform Sg
| sforel (R : ss_rel Sg) : (forall k : Fin (ss_rel_arity R), sterm Sg (ss_rel_dom R k)) -> sfoform Sg
| sfotop : sfoform Sg
| sfoand : sfoform Sg -> sfoform Sg -> sfoform Sg
| sfoex (X : ss_sort Sg) (i : nat) : sfoform Sg -> sfoform Sg
| sfobot : sfoform Sg
| sfoor : sfoform Sg -> sfoform Sg -> sfoform Sg
| sfoimp : sfoform Sg -> sfoform Sg -> sfoform Sg
| sfoall (X : ss_sort Sg) (i : nat) : sfoform Sg -> sfoform Sg.

Arguments sfoeq {Sg} X s t.
Arguments sforel {Sg} R ts.
Arguments sfotop {Sg}.
Arguments sfoand {Sg} φ ψ.
Arguments sfoex {Sg} X i φ.
Arguments sfobot {Sg}.
Arguments sfoor {Sg} φ ψ.
Arguments sfoimp {Sg} φ ψ.
Arguments sfoall {Sg} X i φ.

(** Negation: [¬φ] is [φ ⊃ ⊥]. *)
Definition sfo_not {Sg : SortedSig} (φ : sfoform Sg) : sfoform Sg := sfoimp φ sfobot.

(** [∀x₀. ¬¬(x₀ = x₀)] in the pointed magma signature. *)
Example all_not_not_refl : sfoform pointed_magma_rsig
  := sfoall pm_sort 0 (sfo_not (sfo_not (sfoeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)))).

Example sfo_not_unfold {Sg : SortedSig} (φ : sfoform Sg) : sfo_not φ = sfoimp φ sfobot
  := idpath.

(** * 2. Free variables *)

Fixpoint sfofree {Sg : SortedSig} (φ : sfoform Sg) (x : SVar Sg) : Type
  := match φ with
     | sfoeq _ s t => tfree s x + tfree t x
     | sforel R ts => {k : Fin (ss_rel_arity R) & tfree (ts k) x}
     | sfotop | sfobot => Empty
     | sfoand φ ψ | sfoor φ ψ | sfoimp φ ψ => sfofree φ x + sfofree ψ x
     | sfoex Y i φ | sfoall Y i φ => sfofree φ x * ((Y, i) <> x)
     end.

Example sfofree_all_not_not_refl (x : SVar pointed_magma_rsig)
  : sfofree all_not_not_refl x
    = ((((((pm_sort, 0%nat) = x) + ((pm_sort, 0%nat) = x)) + Empty) + Empty)
       * ((pm_sort, 0%nat) <> x))
  := idpath.

(** * 3. Substitution *)

Section Subst.

  Context {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y).

  (** No renaming: under a binder of [(Y, j)] nothing is substituted. *)
  Fixpoint sfosubst (φ : sfoform Sg) : sfoform Sg
    := match φ with
       | sfoeq X s t => sfoeq X (stsubst j b s) (stsubst j b t)
       | sforel R ts => sforel R (fun k => stsubst j b (ts k))
       | sfotop => sfotop
       | sfoand φ ψ => sfoand (sfosubst φ) (sfosubst ψ)
       | sfoex X i φ => match dec_svar (X, i) (Y, j) with
                        | inl _ => sfoex X i φ
                        | inr _ => sfoex X i (sfosubst φ)
                        end
       | sfobot => sfobot
       | sfoor φ ψ => sfoor (sfosubst φ) (sfosubst ψ)
       | sfoimp φ ψ => sfoimp (sfosubst φ) (sfosubst ψ)
       | sfoall X i φ => match dec_svar (X, i) (Y, j) with
                         | inl _ => sfoall X i φ
                         | inr _ => sfoall X i (sfosubst φ)
                         end
       end.

  (** No free variable of [b] becomes bound. *)
  Fixpoint FoSubstitutable (φ : sfoform Sg) : Type
    := match φ with
       | sfoeq _ _ _ | sforel _ _ | sfotop | sfobot => Unit
       | sfoand φ ψ | sfoor φ ψ | sfoimp φ ψ => FoSubstitutable φ * FoSubstitutable ψ
       | sfoex X i φ | sfoall X i φ
         => ((X, i) = (Y, j))
            + ((sfofree φ (Y, j) -> ~ tfree b (X, i)) * FoSubstitutable φ)
       end.

  (** The free variables of [φ[b/y]] are those of [φ] but [y], and
      those of [b]. *)
  Lemma sfofree_sfosubst (φ : sfoform Sg) (x : SVar Sg)
    : sfofree (sfosubst φ) x -> (sfofree φ x * ((Y, j) <> x)) + tfree b x.
  Proof.
    induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ
                   | φ IHφ ψ IHψ | X i φ IH].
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
    - intros [h | h].
      + destruct (IHφ h) as [[h' n] | h']; [exact (inl (inl h', n)) | exact (inr h')].
      + destruct (IHψ h) as [[h' n] | h']; [exact (inl (inr h', n)) | exact (inr h')].
    - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
      + intros [h n]. left. refine ((h, n), _). intro e'. exact (n (e @ e')).
      + intros [h n]. destruct (IH h) as [[h' n'] | h'].
        * exact (inl ((h', n), n')).
        * exact (inr h').
  Qed.

  (** A free variable other than [y] stays free. *)
  Lemma sfofree_sfosubst_keep (φ : sfoform Sg) (x : SVar Sg)
    : sfofree φ x -> (Y, j) <> x -> sfofree (sfosubst φ) x.
  Proof.
    induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ
                   | φ IHφ ψ IHψ | X i φ IH];
      intros h n.
    - destruct h as [h | h];
        [exact (inl (tfree_stsubst_keep j b s x h n))
        | exact (inr (tfree_stsubst_keep j b t x h n))].
    - destruct h as [k h]. exact (k; tfree_stsubst_keep j b (ts k) x h n).
    - destruct h.
    - destruct h as [h | h]; [exact (inl (IHφ h n)) | exact (inr (IHψ h n))].
    - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
      + exact h.
      + exact (IH (fst h) n, snd h).
    - destruct h.
    - destruct h as [h | h]; [exact (inl (IHφ h n)) | exact (inr (IHψ h n))].
    - destruct h as [h | h]; [exact (inl (IHφ h n)) | exact (inr (IHψ h n))].
    - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
      + exact h.
      + exact (IH (fst h) n, snd h).
  Qed.

End Subst.

Arguments sfosubst {Sg Y} j b φ.
Arguments FoSubstitutable {Sg Y} j b φ.

(** [(∀x₀. ¬¬(x₀ = x₀))[x₂/x₀]] is unchanged: [x₀] is bound. *)
Example sfosubst_all_not_not_refl
  : sfosubst 0 (stvar pm_sort 2) all_not_not_refl = all_not_not_refl
  := idpath.

(** [(¬(x₀ = x₀))[x₂/x₀]] is [¬(x₂ = x₂)]. *)
Example sfosubst_not_refl
  : sfosubst 0 (stvar pm_sort 2) (sfo_not (sfoeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)))
    = sfo_not (sfoeq pm_sort (stvar pm_sort 2) (stvar pm_sort 2))
  := idpath.

(** Substituting [x] for [x] is the identity. *)
Lemma sfosubst_self `{Funext} {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (φ : sfoform Sg)
  : sfosubst j (stvar Y j) φ = φ.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ
                 | φ IHφ ψ IHψ | X i φ IH].
  - cbn. rewrite !stsubst_self. reflexivity.
  - cbn. apply ap. funext k. exact (stsubst_self j (ts k)).
  - reflexivity.
  - cbn. rewrite IHφ, IHψ. reflexivity.
  - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
    + reflexivity.
    + rewrite IH. reflexivity.
  - reflexivity.
  - cbn. rewrite IHφ, IHψ. reflexivity.
  - cbn. rewrite IHφ, IHψ. reflexivity.
  - cbn. destruct (dec_svar (X, i) (Y, j)) as [e | ne].
    + reflexivity.
    + rewrite IH. reflexivity.
Qed.

(** And it is always allowed: a variable [x] becomes bound only under
    a binder of [x] itself. *)
Lemma fosubstitutable_self {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (φ : sfoform Sg)
  : FoSubstitutable j (stvar Y j) φ.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ
                 | φ IHφ ψ IHψ | X i φ IH]; cbn; try exact tt; try exact (IHφ, IHψ).
  all: destruct (dec_svar (X, i) (Y, j)) as [e | n];
    [exact (inl e) | exact (inr ((fun _ e => n e^), IH))].
Qed.

(** * 4. Coherent formulas as first-order ones *)

Fixpoint sfoform_of_scform {Sg : SortedSig} (φ : scform Sg) : sfoform Sg
  := match φ with
     | scfeq X s t => sfoeq X s t
     | scfrel R ts => sforel R ts
     | scftop => sfotop
     | scfand φ ψ => sfoand (sfoform_of_scform φ) (sfoform_of_scform ψ)
     | scfex X i φ => sfoex X i (sfoform_of_scform φ)
     | scfbot => sfobot
     | scfor φ ψ => sfoor (sfoform_of_scform φ) (sfoform_of_scform ψ)
     end.

Example sfoform_of_refl_or_bot
  : sfoform_of_scform refl_or_bot
    = sfoor (sfoeq pm_sort (stvar pm_sort 0) (stvar pm_sort 0)) sfobot
  := idpath.

Lemma sfofree_of_scform {Sg : SortedSig} (φ : scform Sg) (x : SVar Sg)
  : sfofree (sfoform_of_scform φ) x = scfree φ x.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ]; cbn;
    try reflexivity; try (rewrite IHφ, IHψ; reflexivity).
  rewrite IH. reflexivity.
Qed.

Lemma sfosubst_of_scform {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  (φ : scform Sg)
  : sfosubst j b (sfoform_of_scform φ) = sfoform_of_scform (scfsubst j b φ).
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ]; cbn;
    try reflexivity; try (rewrite IHφ, IHψ; reflexivity).
  destruct (dec_svar (X, i) (Y, j)) as [e | ne]; cbn.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma fosubstitutable_of_scform {Sg : SortedSig} {Y : ss_sort Sg} (j : nat) (b : sterm Sg Y)
  (φ : scform Sg)
  : FoSubstitutable j b (sfoform_of_scform φ) = CSubstitutable j b φ.
Proof.
  induction φ as [X s t | R ts | | φ IHφ ψ IHψ | X i φ IH | | φ IHφ ψ IHψ]; cbn;
    try reflexivity; try (rewrite IHφ, IHψ; reflexivity).
  rewrite IH, sfofree_of_scform. reflexivity.
Qed.
