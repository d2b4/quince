(** Sylow subgroups by their order are exactly the maximal [p]-subgroups.
    Let [pᴺ] be the largest power of the prime [p] dividing [|G|]
    (SylowSet.v's [sylow_exponent]). A subgroup of a finite group is
    Sylow by its order (Sylow.v's [IsSylow]) exactly when its order is
    [pᴺ]. A maximal [p]-subgroup is a [p]-subgroup that contains every
    [p]-subgroup containing it. A Sylow subgroup is one: a [p]-subgroup
    [Q ⊇ P] has order dividing [|G|], so at most [pᴺ = |P|], and then
    [Q = P]. Conversely a maximal [p]-subgroup lies in some Sylow
    subgroup (SylowConjugate.v's [pgroup_le_sylow]), which by maximality
    has the same elements, so its order is [pᴺ] too. So the two
    definitions of a Sylow subgroup agree for a finite group, and a
    maximal [p]-subgroup has order [pᴺ].

    Original. The statements are Mathlib's: its definition of
    [Sylow p G] (a [p]-subgroup with [P ≤ Q → Q = P] for every
    [p]-subgroup [Q]), [Sylow.ofCard] (a subgroup of order [pᴺ] is
    Sylow) and [Sylow.card_eq_multiplicity] (a Sylow subgroup has order
    [pᴺ]), in GroupTheory.Sylow; nothing is copied. Here the group is
    finite, subgroups are predicates, maximality concludes [Q ⊆ P]
    rather than [Q = P] (with [P ⊆ Q] given, the same elements), and all
    is under Univalence, as SylowConjugate.v is.

    Contents:
    1. Sylow subgroups are those of order [pᴺ]
    2. Maximal [p]-subgroups
    3. The two definitions agree

    Layer: Algebra.

    Provenance: original.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import Basics Types Truncations.Core Spaces.Nat.Core.
From Quince.Combinatorics Require Import FiniteTypes NatDivision NatPow ClassCount.
From Quince.Hierarchy Require Import Monoid.
From Quince.Algebra Require Import Subgroup LeftCoset Lagrange PGroup Sylow ConjugateSubgroup
  SylowConjugate SylowSet.

Local Open Scope nat_scope.

Section SylowMaximal.
  Context {ua : Univalence} {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A}
    `{!IsGroup op e inv} `{!Finite A} (p : Prime).

  Local Notation N := (sylow_exponent (e := e) p).

  (** * 1. Sylow subgroups are those of order [pᴺ] *)

  (** A subgroup is Sylow by its order exactly when its order is [pᴺ]; the backward
      direction with [issylow_maxpgroup] below is Mathlib's [Sylow.ofCard]. *)
  Theorem issylow_iff_fcard (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)}
    : IsSylow p P <-> fcard (subgroup_carrier P) = nat_pow p N.
  Proof.
    split.
    - intro s. exact (fst s.2 @ ap (nat_pow p) (issylow_exponent p P s)).
    - intro h. exists N. split. 1: exact h.
      unfold sylow_exponent. exact (snd (max_prime_power p _ (fcard A) (fcard_pos e)).2).
  Qed.

  (** * 2. Maximal [p]-subgroups *)

  (** A subgroup contained in another has at most as many elements. *)
  Lemma fcard_subgroup_le (P Q : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} `{!IsSubgroup op e inv Q} `{!Finite (subgroup_carrier Q)}
    (sub : forall x, P x -> Q x)
    : fcard (subgroup_carrier P) <= fcard (subgroup_carrier Q).
  Proof.
    apply (leq_inj_finite (fun u : subgroup_carrier P => (u.1; sub u.1 u.2) : subgroup_carrier Q)).
    intros y. apply hprop_allpath. intros [u hu] [v hv].
    apply path_sigma_hprop. apply path_sigma_hprop. exact (ap pr1 hu @ (ap pr1 hv)^).
  Qed.

  (** A maximal [p]-subgroup, Mathlib's definition of a Sylow subgroup: a [p]-subgroup
      containing every [p]-subgroup that contains it. *)
  Definition IsMaxPGroup (P : A -> Type) `{Finite (subgroup_carrier P)} : Type
    := IsPGroup p (subgroup_carrier P)
       * (forall (Q : A -> Type) (iQ : IsSubgroup op e inv Q) (fQ : Finite (subgroup_carrier Q)),
            IsPGroup p (subgroup_carrier Q) -> (forall x, P x -> Q x) -> forall x, Q x -> P x).

  Example ismaxpgroup_pgroup (P : A -> Type) `{Finite (subgroup_carrier P)}
    (m : IsMaxPGroup P) : IsPGroup p (subgroup_carrier P) := fst m.

  (** * 3. The two definitions agree *)

  (** A Sylow subgroup is a maximal [p]-subgroup. *)
  Theorem issylow_maxpgroup (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} (s : IsSylow p P) : IsMaxPGroup P.
  Proof.
    split. 1: exact (s.1; fst s.2).
    intros Q iQ fQ [m hm] sub.
    apply (subset_fcard_eq Q P sub).
    refine (ap (fun fY => @fcard _ fY) (path_ishprop _ fQ) @ _
            @ ap (fun fY => @fcard _ fY) (path_ishprop Finite1 _)).
    apply leq_antisym. 2: exact (fcard_subgroup_le P Q sub).
    (* [|Q| = pᵐ] divides [|G|], so [m] is at most [P]'s exponent. *)
    rewrite hm, (fst s.2). apply nat_pow_le_exp. 1: exact (lt_trans _ (gt_one_isprime (n := p))).
    apply leq_iff_not_gt. intro l. apply (snd s.2).
    refine (nat_divides_trans (nat_pow_divides_le p _ _ l) _).
    rewrite <- hm. exact (divides_fcard_subgroup (op := op) (e := e) (inv := inv) Q).
  Qed.

  (** A maximal [p]-subgroup has order [pᴺ], Mathlib's [Sylow.card_eq_multiplicity]. *)
  Theorem maxpgroup_fcard (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} (m : IsMaxPGroup P)
    : fcard (subgroup_carrier P) = nat_pow p N.
  Proof.
    pose proof (sylow_exists (op := op) (e := e) (inv := inv) p) as S0. strip_truncations.
    destruct S0 as [P0 [i0 [f0 s0]]].
    (* [P] lies in a Sylow subgroup [S], and by maximality [S] lies in [P]. *)
    pose proof (pgroup_le_sylow p P0 s0 P (fst m)) as S. strip_truncations.
    destruct S as [[S [iS [fS sS]]] sub].
    pose proof (snd m S iS fS (sS.1; fst sS.2) sub) as back.
    refine (_ @ fst (issylow_iff_fcard S) sS).
    exact (fcard_equiv' (equiv_functor_sigma_id (fun x => equiv_iff_hprop (sub x) (back x)))).
  Qed.

  (** A subgroup is Sylow by its order exactly when it is a maximal [p]-subgroup. *)
  Corollary issylow_iff_maxpgroup (P : A -> Type) `{!IsSubgroup op e inv P}
    `{!Finite (subgroup_carrier P)} : IsSylow p P <-> IsMaxPGroup P.
  Proof.
    split.
    - exact (issylow_maxpgroup P).
    - intro m. exact (snd (issylow_iff_fcard P) (maxpgroup_fcard P m)).
  Qed.
End SylowMaximal.
