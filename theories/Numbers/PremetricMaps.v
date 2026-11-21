(** Maps between premetric spaces: nonexpanding maps (closeness at [e]
    is kept), [L]-Lipschitz maps (closeness at [e] goes to closeness at
    [L * e]), uniformly continuous maps with a modulus [mu] (closeness
    at [mu e] goes to closeness at [e]) and continuous maps (at each
    point and each [e], merely some [d] that works). A nonexpanding map
    is [1]-Lipschitz and conversely, a Lipschitz map is uniformly
    continuous with modulus [e / L], a uniformly continuous map is
    continuous, constants and the identity and the diagonal are
    nonexpanding, and each kind is closed under composition. The
    pointwise limit of [L]-Lipschitz maps into a Cauchy complete space
    is [L]-Lipschitz.

    Re-proved from Coq-HoTT Classes.theory.premetric ([NonExpanding],
    [Lipschitz], [Uniform], [Continuous], [BinaryDup]; section
    closeness: [id_nonexpanding], [BinaryDup_nonexpanding],
    [nonexpanding_lipschitz], [lipschitz_nonexpanding],
    [const_nonexpanding], [lipschitz_const], [lipschitz_uniform],
    [uniform_continuous], [lipschitz_continuous],
    [nonexpanding_continuous]; section compositions:
    [nonexpanding_compose], [lipschitz_compose],
    [lipschitz_compose_nonexpanding_r],
    [lipschitz_compose_nonexpanding_l], [uniform_compose],
    [continuous_compose]; section lipschitz_lim:
    [lipschitz_lim_lipschitz]) onto Numbers/Premetric; HoTT Book section
    11.3 for Lipschitz and non-expanding maps, there only on [Q] and
    the Cauchy reals (Definition 11.3.14); the Book's section 11.3 has
    no uniformly continuous or continuous maps. Differences: the classes are
    [IsNonExpanding], [IsLipschitz], [IsUniform] and
    [IsPremetricContinuous], the last so as not to meet
    Topology/'s [IsContinuous]; constants ask for a premetric space,
    where upstream asks only for reflexive closeness; the diagonal is
    [fun x => (x, x)], not a named [BinaryDup]; the compositions with a
    nonexpanding factor are proved directly rather than through
    [L * 1 = L]; names put the conclusion first, so upstream's
    [nonexpanding_lipschitz] is [lipschitz_nonexpanding] and its
    converse [nonexpanding_lipschitz_one], and [continuous_compose] is
    [premetric_continuous_compose], apart from Topology/'s, and
    [lipschitz_lim_lipschitz] is [lipschitz_lim]; that one asks of
    the domain only roundedness, where upstream asks a premetric space.

    Contents:
    1. The classes
    2. Identity, diagonal, constants; Lipschitz, uniform, continuous
    3. Compositions
    4. Limits of Lipschitz maps

    Layer: Numbers.

    Provenance: Coq-HoTT; module HoTT.Classes.theory.premetric
    (`NonExpanding`, `Lipschitz`, `Uniform`, `Continuous`; sections closeness
    and compositions; section lipschitz_lim since 2026-10-22); commit
    fd312335d7949eb2b29aa33ad8552d5f49018a32; 1054 upstream lines; reproved.

    License: BSD 2-clause; derived from Coq-HoTT, whose notice is kept
    verbatim in docs/sources/licenses/Coq-HoTT.md. *)

From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations Orders CRingTactic.
From Quince.Numbers Require Import Int Rationals RationalsRing RationalsField RationalsOrder RationalsMinMax QPos Premetric PremetricQ PremetricProd.
Local Open Scope hierarchy_scope.

(** * 1. The classes *)

Class IsNonExpanding {A B : Type} `{Closeness A} `{Closeness B} (f : A -> B)
  := non_expanding : forall e x y, within e x y -> within e (f x) (f y).

Class IsLipschitz {A B : Type} `{Closeness A} `{Closeness B} (f : A -> B) (L : Qpos)
  := lipschitz : forall e x y, within e x y -> within (qpos_mult L e) (f x) (f y).

Class IsUniform {A B : Type} `{Closeness A} `{Closeness B} (f : A -> B)
    (mu : Qpos -> Qpos)
  := uniform : forall e x y, within (mu e) x y -> within e (f x) (f y).

Class IsPremetricContinuous {A B : Type} `{Closeness A} `{Closeness B} (f : A -> B)
  := premetric_continuous : forall (u : A) (e : Qpos),
       merely { d : Qpos & forall v, within d u v -> within e (f u) (f v) }.

Arguments non_expanding {A B _ _} f {_ e x y} _.
Arguments lipschitz {A B _ _} f L {_ e x y} _.
Arguments uniform {A B _ _} f mu {_ e x y} _.
Arguments premetric_continuous {A B _ _} f {_} u e.

(** * 2. Identity, diagonal, constants; Lipschitz, uniform, continuous *)

Section Kinds.

  Context {A : Type} `{Closeness A}.

  Global Instance nonexpanding_id : IsNonExpanding (idmap : A -> A).
  Proof. intros e x y xi. exact xi. Qed.

  Global Instance nonexpanding_diag : IsNonExpanding (fun x : A => (x, x)).
  Proof. intros e x y xi. exact (xi, xi). Qed.

  Context {B : Type} `{Closeness B} (f : A -> B).

  Global Instance lipschitz_nonexpanding `{!IsNonExpanding f}
    : IsLipschitz f qpos_one.
  Proof.
    intros e x y xi.
    assert (r : e = qpos_mult qpos_one e) by (apply path_qpos; cbn; cring_paths).
    exact (transport (fun t => within t (f x) (f y)) r (non_expanding f xi)).
  Qed.

  Lemma nonexpanding_lipschitz_one `{!IsLipschitz f qpos_one} : IsNonExpanding f.
  Proof.
    intros e x y xi.
    assert (r : qpos_mult qpos_one e = e) by (apply path_qpos; cbn; cring_paths).
    exact (transport (fun t => within t (f x) (f y)) r (lipschitz f qpos_one xi)).
  Qed.

  Global Instance nonexpanding_const `{!IsPreMetric B} (b : B)
    : IsNonExpanding (fun _ : A => b).
  Proof. intros e x y _. exact (premetric_refl e b). Qed.

  Global Instance lipschitz_const `{!IsPreMetric B} (b : B) (L : Qpos)
    : IsLipschitz (fun _ : A => b) L.
  Proof. intros e x y _. exact (premetric_refl _ b). Qed.

  Global Instance uniform_lipschitz (L : Qpos) `{!IsLipschitz f L}
    : IsUniform f (fun e => qpos_div e L) | 5.
  Proof.
    intros e x y xi.
    exact (transport (fun t => within t (f x) (f y)) (qpos_mult_div L e)
             (lipschitz f L xi)).
  Qed.

  Global Instance continuous_uniform (mu : Qpos -> Qpos) `{!IsUniform f mu}
    : IsPremetricContinuous f | 5.
  Proof. intros u e. exact (tr (mu e; fun v => uniform f mu)). Qed.

  Definition continuous_lipschitz (L : Qpos) `{!IsLipschitz f L}
    : IsPremetricContinuous f := _.

  Definition continuous_nonexpanding `{!IsNonExpanding f}
    : IsPremetricContinuous f := _.

End Kinds.

(** Instance search reaches continuity of the diagonal of [Q] through
    nonexpanding, Lipschitz and uniform. *)
Example continuous_diag_Q : IsPremetricContinuous (fun q : Q => (q, q)) := _.

(** * 3. Compositions *)

Section Compositions.

  Context {A B C : Type} `{Closeness A} `{Closeness B} `{Closeness C}
    (g : B -> C) (f : A -> B).

  Global Instance nonexpanding_compose `{!IsNonExpanding g} `{!IsNonExpanding f}
    : IsNonExpanding (g o f).
  Proof. intros e x y xi. exact (non_expanding g (non_expanding f xi)). Qed.

  Global Instance lipschitz_compose (Lg Lf : Qpos)
    `{!IsLipschitz g Lg} `{!IsLipschitz f Lf}
    : IsLipschitz (g o f) (qpos_mult Lg Lf).
  Proof.
    intros e x y xi.
    assert (r : qpos_mult Lg (qpos_mult Lf e) = qpos_mult (qpos_mult Lg Lf) e)
      by (apply path_qpos; cbn; cring_paths).
    exact (transport (fun t => within t (g (f x)) (g (f y))) r
             (lipschitz g Lg (lipschitz f Lf xi))).
  Qed.

  Global Instance lipschitz_compose_nonexpanding_r (L : Qpos)
    `{!IsLipschitz g L} `{!IsNonExpanding f}
    : IsLipschitz (g o f) L.
  Proof. intros e x y xi. exact (lipschitz g L (non_expanding f xi)). Qed.

  Global Instance lipschitz_compose_nonexpanding_l (L : Qpos)
    `{!IsNonExpanding g} `{!IsLipschitz f L}
    : IsLipschitz (g o f) L.
  Proof. intros e x y xi. exact (non_expanding g (lipschitz f L xi)). Qed.

  Global Instance uniform_compose (mu mu' : Qpos -> Qpos)
    `{!IsUniform g mu} `{!IsUniform f mu'}
    : IsUniform (g o f) (mu' o mu).
  Proof. intros e x y xi. exact (uniform g mu (uniform f mu' xi)). Qed.

  Global Instance premetric_continuous_compose
    `{!IsPremetricContinuous g} `{!IsPremetricContinuous f}
    : IsPremetricContinuous (g o f).
  Proof.
    intros u e.
    pose proof (premetric_continuous g (f u) e) as m. strip_truncations.
    destruct m as [d E].
    pose proof (premetric_continuous f u d) as m'. strip_truncations.
    destruct m' as [d' E'].
    exact (tr (d'; fun v xi => E (f v) (E' v xi))).
  Qed.

End Compositions.

Example lipschitz_compose_Q
  : IsLipschitz ((fun q : Q => (q, q)) o (idmap : Q -> Q)) qpos_one := _.

(** * 4. Limits of Lipschitz maps *)

Section LipschitzLim.

  Context {A B : Type} `{Closeness A} `{Closeness B} `{!IsRounded A} `{!IsPreMetric B}
    {Blim : Lim B} `{!IsCauchyComplete B}.

  (** The pointwise limit of [L]-Lipschitz maps is [L]-Lipschitz. *)
  Global Instance lipschitz_lim (s : Approximation (A -> B)) (L : Qpos)
    `{!forall e, IsLipschitz (s e) L}
    : IsLipschitz (lim s) L.
  Proof.
    intros e x y xi.
    pose proof (fst (within_rounded _ _ _) xi) as m. strip_truncations.
    destruct m as [d [d' [p xi']]].
    assert (r : qpos_plus (qpos_mult L d) (qpos_mult L d') = qpos_mult L e)
      by (rewrite p; apply path_qpos; cbn; cring_paths).
    rewrite <- r.
    apply (lim_same_distance (approx_at s x) (approx_at s y)).
    intros d0 n. apply within_plus. exact (lipschitz (s n) L xi').
  Qed.

End LipschitzLim.
