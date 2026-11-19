(** The integral through finite partitions, over any chart integral. For a chart integral
    [cint : F -> I -> R] of forms [F] through charts [I], and multiples [mult : B -> F -> F] of a
    form by bumps [B], a partition of [w] is a list of charts with bumps, and [partition_value]
    sums the integrals of the multiples through their charts. When a multiple splits over any
    partition and the integral of a product of two bumps is one value through both charts, two
    partitions give one value ([partition_value_unique]), Michor's double sum. The number every
    partition gives ([PartitionValue]) is then a proposition when a partition exists, and exists
    without choosing one ([partition_value_of]).

    The oriented atlas ([Differential/PartitionIntegral], [ManifoldIntegral]) and the oriented
    atlas with boundary ([HalfPartitionIntegral], [HalfIntegral]) are its two instances.

    Original. Michor, *Topics in Differential Geometry* (2008), author's PDF, 10.3 (p. 125),
    the double sum in the lemma there, and 10.7 (p. 128), the integral.

    Contents:
    1. The double sum
    2. The value every partition gives

    Layer: Differential.

    License: MIT (this repository's LICENSE). Original. *)

From HoTT Require Import ExcludedMiddle Types.Universe.
From HoTT Require Import Basics Types Truncations.Core.
From Quince.Hierarchy Require Import Operations Notations List.
From Quince.Combinatorics Require Import ListSum ListSumMap.
From Quince.Reals Require Import Axioms.
From Quince.Differential Require Import LabelSum ChartSum.

Local Open Scope hierarchy_scope.

(** The hypotheses the statements take once [R] is the cuts of
    Reals/Dedekind; a statement that does not use them does not take them. *)
Section Classical.
Context `{lem : ExcludedMiddle} `{ua : Univalence}.

Section PartitionValue.

  Context {F I B : Type} (cint : F -> I -> R) (mult : B -> F -> F).

  (** * 1. The double sum *)

  Definition partition_value (w : F) (t : list (I * B)) : R
    := list_sum (list_map (fun e => cint (mult (snd e) w) (fst e)) t).

  (** Michor's double sum: every multiple of [w] by a bump splits over a partition [P] of
      [w], and the integral of a product of two bumps has one value through both charts. *)
  Theorem partition_value_unique (Bump : I -> B -> Type) (w : F) (P : list (I * B) -> Type)
    (bump : forall s, P s -> forall e, InList e s -> Bump (fst e) (snd e))
    (split : forall f i, Bump i f -> forall s, P s
             -> cint (mult f w) i = list_sum (list_map (fun e => cint (mult (snd e) (mult f w)) i) s))
    (swap : forall f g i j, Bump i f -> Bump j g
            -> cint (mult g (mult f w)) i = cint (mult f (mult g w)) j)
    (t u : list (I * B)) (ht : P t) (hu : P u)
    : partition_value w t = partition_value w u.
  Proof.
    unfold partition_value.
    rewrite (list_sum_map_ext _ _ t (fun e ie => split _ _ (bump t ht e ie) u hu)).
    rewrite (list_sum_map_ext _ (fun b => list_sum (list_map (fun e => cint (mult (snd e) (mult (snd b) w)) (fst b)) t)) u
               (fun b ib => split _ _ (bump u hu b ib) t ht)).
    refine (list_sum_map_swap _ t u @ _).
    refine (list_sum_map_ext _ _ u (fun b ib => list_sum_map_ext _ _ t (fun e ie => _))).
    exact (swap _ _ _ _ (bump t ht e ie) (bump u hu b ib)).
  Qed.

  Example partition_value_nil (w : F) : partition_value w nil = 0
    := idpath.

  (** On one partition of three forms, the integral of each multiple additive. *)
  Lemma partition_value_plus (a b c : F) (t : list (I * B))
    (h : forall e, InList e t
         -> cint (mult (snd e) c) (fst e) = cint (mult (snd e) a) (fst e) + cint (mult (snd e) b) (fst e))
    : partition_value c t = partition_value a t + partition_value b t.
  Proof.
    unfold partition_value. rewrite <- list_sum_map_plus. exact (list_sum_map_ext _ _ t h).
  Qed.

  (** * 2. The value every partition gives *)

  Context `{Funext} (P : F -> list (I * B) -> Type).

  Definition PartitionValue (w : F) : Type
    := {v : R & forall t, P w t -> partition_value w t = v}.

  Lemma ishprop_partitionvalue (w : F) (ex : merely {t : list (I * B) & P w t})
    : IsHProp (PartitionValue w).
  Proof.
    apply hprop_allpath. intros [r hr] [r' hr'].
    apply path_sigma_hprop. cbn.
    strip_truncations. destruct ex as [t ht].
    exact ((hr t ht)^ @ hr' t ht).
  Qed.

  (** Through any partition, when two give one value. *)
  Definition partition_value_of (w : F) (ex : merely {t : list (I * B) & P w t})
    (uniq : forall t u, P w t -> P w u -> partition_value w t = partition_value w u)
    : PartitionValue w
    := @Trunc_rec (-1) _ _ (ishprop_partitionvalue w ex)
         (fun c : {t : list (I * B) & P w t} =>
            (partition_value w c.1; fun t ht => uniq t c.1 ht c.2))
         ex.

  Lemma partition_value_of_eq (w : F) (ex : merely {t : list (I * B) & P w t})
    (uniq : forall t u, P w t -> P w u -> partition_value w t = partition_value w u)
    (t : list (I * B)) (ht : P w t)
    : (partition_value_of w ex uniq).1 = partition_value w t.
  Proof. exact ((partition_value_of w ex uniq).2 t ht)^. Qed.

  (** Every partition giving [r], so does the value. *)
  Lemma partition_value_of_const (w : F) (ex : merely {t : list (I * B) & P w t})
    (uniq : forall t u, P w t -> P w u -> partition_value w t = partition_value w u)
    (r : R) (h : forall t, P w t -> partition_value w t = r)
    : (partition_value_of w ex uniq).1 = r.
  Proof.
    refine (Trunc_rec _ ex). intros [t ht].
    exact (partition_value_of_eq w ex uniq t ht @ h t ht).
  Qed.

End PartitionValue.

(** With the reals as forms, the identity as chart integral and products as multiples, the
    value of a one-entry list is its weight times [w]. *)
Example partition_value_weights (w : R)
  : partition_value (I := Unit) (fun x _ => x) (fun f x => f * x) w ((tt, 1) :: nil)
    = 1 * w + 0
  := idpath.

End Classical.
