# Hints: 32. Coq-HoTT outside the closed core

Hints for the absent original nodes of section 32 of the [concept
map](../concept-map/32-coq-hott-outside-core.md); [README.md](README.md)
says what a hint holds. The statements below typecheck, with their proofs
`Admitted` unless a proof is shown, against Quince `f34319d0`.

The rows follow the HoTT Book, first edition (printed page = PDF page − 12
in the runner library's copy), and four arXiv papers whose printed page is
the PDF page: Buchholtz, Christensen, Taxerås Flaten and Rijke
(2301.02636v1); Christensen, Opie, Rijke and Scoccola (1807.04155v4); Rijke,
Shulman and Spitters (1706.07526v6); and Christensen (2109.06670v3).

## Finite types (b2)

Short hint: the Book's proofs of Lemma 10.2.9 and Corollaries 10.2.11
and 10.2.13 are complete, given Schröder–Bernstein (Theorem 10.2.10)
and Cantor (Theorem 10.2.12), which Quince has. This row continues
Finite types (b), `OrderTheory/Cardinal` and `Injection`.

**Statements.** HoTT Book, first edition, section 10.2.

- F1. Lemma 10.2.9, p. 354: for (i) an injection `A → B` and (ii) a
  surjection `B → A`, under excluded middle: given `a₀ : A`,
  (i) → (ii); so if `A` is merely inhabited, (i) → merely (ii); under
  the axiom of choice, (ii) → merely (i).
- F2. Corollary 10.2.11, p. 355: under excluded middle,
  `(α ≤ β) → (β ≤ α) → (α = β)` for cardinals.
- F3. Corollary 10.2.13, p. 355: under excluded middle, for every
  cardinal `α` there is `β` with `α ≤ β` and `α ≠ β`; the proof takes
  `β = 2^α`.
- F4. Compatibility of `≤` with the semiring operations: the sentence
  "We may likewise show that cardinal inequality is compatible with the
  semiring operations." (p. 354, just before Lemma 10.2.9), with no
  proof.

Departures, on purpose: F1's sets are `IsHSet` types (`HSet` in the
choice bullet, since `AxiomOfChoice` quantifies over `HSet`); F3's `β`
is data; F4 is stated on the right factor (`a + c`, `a * c`); the left
forms follow by `card_plus_comm` and `card_mult_comm`.

**Route.** The Book's. F1: decide the fibre of `f` at `b`, a
proposition since `f` is injective into a set (p. 354). F2: strip
truncations and apply `schroeder_bernstein_hset`, then `path_hset`
(p. 355). F3: `a ↦ (a' ↦ decide (a = a'))` is injective, and an
injection `(A → 2) → A` with the constant map as point would give, by
F1, a surjection `A → (A → 2)`, which `cantor_bool` refutes (p. 355).
F4: `functor_sum f idmap` and `functor_prod f idmap` are injective.

**Lemmas in build order.**

L1. F1, first bullet, as a retraction, then as the Book states it.

```coq
Lemma injection_retraction `{ExcludedMiddle} (a0 : A) (f : A -> B) `{!IsInjective f}
  : {g : B -> A & forall a, g (f a) = a}.
Lemma injection_surjection `{ExcludedMiddle} (a0 : A) (f : A -> B) `{!IsInjective f}
  : {g : B -> A & IsSurjection g}.
```

L2. F1, second bullet. L1 and L2 sit in a section with
``Context {A B : Type} `{IsHSet A} `{IsHSet B}.``

```coq
Lemma injection_surjection_merely `{ExcludedMiddle} (ha : merely A)
  : merely {f : A -> B & IsInjective f} -> merely {g : B -> A & IsSurjection g}.
```

L3. F1, third bullet.

```coq
Lemma surjection_injection_merely (ac : AxiomOfChoice) (A B : HSet) (g : B -> A)
  `{!IsSurjection g} : merely {f : A -> B & IsInjective f}.
```

L4, L5. F4. L4 to L7 sit in a section with `` Context `{Univalence}. ``

```coq
Lemma leq_card_plus_r (a b c : Card) : leq_card a b -> leq_card (a + c) (b + c).
Lemma leq_card_mult_r (a b c : Card) : leq_card a b -> leq_card (a * c) (b * c).
```

L6. F2.

```coq
Theorem leq_card_antisym `{ExcludedMiddle} (a b : Card)
  : leq_card a b -> leq_card b a -> a = b.
```

L7. F3.

```coq
Theorem card_lt_power `{ExcludedMiddle} (a : Card)
  : {b : Card & prod (leq_card a b) (a <> b)}.
```

A test, proved by `idpath`: the witness `2^α` is `exp_card α 2`, whose
argument order is (exponent, base).

```coq
Example exp_card_bool_unit `{Funext}
  : exp_card (card Unit) (card Bool) = tr (Build_HSet (Unit -> Bool)) := idpath.
```

**Already in Quince.** `OrderTheory/Cardinal`: `Card`, `card`,
`leq_card` (merely an injection), `exp_card`, `leq_card_refl`,
`leq_card_trans`, `card_plus_comm`, `card_mult_comm`.
`OrderTheory/Choice`: `AxiomOfChoice`. `OrderTheory/Injection`:
`Injection`, `InjectsInto`. `Combinatorics/SchroederBernstein`:
`schroeder_bernstein_hset` (Theorem 10.2.10, under `ExcludedMiddle` and
`Funext`). `Combinatorics/Cantor`: `cantor_bool` (no surjection
`A → (A → Bool)`, Theorem 10.2.12). `Cardinal`'s header says Lemma
10.2.9 to Corollary 10.2.13 are not there; nothing else states them.

**Obstacles.** `ExcludedMiddle` is a hypothesis of F1's first two
bullets, F2 and F3, as in the Book; F1's third bullet takes
`AxiomOfChoice` as an argument. Layer: L6 and L7 need
`Combinatorics/SchroederBernstein` and `Cantor`, which `OrderTheory/`
may not import (preamble), so they go to `Algebra/` unless the owner
changes the layer table. Re-proving Cantor's diagonal locally would
avoid `Cantor` for L7, but not Schröder–Bernstein for L6.

**Split.** Sub-nodes Finite types (b2a) and (b2b).

- (b2a) L1 to L5, F1 and F4: `OrderTheory/CardinalOrder.v`. Locators
  p. 354.
- (b2b) L6, L7 and the test, F2 and F3: `Algebra/CardinalAntisym.v`,
  after (b2a). Locators p. 355.

**Faults in the source.** None found on pp. 354–355.

**Checked against.** The HoTT Book, first edition, pp. 354–355 (rendered
pages). The Quince declarations named were found by `git grep` at
`5b0ed38c`; the statements typecheck at `f34319d0`, with their proofs
`Admitted` unless a proof is shown, in a scratch file outside the
repository.
