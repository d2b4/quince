# agda-unimath

- Upstream: <https://github.com/UniMath/agda-unimath>
- License: MIT, `LICENSE.md` in the repository, read 2026-10-22 at the
  commit below; kept verbatim in `docs/sources/licenses/agda-unimath.md`.
  It permits derivative work; the one obligation is that the copyright
  and permission notice accompany copies and substantial portions. No
  share-alike, no `NOTICE` file. Adapted files are MIT, each header
  naming the notice file and the upstream modules and authors.
- Commit the first port read from: `75518656f287c203b41cb7f71df46e02b987a084`
  (2026-10-18).
- Route: the Agda proofs are read for statements and proof plans and
  written onto Quince's hierarchy and the kernel's notions
  (`IsSurjection`, `HProp`, `merely`); a decidable subtype is a map to
  `Bool`.

| agda-unimath module | Quince file | Upstream lines | Port kind |
| --- | --- | --- | --- |
| foundation.lawveres-fixed-point-theorem, foundation.cantors-theorem, set-theory.cantors-diagonal-argument | `theories/Combinatorics/Cantor.v` | 65, 223, 195 | adapted |
| foundation.cantors-theorem (lines 131–198), foundation.double-negation-stable-propositions, logic.de-morgan-propositions | `theories/Combinatorics/CantorStable.v` | 223, 466, 354 | adapted |
| set-theory.countable-sets | `theories/Combinatorics/Countable.v` | 609 | adapted |
| set-theory.countable-sets (lines 97–120, 185–303, 523–599) | `theories/Combinatorics/CountableEmbed.v` | 609 | adapted |
| foundation.perfect-images, foundation.cantor-schroder-bernstein-decidable-embeddings, foundation.cantor-schroder-bernstein-escardo | `theories/Combinatorics/SchroederBernstein.v` | 520, 351, 110 | adapted |
| foundation.cantor-schroder-bernstein-decidable-embeddings, foundation.perfect-images (lines 432–515), foundation.weak-limited-principle-of-omniscience | `theories/Combinatorics/SchroederBernsteinWLPO.v` | 351, 520, 175 | adapted |
| set-theory.uncountable-sets, set-theory.cantor-space, set-theory.baire-space | `theories/Combinatorics/Uncountable.v` | 45, 96, 125 | adapted |
| elementary-number-theory.legendre-symbol | `theories/NumberTheory/Legendre.v` | 64 | adapted |
| set-theory.countable-sets (`is-countable-ℤ`) | `theories/Numbers/CountableNumbers.v` | 609 | adapted |
| synthetic-homotopy-theory.acyclic-types (`is-acyclic`, `is-acyclic-equiv`, `is-acyclic-retract-of`, `is-acyclic-is-contr`, `is-contr-is-acyclic-loop-space`) | `theories/SyntheticHomotopy/Acyclic.v` | 154 | adapted |
| synthetic-homotopy-theory.acyclic-maps, lines 311–500 and 561–576 (`is-acyclic-map-comp`, `is-acyclic-map-left-factor`, `is-acyclic-map-vertical-map-cocone-is-pushout`, `is-acyclic-map-horizontal-map-cocone-is-pushout`, `is-acyclic-map-vertical-map-cone-is-pullback`, `is-acyclic-map-horizontal-map-cone-is-pullback`, `is-acyclic-map-retract-of`) | `theories/SyntheticHomotopy/AcyclicClosure.v` | 586 | adapted |
| synthetic-homotopy-theory.acyclic-maps, lines 1–195 (`is-acyclic-map`, `is-acyclic-map-is-epimorphism`, `is-epimorphism-is-acyclic-map`, `is-acyclic-map-terminal-map-is-acyclic`, `is-emb-diagonal-exponential-is-acyclic` and converses) | `theories/SyntheticHomotopy/AcyclicMap.v` | 586 | adapted |
| synthetic-homotopy-theory.acyclic-maps, lines 501–560 (`is-acyclic-Σ`, `is-acyclic-product`, `is-acyclic-inhabited-is-acyclic-Id`) | `theories/SyntheticHomotopy/AcyclicTypeClosure.v` | 586 | adapted |
| synthetic-homotopy-theory.descent-circle (`descent-data-circle`, `descent-data-family-circle`, `family-for-descent-data-circle`, `equiv-descent-data-circle`, `is-equiv-equiv-eq-descent-data-circle`, `unique-family-property-circle`) | `theories/SyntheticHomotopy/CircleDescent.v` | 412 | reproved |
| synthetic-homotopy-theory.sections-descent-circle (`fixpoint-descent-data-circle`, `ev-fixpoint-descent-data-circle`, `is-equiv-ev-fixpoint-descent-data-circle`) | `theories/SyntheticHomotopy/CircleSections.v` | 266 | reproved |
| synthetic-homotopy-theory.universal-cover-circle (`is-set-universal-cover-circle`, `is-torsorial-universal-cover-circle`, `equiv-universal-cover-circle`, `is-nontrivial-loop-dependent-universal-property-circle`) | `theories/SyntheticHomotopy/CircleUniversalCover.v` | 633 | reproved |
| synthetic-homotopy-theory.codiagonals-of-maps (`codiagonal-map`, `equiv-fiber-codiagonal-map-suspension-fiber`) | `theories/SyntheticHomotopy/Codiagonal.v` | 157 | adapted |
| synthetic-homotopy-theory.flattening-lemma-coequalizers (`flattening-lemma-coequalizer`), with the descent statements of the pushout modules above stated for coequalizers | `theories/SyntheticHomotopy/CoeqDescent.v` | 197 | reproved |
| synthetic-homotopy-theory.coequalizers (`standard-coequalizer`) | `theories/SyntheticHomotopy/CoeqPushout.v` | 111 | reproved |
| synthetic-homotopy-theory.cofibers-of-maps (`cofiber`, `equiv-up-cofiber`, `dependent-cogap-cofiber`, `is-contr-cofiber-is-equiv`, `compute-cofiber-point`) | `theories/SyntheticHomotopy/Cofiber.v` | 146 | reproved |
| foundation.dependent-epimorphisms (`is-dependent-epimorphism`, `is-epimorphism-is-dependent-epimorphism`), synthetic-homotopy-theory.acyclic-maps, lines 196–310 (`is-equiv-diagonal-exponential-Id-is-acyclic`, `is-acyclic-is-equiv-diagonal-exponential-Id`, `is-dependent-epimorphism-is-acyclic-map`, `is-acyclic-map-is-dependent-epimorphism`, `is-dependent-epimorphism-is-epimorphism`) | `theories/SyntheticHomotopy/DependentEpimorphism.v` | 74, 586 | adapted |
| synthetic-homotopy-theory.loop-spaces (`pointed-equiv-loop-pointed-identity`), synthetic-homotopy-theory.double-loop-spaces (`pointed-equiv-2-loop-pointed-identity`), synthetic-homotopy-theory.eckmann-hilton-argument (`inv-eckmann-hilton-Ω²`, `compute-inv-inv-eckmann-hilton-Ω²`, the two 3-loops and `compute-inv-inv-3-loop-eckmann-hilton-Ω²`) | `theories/SyntheticHomotopy/EckmannHilton.v` | 212, 140, 799 | adapted |
| foundation.epimorphisms (`is-epimorphism`, `is-equiv-codiagonal-map-is-epimorphism`, `is-epimorphism-is-equiv-codiagonal-map`, `is-epimorphism-comp`, `is-epimorphism-left-factor`) | `theories/SyntheticHomotopy/Epimorphism.v` | 206 | adapted |
| synthetic-homotopy-theory.hatchers-acyclic-type (`algebra-Hatcher-Acyclic-Type`, `is-hom-pointed-map-algebra-Hatcher-Acyclic-Type'`, `hom-algebra-Hatcher-Acyclic-Type`, `is-initial-algebra-Hatcher-Acyclic-Type`, `is-torsorial-is-hom-pointed-map-algebra-Hatcher-Acyclic-Type'`, `equiv-pointed-map-Hatcher-Acyclic-Type`, `is-acyclic-is-initial-algebra-Hatcher-Acyclic-Type`), structured-types.pointed-universal-property-contractible-types (`is-contr-universal-property-contr-Pointed-Type`) | `theories/SyntheticHomotopy/HatcherAcyclic.v` | 504, 127 | adapted |
| synthetic-homotopy-theory.hatchers-acyclic-type (`structure-Hatcher-Acyclic-Type`, `is-contr-structure-Hatcher-Acyclic-Type-Ω`), synthetic-homotopy-theory.powers-of-loops (`power-nat-Ω`, `map-power-nat-Ω`) | `theories/SyntheticHomotopy/HatcherStructure.v` | 504, 135 | adapted |
| synthetic-homotopy-theory.prespectra (`pointed-structure-map-Prespectrum`), synthetic-homotopy-theory.spectra (`is-spectrum-Prop`; its `pointed-structure-equiv-Spectrum` is `SyntheticHomotopy/Spectrum`'s `equiv_glue`, not restated here), synthetic-homotopy-theory.maps-of-prespectra (`coherence-map-Prespectrum`, `map-Prespectrum`, `id-map-Prespectrum`) | `theories/SyntheticHomotopy/PrespectrumMap.v` | 117, 143, 128 | adapted |
| synthetic-homotopy-theory.descent-pushouts (`equiv-family-cocone-descent-data-pushout`, `is-equiv-descent-data-family-cocone-span-diagram`, `family-with-descent-data-pushout-descent-data-pushout`), synthetic-homotopy-theory.equivalences-descent-data-pushouts (`equiv-descent-data-pushout`, `equiv-eq-descent-data-pushout`, `extensionality-descent-data-pushout`), synthetic-homotopy-theory.flattening-lemma-pushouts (`flattening-lemma-pushout`) | `theories/SyntheticHomotopy/PushoutDescent.v` | 307, 364, 798 | reproved |
| synthetic-homotopy-theory.dependent-universal-property-pushouts (`dependent-universal-property-pushout`), synthetic-homotopy-theory.sections-descent-data-pushouts (`section-descent-data-pushout`, `is-equiv-section-descent-data-section-family-cocone-span-diagram`) | `theories/SyntheticHomotopy/PushoutSections.v` | 275, 431 | reproved |
| synthetic-homotopy-theory.descent-sequential-colimits (`equiv-descent-data-family-cocone-sequential-diagram`), synthetic-homotopy-theory.descent-data-sequential-colimits (`descent-data-sequential-colimit`, `descent-data-family-cocone-sequential-diagram`) | `theories/SyntheticHomotopy/SequentialDescent.v` | 141, 200 | reproved |
| synthetic-homotopy-theory.flattening-lemma-sequential-colimits (`flattening-lemma-sequential-colimit`, `flattening-lemma-descent-data-sequential-colimit`) | `theories/SyntheticHomotopy/SequentialFlattening.v` | 218 | reproved |
| synthetic-homotopy-theory.suspension-prespectra (`suspension-Prespectrum`), synthetic-homotopy-theory.sphere-prespectrum (`sphere-Prespectrum`), synthetic-homotopy-theory.connective-prespectra (`is-connective-Prespectrum`, `is-prop-is-connective-Prespectrum`), synthetic-homotopy-theory.connective-spectra (`is-connective-Spectrum`) | `theories/SyntheticHomotopy/SuspensionPrespectrum.v` | 76, 46, 144, 167 | adapted |
