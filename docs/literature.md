# Literature review: homotopy type theory, univalent foundations, and their implementation

A reading map for the field Quince builds in, written for someone who
will decide what the library should contain and how it should be built.
Each section says what the literature established, then what it means
for Quince. The bibliography at the end gives full entries, keyed as
`[Surname Year]`. The reading lists for the analysis, statistics and
combinatorics sections of the map (22 to 30), with proof ideas, are in
[literature/README.md](literature/README.md).

**Method.** Compiled on 2026-10-16 from working knowledge of the field.
Entries marked † had their title, authors, venue, and year checked that
day against the publisher's page or the arXiv record. Unmarked entries
are well-known publications whose details were not re-checked; treat a
page number or issue as approximate until you open the record. No entry
was invented; where the author list or venue was uncertain, the entry
says so.

## 1. Origins: identity types as paths

Hofmann and Streicher showed that Martin-Löf's identity type need not
be proof-irrelevant by interpreting types as groupoids, which refutes
uniqueness of identity proofs and makes room for higher structure
[Hofmann Streicher 1998]. Awodey and Warren made the homotopical reading
precise: identity types are path objects in a Quillen model category
[Awodey Warren 2009]. Voevodsky, working independently, identified the
univalence axiom (equivalence of types is equivalent to their identity)
and built a model in simplicial sets, written up by Kapulkin and
Lumsdaine; the model shows univalent type theory is consistent relative
to ZFC with two inaccessibles [Voevodsky 2010; Kapulkin Lumsdaine 2021†].
Shulman later proved that every Grothendieck (∞,1)-topos models HoTT
with strict univalent universes, which settles that the theory has the
models its intended semantics asks for [Shulman 2019].

The HoTT Book, written collectively at the IAS special year, is the
reference statement of the theory: identity types, univalence, higher
inductive types, h-levels, and chapters developing sets, category
theory, and real numbers inside it [UFP 2013]. Rijke's textbook is the
current pedagogical treatment and the one closest to the organization of
agda-unimath [Rijke 2025†]. Escardó's Agda lecture notes state what
each result assumes, and they are executable
[Escardó 2019]. The Symmetry book develops group theory from the
univalent perspective, where a group is a pointed connected 1-type
[Bezem et al. 2021].

The philosophical literature is short: Awodey on
univalence as the formal content of structuralism [Awodey 2014] and his
earlier survey of the homotopy interpretation [Awodey 2012], Shulman
on the theory as a synthetic account of higher equality [Shulman 2017],
and Corfield's book on modal extensions [Corfield 2020].

**For Quince.** The kernel in `standards/kernel.md` is the part of this
foundation that a user library cannot re-prove: identity types, univalence as
an axiom, and the h-level machinery. Everything above that is set-level
or structured mathematics that the book's chapters 10 and 11 and Rijke's
book show how to state.

## 2. Sets, propositions, and truncation

Univalent mathematics distinguishes h-levels: contractible types,
propositions, sets, and higher types. Rijke and Spitters showed that the
sets form a ΠW-pretopos, which is the setting Quince's set-level
mathematics lives in [Rijke Spitters 2015]. Propositional truncation is
the tool that recovers classical-looking existence statements; Kraus
gave its general universal property [Kraus 2015], and Kraus, Escardó,
Coquand, and Altenkirch catalogued the notions of anonymous existence
and when truncation can be eliminated [Kraus et al. 2017]. Modalities
generalize truncation; Rijke, Shulman, and Spitters give the theory
[Rijke Shulman Spitters 2020], and localization is the further
generalization [Christensen et al. 2020].

**For Quince.** Every `IsHProp`, `merely`, and `Trunc_rec` in the
library uses the results of this section. The "audited assumptions"
commitment in the vision is only meaningful because propositional
resizing, excluded middle, and choice are separable here; the work on
what truncation can and cannot eliminate tells which theorems need
which of them.

## 3. Higher inductive types

HITs let a type be presented by point and path constructors. Their
semantics was settled in stages: Lumsdaine and Shulman give a general
semantics in model categories [Lumsdaine Shulman 2020]; Sojakova
characterizes them as homotopy-initial algebras [Sojakova 2015]. The
quotient inductive-inductive types that programming needs, including
the syntax of type theory itself, are treated by Altenkirch, Kaposi, and
collaborators [Altenkirch Kaposi 2016; Altenkirch et al. 2018; Kaposi
Kovács Altenkirch 2019]. Basold, Geuvers, and van der Weide survey
their use in programming [Basold Geuvers van der Weide 2017].

**For Quince.** Rocq has no native HITs. Coq-HoTT implements them with
private inductive types, a technique credited to Yves Bertot and
described in the library paper [Bauer et al. 2017]. The kernel line
sits where it does because of this implementation technique, not
because of the mathematics.

Verified implementations of type theory are out of scope. McTT, a
typechecker for Martin-Löf type theory proved sound and complete in Rocq
and extracted to OCaml [Gaulin Hu Jang 2024], was assessed on 2026-10-17
and not ported. Three reasons. It fills no node of the concept map. It
uses nothing that homotopy type theory provides. And its model of a
universe hierarchy needs an impredicative `Prop`: the relation for each
universe level quantifies over all relations, so in `Type` the
construction rises one universe per level. Porting it would mean either
a second foundation in the tree or `PropResizing` as a hypothesis on
every downstream theorem. A treatment of syntax native to homotopy type
theory would use the quotient inductive-inductive types above, which
Rocq cannot express directly.

## 4. Synthetic homotopy theory

Synthetic homotopy theory proves classical results of homotopy theory
directly in type theory: the fundamental group of the circle [Licata
Shulman 2013], π_n(S^n) [Licata Brunerie 2013], the Blakers–Massey
theorem [Hou et al. 2016], higher groups
[Buchholtz van Doorn Rijke 2018], the join construction [Rijke 2017],
and Brunerie's thesis computing π_4(S^3) with a number the theory
defines but could not then evaluate [Brunerie 2016]. Ljungström and
Mörtberg later showed that the Brunerie number normalizes to −2 in
Cubical Agda, after a reproof that avoids the step that would not
compute [Ljungström Mörtberg 2023†]. Van Doorn's thesis is a thorough
account of formalizing this material [van Doorn 2018]. Cohesive HoTT
extends the synthetic approach to the topology of the real numbers
[Shulman 2018].

**For Quince.** Quince imports this material rather than re-proving
it: Coq-HoTT's `Homotopy` directory is in the kernel. These proofs are
short because univalence and higher inductive types carry the
structure, which is why Quince keeps univalence instead of becoming a
set-level library.

## 5. Category theory and higher categories

Ahrens, Kapulkin, and Shulman defined univalent categories, where
isomorphic objects are equal, and the Rezk completion that turns a
precategory into one [Ahrens Kapulkin Shulman 2015]. The structure
identity principle generalizes this to arbitrary structures [Ahrens et
al. 2020]. For (∞,1)-categories there are two routes: Capriotti and
Kraus's complete semi-Segal types inside HoTT [Capriotti Kraus 2018],
and Riehl and Shulman's simplicial type theory with a directed interval
[Riehl Shulman 2017; Buchholtz Weinberger 2023], now implemented in
Rzk, where the ∞-categorical Yoneda lemma has been formalized [Kudasov
Riehl Weinberger 2024†].

**For Quince.** The concept map's category-theory section should be
univalent categories from the start, per Ahrens, Kapulkin, and Shulman.
UniMath's `CategoryTheory` is the largest formal source; Coq-HoTT's
`Categories` is in the re-prove zone.

## 6. Cubical type theory: univalence that computes

Book HoTT takes univalence as an axiom, so terms built from it do not
reduce. Cubical type theory gives univalence computational content by
adding an interval and composition operations. The line runs from the
cubical sets model [Bezem Coquand Huber 2014] through CCHM cubical type
theory [Cohen et al. 2018] and the Cartesian variant [Angiuli et al.
2021; Angiuli Harper Wilson 2017], with HITs added [Coquand Huber
Mörtberg 2018; Cavallo Harper 2019]. Canonicity and normalization were
proved [Huber 2019; Coquand Huber Sattler 2019; Sterling Angiuli 2021],
extending earlier canonicity results for book HoTT over inverse
diagrams and for dependent type theory in general [Shulman 2015;
Coquand 2019]; the models were unified [Cavallo Mörtberg Swan 2020; Awodey 2023], and the
theory was implemented as Cubical Agda [Vezzosi Mörtberg Abel 2019].
One practical consequence is representation independence by
construction:
two implementations related by a correspondence become equal, with the
transport computed [Angiuli et al. 2021 POPL†].

**For Quince.** Rocq is not cubical, so Quince's univalence does not
compute, and the vision's "computational content" commitment is about
set-level definitions, not transport along univalence. Before porting
a proof from a cubical paper, check whether it relies on `transp`
computing; such a proof needs reworking.

## 7. Variants: two-level, observational, and parametric

Voevodsky's Homotopy Type System proposed a second, strict equality
alongside the homotopical one [Voevodsky 2013]. Two-level type theory
makes this rigorous and uses it to define semisimplicial types and
Reedy fibrant diagrams, which plain HoTT has no known way to define
[Altenkirch Capriotti
Kraus 2016; Annenkov et al. 2023†]. Higher observational type theory is
Shulman and collaborators' attempt at a computational HoTT without an
interval, where identity types are defined by recursion on type
formers; the first published piece is internal parametricity [Altenkirch
et al. 2024†], and the experimental prover is Narya [Shulman 2024†].
Observational equality in the set-level setting is now in Rocq's reach
through `SProp` [Gilbert et al. 2019; Pujet Tabareau 2022].

**For Quince.** None of this is implementable in Rocq today. It matters
for planning: if higher observational type theory matures, the kernel
line moves, and material proved against Coq-HoTT's axiomatic univalence
would port to a computing one. Nothing in Quince should depend on the
specific encoding of univalence.

## 8. Univalence for transport and proof transfer

The practical use of univalence in a library is moving theorems across
equivalences. Tabareau, Tanter, and Sozeau's univalent parametricity
gives a Coq framework for this [Tabareau Tanter Sozeau 2018; Tabareau Tanter Sozeau 2021], and
Trocq generalizes it to relations weaker than equivalence and to
statements that need no univalence at all [Cohen Crance Mahboubi 2024†].

**For Quince.** `Experiments/SpecEquiv.v` is a hand-made instance of
this. If theorem transport becomes a library feature rather than an
experiment, Trocq is the design to read first, and its "with or without
univalence" distinction is the question the audited-assumptions
commitment asks.

## 9. Constructive mathematics in univalent foundations

Set-level mathematics done carefully in HoTT, without resizing or
choice unless stated, is the literature closest to Quince's content.
Gilbert formalized the HoTT Book's Cauchy reals in Coq-HoTT, the
library's `premetric` and `cauchy` material [Gilbert 2017]; Quince
constructs its reals as Dedekind cuts instead (concept map section 2). Booij developed analysis in the same
setting [Booij 2020]. De Jong and Escardó built domain theory
predicatively, which is the origin of the DCPO development Quince
ported from UniMath [de Jong Escardó 2021; de Jong 2022†; de Jong
Escardó 2023], and showed which order-theoretic statements are
impossible without resizing [Escardó de Jong 2021]. De Jong and
collaborators also develop the theory of ordinals univalently [de Jong
et al. 2023; de Jong et al. 2025†].
Universal algebra in HoTT underlies Coq-HoTT's `Classes/ua_*` files
[Lynge Spitters 2019].

**For Quince.** This section is the reading list for sections 1 to 3 of
the concept map. Two warnings from it: results stated with resizing do
not transfer to a predicative library without saying so, and de Jong's
thesis is the primary source for the DCPO material, which the UniMath
port Quince translated restates.

## 10. Implementations and libraries

Coq-HoTT is the Rocq library Quince builds on; its design paper
explains the choices that constrain Quince: `-noinit`, private
inductive types for HITs, universe polymorphism, and axioms as
typeclass hypotheses [Bauer et al. 2017; Sozeau Tabareau 2014]. UniMath
is Voevodsky's library, restricted by design to a small fragment of
Coq and built with type-in-type
[Voevodsky 2015; UniMath]. Agda-unimath is the community library whose
organization, one concept per file with every file a documented page,
is the model for Quince's concept map [agda-unimath]. The Cubical Agda
library carries the cubical results [Cubical Agda]. TypeTopology is
Escardó's Agda development and the original home of the domain theory
and ordinal work [TypeTopology]. Lean 2 had a HoTT library, now
unmaintained since Lean 3 and 4 bake in proof irrelevance [van Doorn
von Raumer Buchholtz 2017]. Rzk implements simplicial type theory
[Rzk]. Agda's `--without-K` flag makes it compatible with HoTT [Cockx
Devriese Piessens 2014]. Gross, Chlipala, and Spivak's experience report
on a performant Coq category-theory library explains what makes
HoTT-style Coq developments slow and how to avoid it [Gross
Chlipala Spivak 2014].

The most recent work bears directly on how Quince is built:
Carranza, Liu, Riehl, and Rijke had an AI coding agent formalize
π_3(S^2) ≅ ℤ in agda-unimath over three weeks of prompting, with no
human-written code, and attribute the success to the existing libraries
the agent could read, including Coq-HoTT's long exact sequence [Carranza
et al. 2026†].

**For Quince.** Three conclusions follow. First, the Coq-HoTT paper and the
Gross report together are the efficiency literature for this codebase.
Second, agda-unimath's organization is the standard to measure the
concept map against. Third, the autoformalization paper is evidence that
a coding agent can do the re-proving the vision depends on, though it is
one case, in Agda. Its finding that the agent relied on libraries people
had written is an argument for keeping provenance as content.

## Bibliography

Entries marked † were checked on 2026-10-16 against the publisher's or
arXiv's record.

- **[agda-unimath]** Rijke, E., Stenholm, E., Prieto-Cubides, J., Bakke, F., and others (2021–). *The agda-unimath library.* https://github.com/UniMath/agda-unimath †
- **[Ahrens Kapulkin Shulman 2015]** Ahrens, B., Kapulkin, K., Shulman, M. (2015). Univalent categories and the Rezk completion. *Mathematical Structures in Computer Science* 25(5), 1010–1039. arXiv:1303.0584.
- **[Ahrens et al. 2020]** Ahrens, B., North, P. R., Shulman, M., Tsementzis, D. (2020). A higher structure identity principle. *LICS 2020*. arXiv:2004.06572.
- **[Altenkirch Kaposi 2016]** Altenkirch, T., Kaposi, A. (2016). Type theory in type theory using quotient inductive types. *POPL 2016*.
- **[Altenkirch Capriotti Kraus 2016]** Altenkirch, T., Capriotti, P., Kraus, N. (2016). Extending homotopy type theory with strict equality. *CSL 2016*, LIPIcs 62.
- **[Altenkirch et al. 2018]** Altenkirch, T., Capriotti, P., Dijkstra, G., Nordvall Forsberg, F., Kraus, N. (2018). Quotient inductive-inductive types. *FoSSaCS 2018*, LNCS 10803.
- **[Altenkirch et al. 2024]** Altenkirch, T., Chamoun, Y., Kaposi, A., Shulman, M. (2024). Internal parametricity, without an interval. *Proceedings of the ACM on Programming Languages* 8(POPL), 2340–2369. DOI 10.1145/3632920. arXiv:2307.06448. †
- **[Angiuli Harper Wilson 2017]** Angiuli, C., Harper, R., Wilson, T. (2017). Computational higher-dimensional type theory. *POPL 2017*.
- **[Angiuli et al. 2021]** Angiuli, C., Brunerie, G., Coquand, T., Harper, R., Hou (Favonia), K.-B., Licata, D. R. (2021). Syntax and models of Cartesian cubical type theory. *Mathematical Structures in Computer Science* 31(4), 424–468.
- **[Angiuli et al. 2021 POPL]** Angiuli, C., Cavallo, E., Mörtberg, A., Zeuner, M. (2021). Internalizing representation independence with univalence. *Proceedings of the ACM on Programming Languages* 5(POPL). DOI 10.1145/3434293. arXiv:2009.05547. †
- **[Annenkov et al. 2023]** Annenkov, D., Capriotti, P., Kraus, N., Sattler, C. (2023). Two-level type theory and applications. *Mathematical Structures in Computer Science* 33(8), 688–743. DOI 10.1017/S0960129523000130. arXiv:1705.03307. †
- **[Awodey 2012]** Awodey, S. (2012). Type theory and homotopy. In *Epistemology versus Ontology*, Springer. arXiv:1010.1810.
- **[Awodey 2014]** Awodey, S. (2014). Structuralism, invariance, and univalence. *Philosophia Mathematica* 22(1), 1–11.
- **[Awodey 2023]** Awodey, S. (2023). Cartesian cubical model categories. arXiv:2305.00893.
- **[Awodey Warren 2009]** Awodey, S., Warren, M. A. (2009). Homotopy theoretic models of identity types. *Mathematical Proceedings of the Cambridge Philosophical Society* 146(1), 45–55. arXiv:0709.0248.
- **[Basold Geuvers van der Weide 2017]** Basold, H., Geuvers, H., van der Weide, N. (2017). Higher inductive types in programming. *Journal of Universal Computer Science* 23(1), 63–88.
- **[Bauer et al. 2017]** Bauer, A., Gross, J., Lumsdaine, P. L., Shulman, M., Sozeau, M., Spitters, B. (2017). The HoTT library: a formalization of homotopy type theory in Coq. *CPP 2017*. arXiv:1610.04591.
- **[Bezem Coquand Huber 2014]** Bezem, M., Coquand, T., Huber, S. (2014). A model of type theory in cubical sets. *TYPES 2013*, LIPIcs 26.
- **[Bezem et al. 2021]** Bezem, M., Buchholtz, U., Cagne, P., Dundas, B. I., Grayson, D. R. (2021–). *Symmetry.* Book in progress. https://github.com/UniMath/SymmetryBook
- **[Booij 2020]** Booij, A. B. (2020). *Analysis in univalent type theory.* PhD thesis, University of Birmingham.
- **[Brunerie 2016]** Brunerie, G. (2016). *On the homotopy groups of spheres in homotopy type theory.* PhD thesis, Université Nice Sophia Antipolis. arXiv:1606.05916.
- **[Buchholtz van Doorn Rijke 2018]** Buchholtz, U., van Doorn, F., Rijke, E. (2018). Higher groups in homotopy type theory. *LICS 2018*. arXiv:1802.04315.
- **[Buchholtz Weinberger 2023]** Buchholtz, U., Weinberger, J. (2023). Synthetic fibered (∞,1)-category theory. *Higher Structures* 7(1). arXiv:2105.01724.
- **[Capriotti Kraus 2018]** Capriotti, P., Kraus, N. (2018). Univalent higher categories via complete Semi-Segal types. *Proceedings of the ACM on Programming Languages* 2(POPL). arXiv:1707.03693.
- **[Carranza et al. 2026]** Carranza, D., Liu, C., Riehl, E., Rijke, E. (2026). Autoformalizing the calculation of π_3(S^2). arXiv:2608.23721, submitted 24 August 2026. †
- **[Cavallo Harper 2019]** Cavallo, E., Harper, R. (2019). Higher inductive types in cubical computational type theory. *Proceedings of the ACM on Programming Languages* 3(POPL).
- **[Cavallo Mörtberg Swan 2020]** Cavallo, E., Mörtberg, A., Swan, A. W. (2020). Unifying cubical models of univalent type theory. *CSL 2020*, LIPIcs 152.
- **[Christensen et al. 2020]** Christensen, J. D., Opie, M., Rijke, E., Scoccola, L. (2020). Localization in homotopy type theory. *Higher Structures* 4(1). arXiv:1807.04155.
- **[Cockx Devriese Piessens 2014]** Cockx, J., Devriese, D., Piessens, F. (2014). Pattern matching without K. *ICFP 2014*.
- **[Cohen et al. 2018]** Cohen, C., Coquand, T., Huber, S., Mörtberg, A. (2018). Cubical type theory: a constructive interpretation of the univalence axiom. *TYPES 2015*, LIPIcs 69. arXiv:1611.02108.
- **[Cohen Crance Mahboubi 2024]** Cohen, C., Crance, E., Mahboubi, A. (2024). Trocq: proof transfer for free, with or without univalence. *ESOP 2024*. Journal version: Trocq: proof transfer for free, beyond equivalence and univalence, *ACM TOPLAS* 47 (2025). arXiv:2310.14022. †
- **[Coquand 2019]** Coquand, T. (2019). Canonicity and normalization for dependent type theory. *Theoretical Computer Science* 777, 184–191.
- **[Coquand Huber Mörtberg 2018]** Coquand, T., Huber, S., Mörtberg, A. (2018). On higher inductive types in cubical type theory. *LICS 2018*.
- **[Coquand Huber Sattler 2019]** Coquand, T., Huber, S., Sattler, C. (2019). Homotopy canonicity for cubical type theory. *FSCD 2019*, LIPIcs 131.
- **[Corfield 2020]** Corfield, D. (2020). *Modal Homotopy Type Theory: The Prospect of a New Logic for Philosophy.* Oxford University Press.
- **[Cubical Agda]** The Agda community (2018–). *Cubical Agda library.* https://github.com/agda/cubical
- **[de Jong 2022]** de Jong, T. (2022). *Domain theory in constructive and predicative univalent foundations.* PhD thesis, University of Birmingham, submitted September 2022, deposited 2023. arXiv:2301.12405. †
- **[de Jong Escardó 2021]** de Jong, T., Escardó, M. H. (2021). Domain theory in constructive and predicative univalent foundations. *CSL 2021*, LIPIcs 183. arXiv:2008.01422.
- **[Escardó de Jong 2021]** de Jong, T., Escardó, M. H. (2021). Predicative aspects of order theory in univalent foundations. *FSCD 2021*, LIPIcs 195.
- **[de Jong Escardó 2023]** de Jong, T., Escardó, M. H. (2023). On small types in univalent foundations. *Logical Methods in Computer Science* 19(2).
- **[de Jong et al. 2023]** de Jong, T., Kraus, N., Nordvall Forsberg, F., Xu, C. (2023). Set-theoretic and type-theoretic ordinals coincide. *LICS 2023*.
- **[de Jong et al. 2025]** de Jong, T., Kraus, N., Nordvall Forsberg, F., Xu, C. (2025). Ordinal exponentiation in homotopy type theory. *LICS 2025*, DOI 10.1109/LICS65433.2025.00027. Distinguished paper. arXiv:2501.14542 (later versions titled "Constructive ordinal exponentiation"). †
- **[Escardó 2019]** Escardó, M. H. (2019). Introduction to univalent foundations of mathematics with Agda. arXiv:1911.00580. Maintained at https://www.cs.bham.ac.uk/~mhe/HoTT-UF-in-Agda-Lecture-Notes/
- **[Gaulin Hu Jang 2024]** Gaulin, A., Hu, J., Jang, J. (2024). McTT: a verified, runnable typechecker for Martin-Löf type theory. Software, MIT license, CompLogic group, McGill University. https://github.com/Beluga-lang/McTT, read at commit `2643df3` (2026-08-05). Authors and title taken from the repository's `mctt.opam` and `README.md` on 2026-10-17; no paper checked.
- **[Gilbert 2017]** Gilbert, G. (2017). Formalising real numbers in homotopy type theory. *CPP 2017*.
- **[Gilbert et al. 2019]** Gilbert, G., Cockx, J., Sozeau, M., Tabareau, N. (2019). Definitional proof-irrelevance without K. *Proceedings of the ACM on Programming Languages* 3(POPL).
- **[Gross Chlipala Spivak 2014]** Gross, J., Chlipala, A., Spivak, D. I. (2014). Experience implementing a performant category-theory library in Coq. *ITP 2014*, LNCS 8558. arXiv:1401.7694.
- **[Hofmann Streicher 1998]** Hofmann, M., Streicher, T. (1998). The groupoid interpretation of type theory. In *Twenty-five Years of Constructive Type Theory*, Oxford University Press, 83–111.
- **[Hou et al. 2016]** Hou (Favonia), K.-B., Finster, E., Licata, D. R., Lumsdaine, P. L. (2016). A mechanization of the Blakers–Massey connectivity theorem in homotopy type theory. *LICS 2016*.
- **[Huber 2019]** Huber, S. (2019). Canonicity for cubical type theory. *Journal of Automated Reasoning* 63, 173–210.
- **[Kaposi Kovács Altenkirch 2019]** Kaposi, A., Kovács, A., Altenkirch, T. (2019). Constructing quotient inductive-inductive types. *Proceedings of the ACM on Programming Languages* 3(POPL).
- **[Kapulkin Lumsdaine 2021]** Kapulkin, K., Lumsdaine, P. L. (2021). The simplicial model of univalent foundations (after Voevodsky). *Journal of the European Mathematical Society* 23(6), 2071–2126. DOI 10.4171/JEMS/1050. arXiv:1211.2851. †
- **[Kraus 2015]** Kraus, N. (2015). The general universal property of the propositional truncation. *TYPES 2014*, LIPIcs 39.
- **[Kraus et al. 2017]** Kraus, N., Escardó, M. H., Coquand, T., Altenkirch, T. (2017). Notions of anonymous existence in Martin-Löf type theory. *Logical Methods in Computer Science* 13(1).
- **[Kudasov Riehl Weinberger 2024]** Kudasov, N., Riehl, E., Weinberger, J. (2024). Formalizing the ∞-categorical Yoneda lemma. *CPP 2024*. arXiv:2309.08340. †
- **[Licata Brunerie 2013]** Licata, D. R., Brunerie, G. (2013). π_n(S^n) in homotopy type theory. *CPP 2013*, LNCS 8307.
- **[Licata Shulman 2013]** Licata, D. R., Shulman, M. (2013). Calculating the fundamental group of the circle in homotopy type theory. *LICS 2013*.
- **[Ljungström Mörtberg 2023]** Ljungström, A., Mörtberg, A. (2023). Formalizing π_4(S^3) ≅ ℤ/2ℤ and computing a Brunerie number in Cubical Agda. *LICS 2023*. arXiv:2302.00151 (extended version retitled "Formalising and computing the fourth homotopy group of the 3-sphere in Cubical Agda"). †
- **[Lumsdaine Shulman 2020]** Lumsdaine, P. L., Shulman, M. (2020). Semantics of higher inductive types. *Mathematical Proceedings of the Cambridge Philosophical Society* 169(1), 159–208. arXiv:1705.07088.
- **[Lynge Spitters 2019]** Lynge, A., Spitters, B. (2019). Universal algebra in HoTT. *TYPES 2019*, abstract. Underlies Coq-HoTT's `Classes/ua_*` files.
- **[Pujet Tabareau 2022]** Pujet, L., Tabareau, N. (2022). Observational equality: now for good. *Proceedings of the ACM on Programming Languages* 6(POPL).
- **[Riehl Shulman 2017]** Riehl, E., Shulman, M. (2017). A type theory for synthetic ∞-categories. *Higher Structures* 1(1), 147–224. arXiv:1705.07442.
- **[Rijke 2017]** Rijke, E. (2017). The join construction. arXiv:1701.07538.
- **[Rijke 2025]** Rijke, E. (2025). *Introduction to Homotopy Type Theory.* Cambridge Studies in Advanced Mathematics 219, Cambridge University Press. DOI 10.1017/9781108933568. Draft: arXiv:2212.11082. †
- **[Rijke Shulman Spitters 2020]** Rijke, E., Shulman, M., Spitters, B. (2020). Modalities in homotopy type theory. *Logical Methods in Computer Science* 16(1). arXiv:1706.07526.
- **[Rijke Spitters 2015]** Rijke, E., Spitters, B. (2015). Sets in homotopy type theory. *Mathematical Structures in Computer Science* 25(5), 1172–1202. arXiv:1305.3835.
- **[Rzk]** Kudasov, N. and contributors (2022–). *Rzk: a proof assistant for synthetic ∞-categories.* https://rzk-lang.github.io
- **[Shulman 2015]** Shulman, M. (2015). Univalence for inverse diagrams and homotopy canonicity. *Mathematical Structures in Computer Science* 25(5), 1203–1277.
- **[Shulman 2017]** Shulman, M. (2017). Homotopy type theory: a synthetic approach to higher equalities. In *Categories for the Working Philosopher*, Oxford University Press. arXiv:1601.05035.
- **[Shulman 2018]** Shulman, M. (2018). Brouwer's fixed-point theorem in real-cohesive homotopy type theory. *Mathematical Structures in Computer Science* 28(6), 856–941. arXiv:1509.07584.
- **[Shulman 2019]** Shulman, M. (2019). All (∞,1)-toposes have strict univalent universes. arXiv:1904.07004.
- **[Shulman 2024]** Shulman, M. and contributors (2024–). *Narya: a proof assistant for higher-dimensional type theory.* https://github.com/gwaithimirdain/narya, documentation at https://narya.readthedocs.io. Experimental; the theory it implements is not yet fully specified. †
- **[Sojakova 2015]** Sojakova, K. (2015). Higher inductive types as homotopy-initial algebras. *POPL 2015*.
- **[Sozeau Tabareau 2014]** Sozeau, M., Tabareau, N. (2014). Universe polymorphism in Coq. *ITP 2014*, LNCS 8558.
- **[Sterling Angiuli 2021]** Sterling, J., Angiuli, C. (2021). Normalization for cubical type theory. *LICS 2021*.
- **[Tabareau Tanter Sozeau 2018]** Tabareau, N., Tanter, É., Sozeau, M. (2018). Equivalences for free: univalent parametricity for effective transport. *Proceedings of the ACM on Programming Languages* 2(ICFP).
- **[Tabareau Tanter Sozeau 2021]** Tabareau, N., Tanter, É., Sozeau, M. (2021). The marriage of univalence and parametricity. *Journal of the ACM* 68(1).
- **[TypeTopology]** Escardó, M. H. and contributors (2010–). *TypeTopology: various new theorems in constructive univalent mathematics written in Agda.* https://github.com/martinescardo/TypeTopology
- **[UFP 2013]** The Univalent Foundations Program (2013). *Homotopy Type Theory: Univalent Foundations of Mathematics.* Institute for Advanced Study. https://homotopytypetheory.org/book
- **[UniMath]** Voevodsky, V., Ahrens, B., Grayson, D. R., and others (2014–). *UniMath: univalent mathematics.* https://github.com/UniMath/UniMath
- **[van Doorn 2018]** van Doorn, F. (2018). *On the formalization of higher inductive types and synthetic homotopy theory.* PhD thesis, Carnegie Mellon University. arXiv:1808.10690.
- **[van Doorn von Raumer Buchholtz 2017]** van Doorn, F., von Raumer, J., Buchholtz, U. (2017). Homotopy type theory in Lean. *ITP 2017*, LNCS 10499.
- **[Vezzosi Mörtberg Abel 2019]** Vezzosi, A., Mörtberg, A., Abel, A. (2019). Cubical Agda: a dependently typed programming language with univalence and higher inductive types. *Proceedings of the ACM on Programming Languages* 3(ICFP). Journal version in *Journal of Functional Programming* 31 (2021).
- **[Voevodsky 2010]** Voevodsky, V. (2010). *Univalent foundations project.* Modified version of an NSF grant application. https://www.math.ias.edu/vladimir/
- **[Voevodsky 2013]** Voevodsky, V. (2013). *A simple type system with two identity types.* Unpublished notes (the Homotopy Type System).
- **[Voevodsky 2015]** Voevodsky, V. (2015). An experimental library of formalized mathematics based on the univalent foundations. *Mathematical Structures in Computer Science* 25(5), 1278–1294.
