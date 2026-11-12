# Citation sweep, section 12: Topology and metric spaces

The sweep's verdicts for the files of section 12 of the concept map
([../../concept-map/12-topology.md](../../concept-map/12-topology.md)), and the candidates
its batches found for it. The rules, the order and the counts are in
the index, [../citation-sweep.md](../citation-sweep.md).

## Candidates

Batch 97:

- nLab, "compact space", revised 2025-08-18, section "Compactness via
  convergence": assuming the ultrafilter theorem, `X` is compact iff every
  ultrafilter on `X` converges to some point; section 12, Compactness. Sort:
  present, Topology/UltrafilterCompact (`compact_iff_ultrafilter_lim`).

## Files

| File | Verdict | Read | Note |
| --- | --- | --- | --- |
| `theories/Hierarchy/NatSeq.v` | matches | Coq-HoTT at `fd312335`, `Spaces/NatSeq/Core` | upstream's statements; "equivalent" now "logically equivalent", as upstream's iff |
| `theories/Topology/Interior.v` | source unread | UniMath at `5ed6c6b7`, `Topology.Topology`, `neighborhood_isOpen`, read 2026-11-08; Munkres closed | cites Munkres, sections 13, 17 and 18, with no edition or page; joins the backlog line of 2026-11-08 |
| `theories/Topology/Hausdorff.v` | source unread | none; Munkres closed | cites Munkres, theorems 26.3 and 26.6, with no edition or page; on the backlog line of 2026-11-08 |
| `theories/Topology/Ultrafilter.v` | matches | nLab, "compact space", last revised 2025-08-18, section "Compactness via convergence", read 2026-11-08 | cites the page for the textbook definitions; no numbered result; the prime form said so |
| `theories/Numbers/PremetricProd.v` | differs, says so | Coq-HoTT at `fd312335`, the cited names checked, 2026-11-08; HoTT Book section 11.3 cited for the notions | header and note 86 name the differences; no numbered result |
| `theories/Hierarchy/DependentChoice.v` | overstated, reworded | nLab, "dependent choice", last revised 2025-12-10, read 2026-11-08 | called the nLab statement, which has no starting element; the class fixes `a0`; reworded in header and note 161 |
| `theories/Hierarchy/LatticeHom.v` | differs, says so | Gehrke and van Gool, arXiv:2203.03286v5, Lemma 3.9 and Theorem 3.10, p. 54, rendered 2026-11-08 | the header states that `HasPrimeFilters` is weaker than Theorem 3.10 |
