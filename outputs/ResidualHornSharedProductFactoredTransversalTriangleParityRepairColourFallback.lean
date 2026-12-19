import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRawNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL
open ColourApexFold (adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Loopless Scoped)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open ColourApexFold.DegreeAttachment (attach_min_degree source_vertex)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color key key_eq forbid outside_used)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame (Standard stableBase stable_nonempty)
open CanonicalResidual.SemanticSupport.SplitPath.Subsumption (canonical clean mem_canonical mem_clean)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem adjacent_colour_clause {g : ColourGraph} {v u : Nat} (link : adjacent g v u = true) (c : Color) :
    ∃ r ∈ (colourQuery g).2, ∀ l : Literal Nat,l ∈ r ↔ l = (key v c,true) ∨ l = (key u c,true) := by
  rcases adjacent_iff.mp link with forward | backward
  · refine ⟨invertRow (forbid (v,u) c),List.mem_map_of_mem (outside_used forward c),?_⟩
    intro l
    change l ∈ [(key v c,true),(key u c,true)] ↔ _
    simp
  · refine ⟨invertRow (forbid (u,v) c),List.mem_map_of_mem (outside_used backward c),?_⟩
    intro l
    change l ∈ [(key u c,true),(key v c,true)] ↔ _
    simp [or_comm]

private theorem edge_row_nodup {g : ColourGraph} (free : Loopless g) {r : Clause Nat}
    (hr : r ∈ (colourQuery g).2) : r.Nodup := by
  obtain ⟨e,he,c,rfl⟩ := edge_cases hr
  have apart : key e.1 c ≠ key e.2 c := fun h => free e he (key_eq.mp h).1
  simp [apart]

private theorem every_edge_has_canonical_copy {g : ColourGraph} (free : Loopless g) {r : Clause Nat}
    (hr : r ∈ (colourQuery g).2) : canonical r ∈ clean (colourQuery g).2 := by
  refine mem_clean.mpr ⟨⟨r,hr,rfl⟩,?_⟩
  intro s hs inside l hl
  have finiteSub : s.toFinset ⊆ r.toFinset := fun _ seen =>
    List.mem_toFinset.mpr (inside (List.mem_toFinset.mp seen))
  have equal : s.toFinset = r.toFinset := by
    apply Finset.eq_of_subset_of_card_le finiteSub
    rw [List.toFinset_card_of_nodup (edge_row_nodup free hr),
      List.toFinset_card_of_nodup (edge_row_nodup free hs),
      (colour_edges_positive hr).1,(colour_edges_positive hs).1]
  exact List.mem_toFinset.mp (equal.symm ▸ List.mem_toFinset.mpr hl)

private theorem overlap_excludes_matching {f : CNF Nat} {r s : Clause Nat} {l : Literal Nat}
    (hr : r ∈ f) (hs : s ∈ f) (diff : r ≠ s) (left : l ∈ r) (right : l ∈ s) :
    ¬ (ordinaryMenus f).flatten.Nodup := by
  intro unique
  have joined : (f.flatMap (List.map Prod.fst)).Nodup := by
    simpa only [ordinaryMenus,List.flatMap] using unique
  have separation := (List.nodup_flatMap.mp joined).2
  obtain ⟨i,hi,ri⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j,hj,sj⟩ := List.mem_iff_getElem.mp hs
  have ni : i ≠ j := by
    intro equal
    subst j
    exact diff (ri.symm.trans sj)
  have first : l.1 ∈ f[i].map Prod.fst := List.mem_map_of_mem (ri.symm ▸ left)
  have second : l.1 ∈ f[j].map Prod.fst := List.mem_map_of_mem (sj.symm ▸ right)
  rcases lt_or_gt_of_ne ni with before | after
  · exact List.disjoint_left.mp (separation.rel_getElem_of_lt hi hj before) first second
  · exact List.disjoint_left.mp (separation.rel_getElem_of_lt hj hi after) second first

theorem colour_matching_overlap {g : ColourGraph} (free : Loopless g) {v u w : Nat}
    (vu : adjacent g v u = true) (vw : adjacent g v w = true)
    (different : u ≠ w) (away : u ≠ v) :
    ¬ (ordinaryMenus (colourQuery g).2).flatten.Nodup ∧
      ¬ (ordinaryMenus (clean (colourQuery g).2)).flatten.Nodup := by
  obtain ⟨r,hr,rLaw⟩ := adjacent_colour_clause vu 0
  obtain ⟨s,hs,sLaw⟩ := adjacent_colour_clause vw 0
  let first : Literal Nat := (key v 0,true)
  let other : Literal Nat := (key u 0,true)
  have pinR : first ∈ r := (rLaw _).mpr (Or.inl rfl)
  have pinS : first ∈ s := (sLaw _).mpr (Or.inl rfl)
  have witness : other ∈ r := (rLaw _).mpr (Or.inr rfl)
  have absent : other ∉ s := by
    intro reads
    rcases (sLaw _).mp reads with same | same
    · exact away ((key_eq.mp (congrArg Prod.fst same)).1)
    · exact different ((key_eq.mp (congrArg Prod.fst same)).1)
  have notSame : r ≠ s := fun equal => absent (equal ▸ witness)
  have canonicalDiff : canonical r ≠ canonical s := by
    intro equal
    exact absent (mem_canonical.mp (equal ▸ mem_canonical.mpr witness))
  exact ⟨overlap_excludes_matching hr hs notSame pinR pinS,
    overlap_excludes_matching (every_edge_has_canonical_copy free hr) (every_edge_has_canonical_copy free hs)
      canonicalDiff (mem_canonical.mpr pinR) (mem_canonical.mpr pinS)⟩

private theorem match_declines {q : AffineClauseVolume.Query} (overlap : ¬ (ordinaryMenus q.2).flatten.Nodup) :
    solveParityDefects q = none := by
  simp [solveParityDefects,parityDefectReady,overlap]

theorem colour_matching_declines {g : ColourGraph} (covered : Scoped g) (free : Loopless g)
    {v u w : Nat} (vu : adjacent g v u = true) (vw : adjacent g v w = true)
    (different : u ≠ w) (away : u ≠ v) :
    solveSharedParity (colourQuery g) = none ∧ solveParityDefects (colourQuery g) = none := by
  have collides := colour_matching_overlap free vu vw different away
  constructor
  · rw [solveSharedParity,ite_eq_left (colour_ready g)]
    apply match_declines
    simpa only [trimmedParityQuery,colour_pruning_fixed covered free] using collides.2
  · exact match_declines collides.1

theorem hard_image_matching_declines (g : Standard) :
    solveSharedParity (hardImage g) = none ∧ solveParityDefects (hardImage g) = none := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (stable_nonempty g)
  let ns := neighbours (sourceGraph g) v
  have enough : 4 ≤ ns.length := attach_min_degree 4 (stableBase g) v (source_vertex hv)
  have first : 0 < ns.length := by omega
  have second : 1 < ns.length := by omega
  have unique : ns.Nodup := (List.nodup_dedup _).filter _
  have different : ns[0] ≠ ns[1] := by
    intro same
    exact Nat.zero_ne_one ((List.Nodup.getElem_inj_iff unique (hi := first) (hj := second)).mp same)
  have vu := mem_neighbours.mp (show ns[0] ∈ neighbours (sourceGraph g) v from List.getElem_mem first)
  have vw := mem_neighbours.mp (show ns[1] ∈ neighbours (sourceGraph g) v from List.getElem_mem second)
  exact colour_matching_declines (source_scope g) (source_loopless g) vu.2.2 vw.2.2 different vu.2.1

theorem raw_hard_entry_reaches_dual_count (g : Standard) :
    solvePureRepairCNF (rawHardImage g) = solveDualParityCNF (rawHardImage g) := by
  have noPure := (hard_image_closed g).2.2.2.2.2
  obtain ⟨noShared,noDefects⟩ := hard_image_matching_declines g
  simp [solvePureRepairCNF,solveSharedParityCNF,solveParityDefectsCNF,raw_hard_source,noPure,noShared,noDefects]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
