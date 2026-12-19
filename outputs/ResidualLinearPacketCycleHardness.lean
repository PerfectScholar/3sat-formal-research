import ResidualNonGrowingPivotLinearPacketCycles
import ResidualNAEWireComplexity
import ResidualHornPairAllDepthFixtures

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness

open Cslib.Logic.PL Cslib.Complexity
open PacketBarrier (triple ordered_triple)
open NAE (Rows Coloring edgesOf)

set_option maxHeartbeats 2400000

def positiveRow (r : List Nat) : Clause Nat := r.map (·,true)

def orderedNames (r : List Nat) : List Nat :=
  let t := triple (positiveRow r)
  [t.1.1,t.2.1.1,t.2.2.1]

def orderedRow (r : List Nat) : Clause Nat := positiveRow (orderedNames r)

def normalize (rs : Rows) : CNF Nat := (rs.map orderedRow).dedup

private theorem positive_names (r : List Nat) : (positiveRow r).map Prod.fst = r := by
  simp [positiveRow,List.map_map,Function.comp_def]

private theorem orderedNames_mem {r : List Nat} (len : r.length = 3) (x : Nat) :
    x ∈ orderedNames r ↔ x ∈ r := by
  have rawLen : (positiveRow r).length = 3 := by simpa [positiveRow] using len
  simpa only [orderedNames,positive_names] using triple_names rawLen x

private theorem orderedNames_sorted {r : List Nat} (len : r.length = 3) (nd : r.Nodup) :
    (orderedNames r).Pairwise (· < ·) := by
  have proper : (positiveRow r).IsExactThreeDistinct :=
    ⟨by simpa [positiveRow] using len,by simpa only [positive_names] using nd⟩
  have ⟨first,second⟩ := ordered_triple proper
  simp [orderedNames,List.pairwise_cons,first,second,first.trans second]

private theorem normalized_row {rs : Rows} {row : Clause Nat} (hr : row ∈ normalize rs) :
    ∃ r ∈ rs, orderedRow r = row := List.mem_map.mp (List.mem_dedup.mp hr)

theorem normalize_shape {rs : Rows} (shape : ∀ r ∈ rs,r.length = 3 ∧ r.Nodup) :
    (normalize rs).IsExactThreeDistinct := by
  intro row hr
  obtain ⟨r,used,rfl⟩ := normalized_row hr
  have h := shape r used
  exact ⟨rfl,by simpa only [orderedRow,positive_names] using (orderedNames_sorted h.1 h.2).nodup⟩

private theorem normalized_support {r : List Nat} (len : r.length = 3) :
    ((orderedRow r).map Prod.fst).toFinset = r.toFinset := by
  ext x
  simpa only [List.mem_toFinset,orderedRow,positive_names] using orderedNames_mem len x

theorem normalize_edges {rs : Rows} (width : ∀ r ∈ rs,r.length = 3) :
    edgesOf ((normalize rs).map (List.map Prod.fst)) = edgesOf rs := by
  ext e
  constructor
  · intro present
    obtain ⟨_,seen,eq⟩ := NAE.mem_edgesOf.mp present
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨r,hr,rfl⟩ := normalized_row used
    exact NAE.mem_edgesOf.mpr ⟨r,hr,(normalized_support (width r hr)).symm.trans eq⟩
  · intro present
    obtain ⟨r,hr,rfl⟩ := NAE.mem_edgesOf.mp present
    have used : orderedRow r ∈ normalize rs := List.mem_dedup.mpr (List.mem_map_of_mem hr)
    exact NAE.mem_edgesOf.mpr ⟨_,List.mem_map_of_mem used,normalized_support (width r hr)⟩

theorem normalize_linear {rs : Rows} (shape : ∀ r ∈ rs,r.length = 3 ∧ r.Nodup)
    (expand : NAE.LargeUnions (edgesOf rs) 2) : SourceLinear (normalize rs) := by
  intro p hp q hq u uP v vP distinct uQ vQ
  have usedP := List.fst_mem_of_mem_zipIdx hp
  have usedQ := List.fst_mem_of_mem_zipIdx hq
  let pNames := (p.1.map Prod.fst).toFinset
  let qNames := (q.1.map Prod.fst).toFinset
  have whole := normalize_edges (fun r hr => (shape r hr).1)
  have pIn : pNames ∈ edgesOf rs := by
    rw [← whole]
    exact NAE.mem_edgesOf.mpr ⟨_,List.mem_map_of_mem usedP,rfl⟩
  have qIn : qNames ∈ edgesOf rs := by
    rw [← whole]
    exact NAE.mem_edgesOf.mpr ⟨_,List.mem_map_of_mem usedQ,rfl⟩
  have same : pNames = qNames := by
    by_contra different
    have upper := NAE.overlap_small (NAE.uniform_of_rows shape) expand pIn qIn different
    have lower : 1 < (pNames ∩ qNames).card :=
      Finset.one_lt_card_iff.mpr ⟨u,v,Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr uP,List.mem_toFinset.mpr uQ⟩,
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr vP,List.mem_toFinset.mpr vQ⟩,distinct⟩
    omega
  have sameRow : p.1 = q.1 := by
    obtain ⟨r,hr,readP⟩ := normalized_row usedP
    obtain ⟨s,hs,readQ⟩ := normalized_row usedQ
    have key (x : Nat) : x ∈ orderedNames r ↔ x ∈ orderedNames s := by
      have pKey : pNames = (orderedNames r).toFinset := by simp [pNames,← readP,orderedRow,positive_names]
      have qKey : qNames = (orderedNames s).toFinset := by simp [qNames,← readQ,orderedRow,positive_names]
      simpa only [pKey,qKey,List.mem_toFinset] using
        (show x ∈ pNames ↔ x ∈ qNames from by rw [same])
    have sorted (row : List Nat) (seen : row ∈ rs) := orderedNames_sorted (shape row seen).1 (shape row seen).2
    exact readP.symm.trans ((congrArg positiveRow ((sorted r hr).eq_of_mem_iff (sorted s hs) key)).trans readQ)
  obtain ⟨r,i⟩ := p
  obtain ⟨s,j⟩ := q
  obtain ⟨_,first⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hp)
  obtain ⟨_,second⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hq)
  exact (List.nodup_dedup _).getElem_inj_iff.mp (first.trans (sameRow.trans second.symm))

theorem normalize_positive (rs : Rows) : OneSAT.positiveCheck (normalize rs) = true := by
  apply (OneSAT.positiveCheck_iff _).mpr
  intro row hr l hl
  obtain ⟨r,_,rfl⟩ := normalized_row hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
  rfl

theorem normalize_sat {rs : Rows} (width : ∀ r ∈ rs,r.length = 3) :
    (normalize rs).NAESatisfiable ↔ ∃ a, Coloring (edgesOf rs) a := by
  apply exists_congr
  intro a
  rw [NAE.positive_coloring _ (normalize_positive rs),normalize_edges width]

def wired (g : NAE.EqualityGadget 2) (f : CNF Nat) : Rows :=
  NAE.wiredRows g (f.flatMap NAEEUThreeSAT.clause)

def source (g : NAE.EqualityGadget 2) (f : CNF Nat) : CNF Nat :=
  if PositiveOneInExactThreeSAT.syntaxCheck f then normalize (wired g f) else normalize NAE.fanoTriples

private theorem fano_rows_shape : ∀ r ∈ NAE.fanoTriples,r.length = 3 ∧ r.Nodup := by decide +kernel

theorem source_shape (g : NAE.EqualityGadget 2) (f : CNF Nat) :
    (source g f).IsExactThreeDistinct := by
  unfold source
  split
  · exact normalize_shape (fun _ hr => NAE.wiredRows_shape g _ hr)
  · exact normalize_shape fano_rows_shape

theorem source_linear (g : NAE.EqualityGadget 2) (f : CNF Nat) : SourceLinear (source g f) := by
  unfold source
  split
  · exact normalize_linear (fun _ hr => NAE.wiredRows_shape g _ hr) (NAE.wired_expands g _)
  · exact normalize_linear fano_rows_shape NAE.fano_expands_two

theorem source_exact (g : NAE.EqualityGadget 2) (f : CNF Nat) :
    (source g f).NAESatisfiable ↔ f ∈ PositiveOneInExactThreeSAT := by
  by_cases pass : PositiveOneInExactThreeSAT.syntaxCheck f = true
  · have widths (r : List Nat) (used : r ∈ wired g f) : r.length = 3 :=
      (NAE.wiredRows_shape g _ used).1
    have old := NAE.compileFixed_correct (cap := 0) g f
    rw [NAE.compileFixed,ite_eq_left pass] at old
    have encodeEquiv : (NAE.encodeRows (wired g f)).Satisfiable ↔ ∃ a, Coloring (edgesOf (wired g f)) a :=
      exists_congr fun a => NAE.encodeRows_coloring _ a
    exact (by
      rw [source,ite_eq_left pass]
      exact (normalize_sat widths).trans (encodeEquiv.symm.trans old))
  · have outside : f ∉ PositiveOneInExactThreeSAT := fun yes =>
      pass ((PositiveOneInExactThreeSAT.mem_iff_syntaxCheck f).mp yes).1
    have uncolorable : ¬ (normalize NAE.fanoTriples).NAESatisfiable :=
      fun yes => NAE.fano_not_colored ((normalize_sat (fun r hr => (fano_rows_shape r hr).1)).mp yes)
    simp [source,pass,outside,uncolorable]

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness
