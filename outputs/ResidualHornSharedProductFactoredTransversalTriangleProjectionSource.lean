import ResidualHornSharedProductFactoredTransversalTriangleProjection

/-! Recover the three blocker lists from signed occurrences, and generate
    conflict edges only after removing the selected triple. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedJoinHardness (Joint)
open Fans (Adj conflictEdges)

set_option maxRecDepth 19000
set_option maxHeartbeats 4600000

abbrev SourceInput := CNF Nat × Nat

def target (f : CNF Nat) (i j : Nat) : Mark :=
  (slot i j, (f.getD (i-1) []).getD j (0,false))

def sourceNeighbours (f : CNF Nat) (i j : Nat) : List Nat :=
  if i = 0 then [] else
    (((marks f).filter fun r => opposed (target f i j) r && Fans.outside r.1 i).map Prod.fst).dedup

def sourceBuckets (f : CNF Nat) (i : Nat) : Buckets :=
  (sourceNeighbours f i 0,sourceNeighbours f i 1,sourceNeighbours f i 2)

def survivingMarks (f : CNF Nat) (i : Nat) : List Mark :=
  (marks f).filter fun r => Fans.outside r.1 i

def survivingTriangles (f : CNF Nat) (i : Nat) : Fans.Graph :=
  ((List.range (f.length+1)).filter fun t => t != i).flatMap triangle

def sourceOrdinary (f : CNF Nat) (i : Nat) : CNF Nat :=
  edgeRows (survivingTriangles f i) ++ conflicts (survivingMarks f i)

def buildFromSource (p : SourceInput) : Residual :=
  ((sourceOrdinary p.1 p.2,exteriorBoard p.1 p.2),sourceBuckets p.1 p.2)

private theorem conflict_members {ms : List Mark} {x y : Nat} :
    (x,y) ∈ conflictEdges ms ↔
      ∃ l ∈ ms, ∃ r ∈ ms,opposed l r = true ∧ l.1 = x ∧ r.1 = y := by
  simp only [conflictEdges,List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨l,hl,r,⟨hr,test⟩,a,b⟩
    exact ⟨l,hl,r,hr,test,a,b⟩
  · rintro ⟨l,hl,r,hr,test,a,b⟩
    exact ⟨l,hl,r,⟨hr,test⟩,a,b⟩

private theorem conflict_rows (ms : List Mark) : edgeRows (conflictEdges ms) = conflicts ms := by
  simp [edgeRows,conflictEdges,conflicts,List.map_flatMap,List.map_map,Function.comp_def]

private theorem flip_opposed {l r : Mark} (test : opposed l r = true) : opposed r l = true := by
  have only := Bool.and_eq_true_iff.mp test
  have distinct : l.1 ≠ r.1 := bne_iff_ne.mp only.1
  have opposite := beq_iff_eq.mp only.2
  have involution (lit : Literal Nat) :
      AffineClauseVolume.opposite (AffineClauseVolume.opposite lit) = lit := by
    obtain ⟨_,_⟩ := lit
    simp [AffineClauseVolume.opposite]
  have reverse := (congrArg AffineClauseVolume.opposite opposite).trans (involution r.2)
  exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr distinct.symm,beq_iff_eq.mpr reverse.symm⟩

theorem source_neighbour_mem {f : CNF Nat} {i j u : Nat}
    (live : i < f.length+1) (small : j < 3) :
    u ∈ sourceNeighbours f i j ↔ u ∈ neighbours (graph f) i j := by
  cases i with
  | zero =>
    simp only [sourceNeighbours,ite_true,List.not_mem_nil,false_iff,neighbour_mem]
    rintro ⟨outside,edgeUsed⟩
    have pair := external_edges edgeUsed (by rwa [Fans.slot_block 0 small])
    rcases pair with h | h
    · obtain ⟨l,hl,r,hr,_,_,eq⟩ := conflict_members.mp h
      have min := mark_lower hr
      dsimp [slot] at eq
      omega
    · obtain ⟨l,hl,r,hr,_,eq,_⟩ := conflict_members.mp h
      have min := mark_lower hl
      dsimp [slot] at eq
      omega
  | succ k =>
    have index : k < f.length := by omega
    let l := target f (k+1) j
    have picked : (f[k],k) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem index)
    have tl : l = mark (f[k],k) j := by simp [l,target,mark,List.getElem?_eq_getElem index]
    have inside : l ∈ marks f := tl.symm ▸ (mark_mem.mpr ⟨(f[k],k),picked,j,small,rfl⟩)
    have leg : l.1 = slot (k+1) j := rfl
    have key : u ∈ sourceNeighbours f (k+1) j ↔
        ∃ r ∈ marks f,opposed l r = true ∧ k+1 ≠ r.1/3 ∧ r.1 = u := by
      simp only [sourceNeighbours,Nat.succ_ne_zero,ite_false,List.mem_dedup,List.mem_map,
        List.mem_filter,Bool.and_eq_true,Fans.outside_exact]
      constructor
      · rintro ⟨r,⟨hr,hit,off⟩,eq⟩
        exact ⟨r,hr,hit,off,eq⟩
      · rintro ⟨r,hr,hit,off,rfl⟩
        exact ⟨r,⟨hr,hit,off⟩,rfl⟩
    rw [key,neighbour_mem]
    constructor
    · rintro ⟨r,hr,hit,off,rfl⟩
      exact ⟨off.symm,.inr (List.mem_append_right _ (conflict_members.mpr ⟨l,inside,r,hr,hit,leg,rfl⟩))⟩
    · rintro ⟨off,edgeUsed⟩
      have atConflict := external_edges edgeUsed (by rwa [Fans.slot_block _ small])
      obtain ⟨r,hr,s,hs,opp,matched,read⟩ :
          ∃ r ∈ marks f, ∃ s ∈ marks f,opposed r s = true ∧ r.1 = slot (k+1) j ∧ s.1 = u := by
        rcases atConflict with h | h
        · obtain ⟨s,hs,r,hr,hit,a,b⟩ := conflict_members.mp h
          exact ⟨r,hr,s,hs,flip_opposed hit,b,a⟩
        · exact conflict_members.mp h
      have found := unique_label hr inside (matched.trans leg.symm)
      have outsideS : k+1 ≠ s.1/3 := by rw [read]; exact off.symm
      exact ⟨s,hs,found ▸ opp,outsideS,read⟩

theorem surviving_graph (f : CNF Nat) (i : Nat) (u v : Nat) :
    (u,v) ∈ survivingTriangles f i ++ conflictEdges (survivingMarks f i) ↔
      (u,v) ∈ exterior (graph f) i := by
  simp only [exterior_mem,graph,List.mem_append]
  have localScope {t : Nat} (used : (u,v) ∈ triangle t) :
      u/3 = t ∧ v/3 = t := by
    obtain ⟨j,hj,k,hk,_,rfl,rfl⟩ := triangle_mem used
    exact ⟨Fans.slot_block t hj,Fans.slot_block t hk⟩
  have keepLocal :
      (u,v) ∈ survivingTriangles f i ↔ (u,v) ∈ localEdges f ∧ u/3 ≠ i ∧ v/3 ≠ i := by
    simp only [survivingTriangles,List.mem_flatMap,List.mem_filter,List.mem_range,bne_iff_ne,local_mem]
    constructor
    · rintro ⟨t,⟨live,off⟩,used⟩
      have read := localScope used
      exact ⟨⟨t,live,used⟩,read.1.trans_ne off,read.2.trans_ne off⟩
    · rintro ⟨⟨t,live,used⟩,off,_⟩
      exact ⟨t,⟨live,fun eq => off ((localScope used).1.trans eq)⟩,used⟩
  have keepConflicts : (u,v) ∈ conflictEdges (survivingMarks f i) ↔
      (u,v) ∈ conflictEdges (marks f) ∧ u/3 ≠ i ∧ v/3 ≠ i := by
    simp only [conflict_members,survivingMarks,List.mem_filter,Fans.outside_exact]
    constructor
    · rintro ⟨l,⟨hl,offL⟩,r,⟨hr,offR⟩,hit,rfl,rfl⟩
      exact ⟨⟨l,hl,r,hr,hit,rfl,rfl⟩,offL.symm,offR.symm⟩
    · rintro ⟨⟨l,hl,r,hr,hit,rfl,rfl⟩,offL,offR⟩
      exact ⟨l,⟨hl,offL.symm⟩,r,⟨hr,offR.symm⟩,hit,rfl,rfl⟩
  rw [keepLocal,keepConflicts]
  tauto

theorem source_ordinary_mem (f : CNF Nat) (i : Nat) (c : Clause Nat) :
    c ∈ sourceOrdinary f i ↔ c ∈ edgeRows (exterior (graph f) i) := by
  rw [sourceOrdinary,← conflict_rows]
  simp only [edgeRows,← List.map_append,List.mem_map]
  refine exists_congr fun ⟨u,v⟩ => and_congr_left ?_
  intro _
  exact surviving_graph f i u v

theorem direct_holds {f : CNF Nat} {i : Nat} (live : i < f.length+1) (a : Assignment) :
    Holds (buildFromSource (f,i)) a ↔ Holds (build ((f,graph f),i)) a := by
  have ordinary : (sourceOrdinary f i).eval a = true ↔ (edgeRows (exterior (graph f) i)).eval a = true := by
    simp only [CNF.eval_eq_true_iff,source_ordinary_mem]
  have bucket (j : Nat) (small : j < 3) :
      Clear (sourceNeighbours f i j) a ↔ Clear (neighbours (graph f) i j) a := by
    simp only [Clear,source_neighbour_mem live small]
  change ((sourceOrdinary f i).eval a = true ∧ (exteriorBoard f i).Holds a ∧ Allows (sourceBuckets f i) a) ↔
    ((edgeRows (exterior (graph f) i)).eval a = true ∧ (exteriorBoard f i).Holds a ∧ Allows (buckets (graph f) i) a)
  exact ordinary.and (Iff.rfl.and ((bucket 0 (by decide)).or ((bucket 1 (by decide)).or (bucket 2 (by decide)))))

theorem direct_project_exact {f : CNF Nat} {i : Nat} (live : i < f.length+1) :
    (∃ a,Holds (buildFromSource (f,i)) a) ↔ Joint (encode f) :=
  (exists_congr (direct_holds live)).trans (project_exact live)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
