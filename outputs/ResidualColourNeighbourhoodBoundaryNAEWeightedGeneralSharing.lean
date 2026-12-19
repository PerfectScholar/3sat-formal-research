import ResidualColourNeighbourhoodBoundaryNAEWeightedBoundedPivotClosureNative
import ResidualAdaptivePairRowQuotientNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Sharing

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

local notation "rowKey" => CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.canonical
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient
  (canonical_nae canonical_congr canonical_flip canonical_source flip)

def aligned (r : WeightedRow) : WeightedRow := (rowKey r.1,r.2)

def byKey (f : WeightedFormula) (key : Row) : WeightedFormula :=
  f.filter (fun r=>r.1==key)

def gather (f : WeightedFormula) (key : Row) : WeightedRow :=
  (key,((byKey f key).map Prod.snd).sum)

def merge (f : WeightedFormula) : WeightedFormula :=
  ((f.map Prod.fst).dedup).map (gather f)

def compact (f : WeightedFormula) : WeightedFormula :=
  pruneZero (merge ((canonical f).map aligned))

theorem aligned_penalty (r : WeightedRow) (a : Nat→Bool) :
    penalty (aligned r).2 (aligned r).1 a=penalty r.2 r.1 a := by
  have eq : Mix a (rowKey r.1)↔Mix a r.1 := canonical_nae a r.1
  by_cases h : Mix a r.1
  · exact (penalty_of_mix r.2 (eq.mpr h)).trans (penalty_of_mix r.2 h).symm
  · exact (penalty_of_not_mix r.2 (fun q=>h (eq.mp q))).trans (penalty_of_not_mix r.2 h).symm

theorem aligned_cost (f : WeightedFormula) (a : Nat→Bool) : cost (f.map aligned) a=cost f a := by
  unfold cost
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  exact aligned_penalty r a

private theorem sum_partition {α : Type} (rows : List α) (p : α→Bool) (f : α→Int) :
    ((rows.filter p).map f).sum+((rows.filter fun x=> !p x).map f).sum=(rows.map f).sum := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    cases hit : p x <;> simp only [List.filter_cons,hit,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.sum_cons] <;> omega

private theorem sum_key_groups (keys : List Row) (rows : WeightedFormula) (f : WeightedRow→Int)
    (unique : keys.Nodup) (covers : ∀ r∈rows,r.1∈keys) :
    (keys.map fun k=>((byKey rows k).map f).sum).sum=(rows.map f).sum := by
  induction keys generalizing rows with
  | nil =>
    cases rows with
    | nil => rfl
    | cons r tail => exact False.elim (List.not_mem_nil (covers r (by simp)))
  | cons key tail ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp unique
    let rest := rows.filter (fun r=> !(r.1==key))
    have keep : ∀ r∈rest,r.1∈tail := by
      intro r hr
      obtain ⟨seen,away⟩ := List.mem_filter.mp hr
      have ne : r.1≠key := by simpa using away
      exact (List.mem_cons.mp (covers r seen)).resolve_left ne
    have remove (k : Row) (hk : k∈tail) : byKey rows k=byKey rest k := by
      have apart : k≠key := fun eq=>fresh (eq ▸ hk)
      unfold byKey rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases e : r.1=k
      · simp [e,apart]
      · simp [e]
    have same : (tail.map fun k=>((byKey rows k).map f).sum)=
        (tail.map fun k=>((byKey rest k).map f).sum) := by
      apply List.map_congr_left
      intro k hk
      rw [remove k hk]
    simp only [List.map_cons,List.sum_cons]
    rw [same,ih rest nodup keep]
    exact sum_partition rows (fun r=>r.1==key) f

private theorem penalty_sum (r : Row) (ws : List Int) (a : Nat→Bool) :
    penalty ws.sum r a=(ws.map (fun w=>penalty w r a)).sum := by
  by_cases h : Mix a r
  · rw [penalty_of_mix _ h]
    have zero : (ws.map (fun w=>penalty w r a))=ws.map (fun _=>0) := by
      apply List.map_congr_left
      intro w _
      exact penalty_of_mix w h
    simp [zero]
  · rw [penalty_of_not_mix _ h]
    have same : (ws.map (fun w=>penalty w r a))=ws := by
      conv_rhs => rw [←List.map_id ws]
      apply List.map_congr_left
      intro w _
      exact penalty_of_not_mix w h
    rw [same]

theorem gather_cost (f : WeightedFormula) (key : Row) (a : Nat→Bool) :
    penalty (gather f key).2 (gather f key).1 a=
      ((byKey f key).map (fun r=>penalty r.2 r.1 a)).sum := by
  unfold gather
  rw [penalty_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r rm
  have eq : r.1=key := by simpa using (List.mem_filter.mp rm).2
  simp [eq]

theorem merge_cost (f : WeightedFormula) (a : Nat→Bool) :
    cost (merge f) a=cost f a := by
  let keys := (f.map Prod.fst).dedup
  let value := fun r : WeightedRow=>penalty r.2 r.1 a
  have eq := sum_key_groups keys f value (List.nodup_dedup _) (fun r rm=>List.mem_dedup.mpr (List.mem_map_of_mem rm))
  unfold cost merge
  change ((keys.map (gather f)).map value).sum=(f.map value).sum
  rw [List.map_map,←eq]
  congr 1
  apply List.map_congr_left
  intro key _
  exact gather_cost f key a

theorem compact_cost (f : WeightedFormula) (a : Nat→Bool) : cost (compact f) a=cost f a := by
  rw [compact,prune_zero_cost,merge_cost,aligned_cost,canonical_cost]

theorem compact_exact (f : WeightedFormula) (t : Int) : FeasibleAt (compact f) t↔FeasibleAt f t :=
  exists_congr (fun a=>by rw [compact_cost])

theorem merge_nonnegative (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) :
    ∀ q∈merge f,0≤q.2 := by
  intro q qm
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp qm
  apply List.sum_nonneg
  intro w wm
  obtain ⟨r,rm,rfl⟩ := List.mem_map.mp wm
  exact nn r (List.mem_filter.mp rm).1

theorem compact_valid (f : WeightedFormula) (ok : valid f=true) : valid (compact f)=true := by
  have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using ok
  have g := canonical_good f nn
  apply List.all_eq_true.mpr
  intro q qm
  apply decide_eq_true
  apply merge_nonnegative _ _ q (List.mem_filter.mp qm).1
  intro r rm
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp rm
  exact (g s sm).2.2

theorem merge_keys_unique (f : WeightedFormula) : ((merge f).map Prod.fst).Nodup := by
  simp [merge,List.map_map,Function.comp_def,gather]
  exact List.nodup_dedup _

theorem merge_length (f : WeightedFormula) : (merge f).length≤f.length := by
  simpa [merge] using (List.dedup_sublist (f.map Prod.fst)).length_le

theorem compact_length (f : WeightedFormula) : (compact f).length≤f.length := by
  have h := (List.length_filter_le (p:=fun r : WeightedRow=>r.2!=0) _).trans (merge_length ((canonical f).map aligned))
  exact h.trans (by simpa using canonical_length f)

private theorem perm_carries {r s : Row} (perm : r.Perm s) (v : Nat) :
    carries v r=carries v s := by
  apply Bool.eq_iff_iff.mpr
  simp only [carries_exact,perm.mem_iff]

theorem aligned_carries (r : WeightedRow) (v : Nat) : carries v (aligned r).1=carries v r.1 := by
  rcases canonical_source r.1 with h | h
  · exact perm_carries h v
  · have eq := perm_carries h v
    change carries v (rowKey r.1)=carries v (r.1.map opposite) at eq
    exact eq.trans (Closure.carries_flip v r.1)

theorem aligned_degree (f : WeightedFormula) (v : Nat) : degree (f.map aligned) v=degree f v := by
  unfold degree hits
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro r _
  exact aligned_carries r v

theorem merge_degree (f : WeightedFormula) (v : Nat) : degree (merge f) v≤degree f v := by
  unfold degree hits merge
  rw [List.filter_map,List.length_map]
  change (((f.map Prod.fst).dedup).filter (carries v)).length≤_
  have sub := ((List.dedup_sublist (f.map Prod.fst)).filter (carries v)).length_le
  rw [List.filter_map,List.length_map] at sub
  exact sub

theorem compact_degree (f : WeightedFormula) (v : Nat) : degree (compact f) v≤degree f v := by
  have h : (compact f).Sublist (merge ((canonical f).map aligned)) := List.filter_sublist
  have d := (h.filter (fun r=>carries v r.1)).length_le
  exact d.trans ((merge_degree _ v).trans ((aligned_degree _ v).le.trans (canonical_degree f v)))

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev R := encClause N
private abbrev Rs := encList R
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev O := encOption B
private abbrev X := encPair Ws R

attribute [local irreducible] ComputableInPolyTime

theorem aligned_poly : ComputableInPolyTime aligned W W :=
  (CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.canonical_poly.comp
    (fst R I)).prod (snd R I)

theorem by_key_poly : ComputableInPolyTime (fun p : WeightedFormula×Row=>byKey p.1 p.2) X Ws := by
  let frame := fst X W
  let r := snd X W
  exact filterWithInput (test:=fun (p : WeightedFormula×Row) (r : WeightedRow)=>r.1==p.2)
    (fst Ws R) (beq r.fst' frame.snd')

theorem gather_poly : ComputableInPolyTime (fun p : WeightedFormula×Row=>gather p.1 p.2) X W :=
  (snd Ws R).prod (intBin_sum.comp ((map (snd R I)).comp by_key_poly))

theorem merge_poly : ComputableInPolyTime merge Ws Ws := by
  let keys := (AutarkyProfile.dedup_poly R).comp (map (fst R I))
  exact mapWithInput (f:=gather) keys gather_poly

theorem compact_poly : ComputableInPolyTime compact Ws Ws :=
  prune_zero_poly.comp (merge_poly.comp ((map aligned_poly).comp canonical_poly))

def solveCompacted (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    (Bounded.solveBounded k (compact f) t).orElse fun _=>
      Bounded.solveBounded k (compact (Bounded.core k f)) t
  else none

theorem solve_compacted_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveCompacted k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases h : Bounded.solveBounded k (compact f) t with
    | some c =>
      have answer : Bounded.solveBounded k (compact f) t=some b := by simpa [solveCompacted,ok,h] using hit
      exact (Bounded.solve_bounded_exact k _ _ _ answer).trans (compact_exact f t)
    | none =>
      have answer : Bounded.solveBounded k (compact (Bounded.core k f)) t=some b := by
        simpa [solveCompacted,ok,h] using hit
      exact (Bounded.solve_bounded_exact k _ _ _ answer).trans ((compact_exact _ t).trans (Bounded.core_exact k f t ok))
  · simp [solveCompacted,ok] at hit

theorem solve_compacted_poly (k : Nat) : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>solveCompacted k p.1 p.2) (encPair Ws I) O := by
  let X := encPair Ws I
  let f := fst Ws I
  let t := snd Ws I
  let first := (Bounded.solve_bounded_poly k).comp ((compact_poly.comp f).prod t)
  let next := (Bounded.solve_bounded_poly k).comp ((compact_poly.comp ((Bounded.core_poly k).comp f)).prod t)
  let all := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    first next ((optionSome B).comp (snd X B))
  refine ((valid_poly.comp f).ite all (const (encOut:=O) none)).of_enc_eq ?_
  intro p
  by_cases h : valid p.1=true
  · cases e : Bounded.solveBounded k (compact p.1) p.2 <;> simp [solveCompacted,h,e,Function.comp_apply]
  · simp [solveCompacted,h,Function.comp_apply]

#print axioms merge_cost
#print axioms compact_cost
#print axioms compact_valid
#print axioms merge_keys_unique
#print axioms compact_length
#print axioms compact_degree
#print axioms compact_poly
#print axioms solve_compacted_exact
#print axioms solve_compacted_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Sharing

