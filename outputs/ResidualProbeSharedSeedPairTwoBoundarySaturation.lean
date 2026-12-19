import ResidualProbeSharedSeedPairTwoBoundarySearch

/-! Share discovered regions across pairs, then saturate both rules with active vertices as fuel. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Saturation

open Cslib.Logic.PL Cslib.Complexity
open Function
open Pivot (Exact)
open Leaves.Closure (Packet State)
open Leaves.Closure.Joint

abbrev Entry := Candidate × List Nat
abbrev Pairing := Entry × Entry
abbrev Fits := DoubleCover.Tie.FixedPoint.within

def catalog (g : Edges) : List Entry :=
  (candidates g).map fun q => (q,region g q)

def pairs (g : Edges) : List Pairing :=
  let found := catalog g
  found.flatMap fun a => found.map (a, ·)

def aligned (a b : Candidate) : Bool :=
  ((a.1.1 == b.1.1) && (a.2 == b.2)) ||
    ((a.1.1 == b.2) && (a.2 == b.1.1))

def mergeProbe (g : Edges) (ab : Pairing) : Option Packet :=
  if aligned ab.1.1 ab.2.1 then
    offer g ab.1.1.1.1 ab.1.1.2 (ab.1.2 ++ ab.2.2).dedup
  else none

def mergePick (g : Edges) : Option Pairing := (pairs g).find? fun q => (mergeProbe g q).isSome

def merged (g : Edges) : Option Packet := (mergePick g).elim none (mergeProbe g)

private theorem entry_source {g : Edges} {q : Entry} (seen : q ∈ catalog g) :
    q.1 ∈ candidates g ∧ q.2 = region g q.1 := by
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp seen
  exact ⟨h,rfl⟩

private theorem terminals {g : Edges} {q : Candidate} (seen : q ∈ candidates g) :
    q.1.1 ∈ vertices g ∧ q.2 ∈ vertices g := by
  obtain ⟨e,he,row⟩ := List.mem_flatMap.mp seen
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp row
  exact ⟨(Pendant.oriented_exact.mp he).elim
    (fun h => vertices_iff.mpr ⟨e,h,.inl rfl⟩) (fun h => vertices_iff.mpr ⟨e.swap,h,.inr rfl⟩),hv⟩

theorem merge_result {g : Edges} {ab : Pairing} {p : Packet}
    (paired : ab ∈ pairs g) (h : mergeProbe g ab = some p) : Result g p := by
  obtain ⟨a,ha,row⟩ := List.mem_flatMap.mp paired
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp row
  obtain ⟨ca,ra⟩ := entry_source ha
  obtain ⟨_,rb⟩ := entry_source hb
  obtain ⟨u,v⟩ := terminals ca
  have inside : (a.2 ++ b.2).dedup ⊆ vertices g := by
    rw [ra,rb]
    intro x hx
    exact (List.mem_append.mp (List.mem_dedup.mp hx)).elim
      (fun h => region_inside g a.1 h) (fun h => region_inside g b.1 h)
  by_cases yes : aligned a.1 b.1 = true
  · exact offer_result u v inside (List.nodup_dedup _) (by simpa [mergeProbe,yes] using h)
  · simp [mergeProbe,yes] at h

theorem merged_result {g : Edges} {p : Packet} (h : merged g = some p) : Result g p := by
  cases selected : mergePick g with
  | none => simp [merged,selected] at h
  | some q =>
    exact merge_result (List.mem_of_find?_eq_some selected) (by simpa [merged,selected] using h)

theorem merged_exists {g : Edges} {q : Pairing} {p : Packet}
    (seen : q ∈ pairs g) (found : mergeProbe g q = some p) : ∃ p',merged g = some p' := by
  cases h : mergePick g with
  | none =>
    have rejected := List.find?_eq_none.mp h q seen
    simp [found] at rejected
  | some r =>
    have works := List.find?_some (p := fun q => (mergeProbe g q).isSome) h
    cases outcome : mergeProbe g r with
    | none => simp [outcome] at works
    | some v => exact ⟨v,by simp [merged,h,outcome]⟩

private theorem exact_exists (g : Edges) : ∃ n,Exact g n := by
  classical
  let names := (vertices g).toFinset
  let fitting := fun n => ∃ s : Finset Nat,s ⊆ names ∧ edgeCover g s ∧ s.card = n
  have any : ∃ n,fitting n := by
    refine ⟨names.card,names,fun _ h => h,?_,rfl⟩
    intro e he
    exact .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩))
  refine ⟨Nat.find any,Nat.find_spec any,fun s all => ?_⟩
  have kept : edgeCover g (s ∩ names) := by
    intro e he
    exact (all e he).imp
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
      (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
  have witness : fitting (s ∩ names).card := ⟨s ∩ names,Finset.inter_subset_right,kept,rfl⟩
  exact (Nat.find_min' any witness).trans (Finset.card_le_card Finset.inter_subset_left)

private theorem fits_exact {g : Edges} {n : Nat} (e : Exact g n) (k : Nat) : Fits (g,k) ↔ n ≤ k := by
  constructor
  · rintro ⟨s,hit,cap⟩
    exact (e.2 s hit).trans cap
  · intro keep
    obtain ⟨s,_,hit,eq⟩ := e.1
    exact ⟨s,hit,eq.symm ▸ keep⟩

private theorem old_result {g : Edges} {p : Packet} (legacy : Leaves.Closure.Joint.Rule g p) : Result g p := by
  refine ⟨?_,legacy.verticesIn,legacy.edgeCount.trans (Nat.le_add_right ..),legacy.charge,?_⟩
  · have limit := legacy.charge
    have positive := legacy.positive
    omega
  · intro k
    obtain ⟨n,best⟩ := exact_exists p.1
    change Fits (g,k) ↔ p.2 ≤ k ∧ Fits (p.1,k-p.2)
    rw [fits_exact (legacy.exactLift best),fits_exact best]
    omega

def simplify (g : Edges) : Option Packet :=
  (extra g).orElse fun _ => (merged g).orElse fun _ => Pendant.simplify g

theorem simplify_result {g : Edges} {p : Packet} (found : simplify g = some p) : Result g p := by
  cases first : extra g with
  | some q => exact extra_result (by simpa [simplify,first] using found)
  | none =>
    cases second : merged g with
    | some q => exact merged_result (by simpa [simplify,first,second] using found)
    | none => exact old_result (Pendant.simplify_valid (by simpa [simplify,first,second] using found))

def close (g : Edges) : Packet := Neighborhood.run simplify g

private theorem step_resources (s : State) :
    (Neighborhood.step simplify s).1.1.length ≤ s.1.1.length+2 ∧
    vertices (Neighborhood.step simplify s).1.1 ⊆ vertices s.1.1 ∧
    (vertices (Neighborhood.step simplify s).1.1).length+(Neighborhood.step simplify s).1.2 ≤
      (vertices s.1.1).length+s.1.2 := by
  cases done : s.2 with
  | true => simp [Neighborhood.step,done]
  | false =>
    cases h : simplify s.1.1 with
    | none => simp [Neighborhood.step,done,h]
    | some p =>
      have result := simplify_result h
      have cost := result.charge
      simp only [Neighborhood.step,done,Bool.false_eq_true,ite_false,h]
      exact ⟨result.rows,result.names,by omega⟩

theorem run_resources (s : State) (i : Nat) :
    let after := (Neighborhood.step simplify)^[i] s
    after.1.1.length ≤ s.1.1.length+2*i ∧ vertices after.1.1 ⊆ vertices s.1.1 ∧
      (vertices after.1.1).length+after.1.2 ≤ (vertices s.1.1).length+s.1.2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only at ih ⊢
    rw [iterate_succ_apply']
    obtain ⟨rows,names,charge⟩ := step_resources ((Neighborhood.step simplify)^[i] s)
    exact ⟨by have earlier := ih.1; omega,fun _ h => ih.2.1 (names h),charge.trans ih.2.2⟩

private theorem step_active (s : State) (h : (Neighborhood.step simplify s).2 = false) :
    s.2 = false ∧ (vertices (Neighborhood.step simplify s).1.1).length < (vertices s.1.1).length := by
  cases done : s.2 with
  | true => simp [Neighborhood.step,done] at h
  | false =>
    cases result : simplify s.1.1 with
    | none => simp [Neighborhood.step,done,result] at h
    | some p => exact ⟨rfl,by simpa [Neighborhood.step,done,result] using (simplify_result result).smaller⟩

theorem active_bound (s : State) (i : Nat) (h : ((Neighborhood.step simplify)^[i] s).2 = false) :
    (vertices ((Neighborhood.step simplify)^[i] s).1.1).length + i ≤ (vertices s.1.1).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply'] at h ⊢
    obtain ⟨before,smaller⟩ := step_active _ h
    have bound := ih before
    omega

private theorem stopped (g : Edges) (i : Nat) :
    let s := (Neighborhood.step simplify)^[i] ((g,0),false)
    s.2 = true → simplify s.1.1 = none := by
  induction i with
  | zero => simp
  | succ i ih =>
    dsimp only
    rw [iterate_succ_apply']
    let before : State := (Neighborhood.step simplify)^[i] ((g,0),false)
    change (Neighborhood.step simplify before).2 = true → simplify (Neighborhood.step simplify before).1.1 = none
    cases finish : before.2 with
    | true => simpa [Neighborhood.step,finish] using ih finish
    | false => cases h : simplify before.1.1 <;> simp [Neighborhood.step,finish,h]

theorem close_stops (g : Edges) : simplify (close g).1 = none := by
  let i := (vertices g).length+1
  let last : State := (Neighborhood.step simplify)^[i] ((g,0),false)
  have done : last.2 = true := by
    cases answer : last.2
    · have bound := active_bound ((g,0),false) i answer
      change (vertices last.1.1).length+((vertices g).length+1) ≤ (vertices g).length at bound
      omega
    · rfl
  exact stopped g i done

theorem close_idempotent (g : Edges) : close (close g).1 = ((close g).1,0) := by
  let h := (close g).1
  have first : Neighborhood.step simplify ((h,0),false) = ((h,0),true) := by
    simp [Neighborhood.step,h,close_stops g]
  have frozen : Neighborhood.step simplify ((h,0),true) = ((h,0),true) := rfl
  change (Neighborhood.run simplify h) = (h,0)
  unfold Neighborhood.run
  rw [iterate_succ_apply,first,iterate_fixed frozen]

private def paidFits (p : Packet) (k : Nat) : Prop := p.2 ≤ k ∧ Fits (p.1,k-p.2)

private theorem step_budget (s : State) (k : Nat) :
    paidFits s.1 k ↔ paidFits (Neighborhood.step simplify s).1 k := by
  cases done : s.2 with
  | true => simp [Neighborhood.step,done]
  | false =>
    cases h : simplify s.1.1 with
    | none => simp [Neighborhood.step,done,h]
    | some p =>
      simp only [Neighborhood.step,done,Bool.false_eq_true,ite_false,h,paidFits,Fits]
      rw [(simplify_result h).exact (k-s.1.2)]
      have count : k-s.1.2-p.2 = k-(s.1.2+p.2) := by omega
      rw [count]
      constructor
      · rintro ⟨a,b,c⟩
        exact ⟨by omega,c⟩
      · rintro ⟨a,b⟩
        exact ⟨by omega,by omega,b⟩

theorem close_budget (g : Edges) (k : Nat) : Fits (g,k) ↔ paidFits (close g) k := by
  have passes (i : Nat) (s : State) :
      paidFits s.1 k ↔ paidFits ((Neighborhood.step simplify)^[i] s).1 k := by
    induction i generalizing s with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply]; exact (step_budget s k).trans (ih _)
  simpa [close,Neighborhood.run,paidFits] using passes ((vertices g).length+1) ((g,0),false)

def compact (q : Edges × Nat) : Option (Edges × Nat) :=
  applyPacket q (close q.1)

theorem compact_exact (q : Edges × Nat) :
    Fits q ↔ ∃ p,compact q = some p ∧ Fits p := by
  obtain ⟨g,k⟩ := q
  rw [close_budget g k]
  by_cases h : (close g).2 ≤ k <;> simp [compact,applyPacket,paidFits,h]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.TwoBoundary.Saturation
