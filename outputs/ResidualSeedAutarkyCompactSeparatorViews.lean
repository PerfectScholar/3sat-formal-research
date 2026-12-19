import ResidualSeedAutarkyCompactSeparatorProjection

namespace CanonicalResidual.SeedAutarky.Compact.SeparatorProjection

open Cslib.Logic.PL
open TwoTerminal (Names localRows mem_local)
open CanonicalResidual.BinaryTorsoPath.Articulation (Query regions guard region_excludes)
open Paired.RegionalProjection (Bank buildBank live)
open GuardedRegions (collectAll collected)

set_option maxRecDepth 26500
set_option maxHeartbeats 8100000

abbrev Arm := Names × CNF Nat
abbrev Panel := Names × List Bank
abbrev Layout := Nat × (CNF Nat × List Arm)
abbrev Side := Bool × List Panel
abbrev Route := Nat × Side × Side

def layout (q : Query) : Layout :=
  (q.2,(guard q,(regions q).map fun s => (s,localRows q.1 s)))

def panel (root : Nat) (b : Bool) (a : Arm) : Option Panel :=
  (leaf (a.2.restrict root b)).map fun qs => (a.1,qs.map buildBank)

def tests (p : Panel) (v : Nat) : Bool := p.2.any fun bank => live bank v

def read (p : Panel) (v : Nat) : Bool := if p.1.contains v then tests p v else true

def branch (l : Layout) (b : Bool) : Option Side :=
  if l.2.1.eval (fun _ => b) then
    (collectAll (l.2.2.map (panel l.1 b))).map fun ps => (ps.all (tests · l.1),ps)
  else some (false,[])

def both (l : Layout) : Option Route :=
  if 2 ≤ l.2.2.length then
    (branch l false).bind fun lo => (branch l true).map fun hi => (l.1,lo,hi)
  else none

def attempt (f : CNF Nat) : Option Route :=
  f.distinctVars.findSome? fun v => both (layout (f,v))

def reachSide (root : Nat) (b : Bool) (side : Side) (v : Nat) : Bool :=
  side.1 && (if v == root then b else side.2.all (read · v))

def reach (r : Route) (v : Nat) : Bool :=
  reachSide r.1 false r.2.1 v || reachSide r.1 true r.2.2 v

private theorem arm_panel {q : Query} {s : Names} {b : Bool} {p : Panel}
    (got : panel q.2 b (s,localRows q.1 s) = some p) :
    p.1 = s ∧
    (tests p q.2 = true ↔ ∃ a : Nat → Bool,Fits (localRows q.1 s,q.2) b a) ∧
    ∀ v : Nat, v ≠ q.2 →
      (tests p v = true ↔ ∃ a : Nat → Bool,Fits (localRows q.1 s,q.2) b a ∧ a v = true) := by
  obtain ⟨qs,chosen,rfl⟩ := Option.map_eq_some_iff.mp got
  exact ⟨rfl,(leaf_exact chosen _).trans (restrict_feasible_iff ..),
    fun _ off => (leaf_exact chosen _).trans (restrict_live_iff b off)⟩

private theorem double_test {q : Query} {s : Names} {b : Bool} {p : Panel}
    (got : panel q.2 b (s,localRows q.1 s) = some p) (hs : s ∈ regions q) (v : Nat) :
    (tests p q.2 = true ∧ read p v = true) ↔
      ∃ a : Nat → Bool,Fits (localRows q.1 s,q.2) b a ∧ (v ∈ s → a v = true) := by
  obtain ⟨name,sat,activation⟩ := arm_panel got
  by_cases here : v ∈ s
  · have checks : p.1.contains v = true := by rw [name]; exact List.contains_iff_mem.mpr here
    have exact := activation v (fun h => region_excludes hs (h ▸ here))
    simp only [read,checks,ite_true]
    constructor
    · rintro ⟨_,yes⟩
      obtain ⟨a,model,on⟩ := exact.mp yes
      exact ⟨a,model,fun _ => on⟩
    · rintro ⟨a,yes,on⟩
      exact ⟨sat.mpr ⟨a,yes⟩,exact.mpr ⟨a,yes,on here⟩⟩
  · have checks : ¬ p.1.contains v = true := by
      rw [name]
      exact fun yes => here (List.contains_iff_mem.mp yes)
    simpa only [read,ite_eq_right checks,and_true] using
      (sat.trans (exists_congr fun a => by simp [here]) :
        tests p q.2 = true ↔ ∃ a : Nat → Bool,Fits (localRows q.1 s,q.2) b a ∧ (v ∈ s → a v = true))

theorem branch_exact {q : Query} {b : Bool} {answer : Side}
    (ready : branch (layout q) b = some answer) (v : Nat) :
    reachSide q.2 b answer v = true ↔ ∃ a : Nat → Bool,Fits q b a ∧ a v = true := by
  have desired :
      (∃ a : Nat → Bool,Fits q b a ∧ a v = true) ↔
      (guard q).eval (fun _ => b) = true ∧ (v = q.2 → b = true) ∧
      ∀ s ∈ regions q,∃ a : Nat → Bool,Fits (localRows q.1 s,q.2) b a ∧ (v ∈ s → a v = true) := by
    simpa only [List.mem_singleton,forall_eq,eq_comm (a := q.2) (b := v)] using
      (observed_iff q b [v] (fun _ => true))
  rw [desired]
  unfold branch at ready
  by_cases guardOK : (guard q).eval (fun _ => b) = true
  · have trial :
        (collectAll (((regions q).map fun s => (s,localRows q.1 s)).map (panel q.2 b))).map
          (fun ps => (ps.all (tests · q.2),ps)) = some answer := by
      simpa only [layout,guardOK,ite_true] using ready
    obtain ⟨ps,installed,rfl⟩ := Option.map_eq_some_iff.mp trial
    have rows p : p ∈ ps ↔ ∃ s ∈ regions q,panel q.2 b (s,localRows q.1 s) = some p := by
      rw [(collected installed).2 p,List.map_map]
      simp [List.mem_map,eq_comm]
    have all (s : Names) (hs : s ∈ regions q) : ∃ p ∈ ps,panel q.2 b (s,localRows q.1 s) = some p := by
      have readyEntry := (collected installed).1 _
        (List.mem_map_of_mem (List.mem_map_of_mem hs))
      cases selected : panel q.2 b (s,localRows q.1 s) with
      | none => simp [selected] at readyEntry
      | some p => exact ⟨p,(rows p).mpr ⟨s,hs,selected⟩,rfl⟩
    have matchBit : (if v == q.2 then b else ps.all (read · v)) = true ↔
        (v = q.2 → b = true) ∧ ∀ p ∈ ps,read p v = true := by
      by_cases on : v = q.2
      · subst v
        have readRoot : ∀ p ∈ ps,read p q.2 = true := by
          intro p hp
          obtain ⟨s,hs,got⟩ := (rows p).mp hp
          have off := region_excludes hs
          simp [read,(arm_panel got).1,off]
        constructor
        · intro accepted
          exact ⟨fun _ => by simpa only [beq_self_eq_true,ite_true] using accepted,readRoot⟩
        · intro ⟨rootYes,_⟩
          simpa only [beq_self_eq_true,ite_true] using rootYes rfl
      · simp [beq_eq_false_iff_ne.mpr on,on,List.all_eq_true]
    simp only [reachSide,Bool.and_eq_true,List.all_eq_true,guardOK,true_and]
    rw [matchBit]
    constructor
    · rintro ⟨feasible,correct,queries⟩
      refine ⟨correct,?_⟩
      intro s hs
      obtain ⟨p,hp,got⟩ := all s hs
      exact (double_test got hs v).mp ⟨feasible p hp,queries p hp⟩
    · rintro ⟨correct,models⟩
      have accepted (p : Panel) (hp : p ∈ ps) : tests p q.2 = true ∧ read p v = true := by
        obtain ⟨s,hs,got⟩ := (rows p).mp hp
        exact (double_test got hs v).mpr (models s hs)
      exact ⟨fun p hp => (accepted p hp).1,correct,fun p hp => (accepted p hp).2⟩
  · have blocked : (some (false,[]) : Option Side) = some answer := by
      simpa only [layout,guardOK,Bool.false_eq_true,ite_false] using ready
    cases blocked
    simp [reachSide,guardOK]

theorem branch_size {q : Query} {b : Bool} {side : Side} (ready : branch (layout q) b = some side) :
    (side.2.map fun p => p.2.length).sum ≤ 2 * (regions q).length := by
  unfold branch at ready
  by_cases guardOK : (guard q).eval (fun _ => b) = true
  · have trial :
        (collectAll (((regions q).map fun s => (s,localRows q.1 s)).map (panel q.2 b))).map
          (fun ps => (ps.all (tests · q.2),ps)) = some side := by
      simpa only [layout,guardOK,ite_true] using ready
    obtain ⟨ps,installed,rfl⟩ := Option.map_eq_some_iff.mp trial
    have each (p : Panel) (hp : p ∈ ps) : p.2.length ≤ 2 := by
      have present := ((collected installed).2 p).mp hp
      obtain ⟨arm,_,chosen⟩ := List.mem_map.mp present
      obtain ⟨qs,leafHit,rfl⟩ := Option.map_eq_some_iff.mp chosen
      simpa only [List.length_map] using leaf_size leafHit
    have total := List.sum_le_sum (f := fun p : Panel => p.2.length) (g := fun _ => 2) each
    rw [List.map_const',List.sum_replicate,Nat.nsmul_eq_mul,Nat.mul_comm _ 2] at total
    have num : ps.length ≤ (regions q).length := by
      unfold collectAll at installed
      split at installed
      · cases installed
        simpa only [List.length_map] using (List.length_filterMap_le _ _ :
          ((((regions q).map fun s => (s,localRows q.1 s)).map (panel q.2 b)).filterMap id).length ≤
           (((regions q).map fun s => (s,localRows q.1 s)).map (panel q.2 b)).length)
      · contradiction
    exact total.trans (Nat.mul_le_mul_left 2 num)
  · have blocked : (some (false,[]) : Option Side) = some side := by
      simpa only [layout,guardOK,Bool.false_eq_true,ite_false] using ready
    cases blocked
    simp

theorem attempt_exact {f : CNF Nat} {r : Route} (ready : attempt f = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true := by
  obtain ⟨root,_,chosen⟩ := List.exists_of_findSome?_eq_some ready
  unfold both at chosen
  split at chosen
  · obtain ⟨lo,first,second⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨hi,last,rfl⟩ := Option.map_eq_some_iff.mp second
    simp only [reach,Bool.or_eq_true]
    change (reachSide root false lo v = true ∨ reachSide root true hi v = true) ↔ _
    rw [branch_exact first,branch_exact last]
    constructor
    · rintro (⟨a,⟨ok,_⟩,on⟩ | ⟨a,⟨ok,_⟩,on⟩)
      · exact ⟨a,ok,on⟩
      · exact ⟨a,ok,on⟩
    · rintro ⟨a,ok,on⟩
      cases h : a root
      · exact Or.inl ⟨a,⟨ok,h⟩,on⟩
      · exact Or.inr ⟨a,⟨ok,h⟩,on⟩
  · contradiction

#print axioms branch_exact
#print axioms branch_size
#print axioms attempt_exact

end CanonicalResidual.SeedAutarky.Compact.SeparatorProjection
