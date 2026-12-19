import ResidualHornSharedProductFactoredTransversalTriangleForestSchedule

/-! Reuse one recovered forest order for the three choices of a removed group. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read)

set_option maxRecDepth 19500
set_option maxHeartbeats 5000000

def candidates (f : CNF Nat) : Scope := List.range (f.length+1)

def sourceSchedule (f : CNF Nat) (ns : Scope) : Option Plan :=
  schedule (groupEdges (graph f),ns)

def offerPivot (f : CNF Nat) (v : Nat) : Option (Nat × Plan) :=
  (sourceSchedule f (without (candidates f) v)).map (v,·)

def findPivot (f : CNF Nat) : Option (Nat × Plan) :=
  (candidates f).findSome? (offerPivot f)

def branches (f : CNF Nat) (v : Nat) (s : Plan) : Option Bool :=
  (decideSource f s (patch v 0 [])).bind fun a =>
    (decideSource f s (patch v 1 [])).bind fun b =>
      (decideSource f s (patch v 2 [])).map fun c => a || b || c

def solve (f : CNF Nat) : Option Bool :=
  (sourceSchedule f (candidates f)).elim
    ((findPivot f).bind fun (v,s) => branches f v s)
    (fun s => decideSource f s [])

private theorem has_result {f : CNF Nat} {s : Plan} (good : Valid ((f,graph f),s)) (ps : Pins) :
    ∃ b,decideSource f s ps = some b := by
  simp only [decideSource,decide,attempt,(check_exact _).mpr good,ite_true,Option.map_some]
  exact ⟨_,rfl⟩

private theorem found_pivot {f : CNF Nat} {v : Nat} {s : Plan}
    (hit : findPivot f = some (v,s)) :
    v < f.length+1 ∧ sourceSchedule f (without (candidates f) v) = some s := by
  obtain ⟨w,here,offered⟩ := List.exists_of_findSome?_eq_some hit
  cases hs : sourceSchedule f (without (candidates f) w) with
  | none => simp [offerPivot,hs] at offered
  | some plan =>
    have same : (w,plan) = (v,s) := by simpa [offerPivot,hs] using offered
    cases same
    exact ⟨List.mem_range.mp here,hs⟩

private theorem candidate_live {f : CNF Nat} {v u : Nat}
    (used : u ∈ without (candidates f) v) : u < f.length+1 :=
  List.mem_range.mp (mem_without.mp used).1

private theorem full_live {f : CNF Nat} {u : Nat}
    (used : u ∈ candidates f) : u < f.length+1 := List.mem_range.mp used

private theorem model_for_branch {f : CNF Nat} {v : Nat} {s : Plan} (live : v < f.length+1)
    (scope : ∀ i,i ∈ groups s ↔ i ∈ without (candidates f) v)
    (sat : SharedJoinHardness.Joint (encode f)) :
    ∃ j < 3, ∃ a,Agrees s a (read (patch v j [])) ∧ (encode f).1.eval a = true ∧ (board f).Holds a := by
  obtain ⟨a,ord,aff⟩ := sat
  obtain ⟨j,hj,select⟩ : ∃ j < 3,∀ w,w/3 = v → a w = read (patch v j []) w := by
    obtain ⟨j,hj,bits⟩ : ∃ j < 3, ∀ k < 3, a (slot v k) = (k == j) := by
      rcases exactly_one ord aff live with b | b | b
      · refine ⟨0,by decide,?_⟩
        simp only [Prod.mk.injEq] at b
        intro k hk
        have three : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases three with rfl | rfl | rfl <;> simp [b]
      · refine ⟨1,by decide,?_⟩
        simp only [Prod.mk.injEq] at b
        intro k hk
        have three : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases three with rfl | rfl | rfl <;> simp [b]
      · refine ⟨2,by decide,?_⟩
        simp only [Prod.mk.injEq] at b
        intro k hk
        have three : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases three with rfl | rfl | rfl <;> simp [b]
    refine ⟨j,hj,?_⟩
    intro w atPivot
    rw [patch_reads hj]
    let k := w % 3
    have hk : k < 3 := by dsimp [k]; omega
    have eq : w = slot v k := by dsimp [slot,k]; omega
    rw [eq,bits k hk]
    have same : (slot v k == slot v j) = (k == j) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,slot]
      omega
    have inside : ¬ Fans.outside (slot v k) v = true :=
      fun bad => (Fans.outside_exact ..).mp bad (Fans.slot_block v hk).symm
    rw [Projection.install,ite_eq_right inside]
    exact same.symm
  let model (w : Nat) := if w/3 < f.length+1 then a w else read (patch v j []) w
  have keeps (w : Nat) (small : w/3 < f.length+1) : model w = a w := ite_eq_left small
  refine ⟨j,hj,model,?_,?_,?_⟩
  · intro w off
    by_cases h : w/3 < f.length+1
    · have atPivot : w/3 = v := by
        by_contra different
        exact off ((scope _).mpr (mem_without.mpr ⟨List.mem_range.mpr h,different⟩))
      exact (keeps w h).trans (select w atPivot)
    · exact ite_eq_right h
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨⟨u,w⟩,linked,rfl⟩ := List.mem_map.mp used
    have shaped := graph_shaped f (u,w) linked
    have legal := (edge_exact ..).mp ((CNF.eval_eq_true_iff ..).mp ord _ (List.mem_map_of_mem linked))
    rw [edge_exact,keeps u shaped.2.1,keeps w shaped.2.2]
    exact legal
  · intro r used
    obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp used
    have small := List.mem_range.mp inRange
    have view (k : Nat) (hk : k < 3) : model (slot i k) = a (slot i k) :=
      keeps _ (by rwa [Fans.slot_block i hk])
    rw [row_exact,view 0 (by decide),view 1 (by decide),view 2 (by decide)]
    exact (row_exact ..).mp (aff (row i) used)

private theorem branch_results {f : CNF Nat} {v : Nat} {s : Plan} (good : Valid ((f,graph f),s)) :
    ∃ a b c,decideSource f s (patch v 0 []) = some a ∧ decideSource f s (patch v 1 []) = some b ∧
      decideSource f s (patch v 2 []) = some c ∧ branches f v s = some (a || b || c) := by
  obtain ⟨a,ha⟩ := has_result good (patch v 0 [])
  obtain ⟨b,hb⟩ := has_result good (patch v 1 [])
  obtain ⟨c,hc⟩ := has_result good (patch v 2 [])
  exact ⟨a,b,c,ha,hb,hc,by simp [branches,ha,hb,hc]⟩

theorem branches_exact {f : CNF Nat} {v : Nat} {s : Plan} {out : Bool} (live : v < f.length+1)
    (scheduled : sourceSchedule f (without (candidates f) v) = some s)
    (hit : branches f v s = some out) : out = true ↔ SharedJoinHardness.Joint (encode f) := by
  obtain ⟨good,scope⟩ := schedule_valid (f := f) (fun _ used => candidate_live used) scheduled
  obtain ⟨a,b,c,ha,hb,hc,result⟩ := branch_results (v := v) good
  have eq := Option.some.inj (hit.symm.trans result)
  rw [eq,Bool.or_eq_true_iff,Bool.or_eq_true_iff]
  constructor
  · have witness {j : Nat} {value : Bool} (answer : decideSource f s (patch v j []) = some value)
        (on : value = true) : SharedJoinHardness.Joint (encode f) := by
      obtain ⟨model,_,ord,aff⟩ := (decide_source_exact answer).mp on
      exact ⟨model,ord,aff⟩
    rintro ((on | on) | on)
    · exact witness ha on
    · exact witness hb on
    · exact witness hc on
  · intro h
    obtain ⟨j,small,model⟩ := model_for_branch live scope h
    have options : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases options with rfl | rfl | rfl
    · exact .inl (.inl ((decide_source_exact ha).mpr model))
    · exact .inl (.inr ((decide_source_exact hb).mpr model))
    · exact .inr ((decide_source_exact hc).mpr model)

theorem solve_exact {f : CNF Nat} {out : Bool} (hit : solve f = some out) :
    out = true ↔ SharedJoinHardness.Joint (encode f) := by
  cases first : sourceSchedule f (candidates f) with
  | none =>
    cases second : findPivot f with
    | none => simp [solve,first,second] at hit
    | some pick =>
      obtain ⟨v,s⟩ := pick
      obtain ⟨live,scheduled⟩ := found_pivot second
      exact branches_exact live scheduled (by simpa [solve,first,second] using hit)
  | some s =>
    have scope := (schedule_valid (f := f) (fun _ used => full_live used) first).2
    exact decide_complete_scope (fun i h => (scope _).mpr (List.mem_range.mpr h))
      (by simpa [solve,first] using hit)

theorem solve_cnf_exact {f : CNF Nat} {out : Bool} (width : ∀ c ∈ f,c.length = 3)
    (hit : solve f = some out) : out = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (encode_exact width)

theorem solve_scope (f : CNF Nat) :
    (solve f).isSome = true ↔
      (∃ s,Certifies (groupEdges (graph f)) (candidates f) s) ∨
      (∃ v < f.length+1,∃ s,Certifies (groupEdges (graph f)) (without (candidates f) v) s) := by
  have unique : (candidates f).Nodup := List.nodup_range
  cases first : sourceSchedule f (candidates f) with
  | some s =>
    obtain ⟨b,hb⟩ := has_result (schedule_valid (f := f) (fun _ used => full_live used) first).1 []
    exact ⟨fun _ => .inl ⟨s,schedule_sound first⟩,fun _ => by simp [solve,first,hb]⟩
  | none =>
    cases second : findPivot f with
    | some pick =>
      obtain ⟨v,s⟩ := pick
      obtain ⟨live,scheduled⟩ := found_pivot second
      have good := (schedule_valid (f := f) (fun _ used => candidate_live used) scheduled).1
      obtain ⟨a,b,c,_,_,_,hb⟩ := branch_results (v := v) good
      exact ⟨fun _ => .inr ⟨v,live,s,schedule_sound scheduled⟩,fun _ => by simp [solve,first,second,hb]⟩
    | none =>
      constructor
      · simp [solve,first,second]
      · intro h
        rcases h with h | ⟨v,live,h⟩
        · obtain ⟨s,found⟩ := schedule_complete unique h
          change sourceSchedule f (candidates f) = some s at found
          rw [first] at found
          contradiction
        · obtain ⟨s,found⟩ := schedule_complete (ns := without (candidates f) v) (unique.filter _) h
          change sourceSchedule f (without (candidates f) v) = some s at found
          have no : offerPivot f v = none := List.findSome?_eq_none_iff.mp second v (List.mem_range.mpr live)
          simp [offerPivot,found] at no

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest.Schedule
