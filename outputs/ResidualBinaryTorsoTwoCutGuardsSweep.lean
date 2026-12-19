import ResidualBinaryTorsoTwoCutGuardsHard

namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

open Cslib.Logic.PL
open TwoTerminal (outsideRows mem_outside)

private theorem boundary_short {v : Nat} {a b : Bool} {r : Clause Nat} (hit : r ∈ boundaryRows v a b) :
    r.length ≤ 1 := by
  cases a <;> cases b <;> simp [boundaryRows] at hit <;> simp [hit]

theorem step_keeps_wide_row (f : CNF Nat) {r : Clause Nat} (wide : 1 < r.length) :
    r ∈ step f ↔ r ∈ f ∧ ∀ l ∈ r, l.1 ∈ (step f).vars := by
  have used {g : CNF Nat} (hr : r ∈ g) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ g.vars :=
    CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
  constructor
  · intro hr
    refine ⟨?_,fun _ hl => used hr hl⟩
    cases h : pick f with
    | none => rwa [step_fixed h] at hr
    | some b =>
      rw [step_of_pick h,contract,replace] at hr
      rcases List.mem_append.mp hr with boundary | old
      · exact (not_le_of_gt wide (boundary_short boundary)).elim
      · exact (mem_outside.mp old).1
  · rintro ⟨hr,live⟩
    cases h : pick f with
    | none => simpa only [step_fixed h] using hr
    | some b =>
      have kept : ∀ l ∈ r, l.1 ∉ removed (selected (f,b.1)) := by
        intro l hl gone
        exact contract_absent gone (by simpa only [step_of_pick h] using live l hl)
      rw [step_of_pick h,contract,replace]
      exact List.mem_append_right _ (mem_outside.mpr ⟨hr,kept⟩)

theorem run_keeps_wide_row (f : CNF Nat) {r : Clause Nat} (wide : 1 < r.length) :
    r ∈ run f ↔ r ∈ f ∧ ∀ l ∈ r, l.1 ∈ (run f).vars := by
  have iter (n : Nat) : r ∈ step^[n] f ↔ r ∈ f ∧ ∀ l ∈ r, l.1 ∈ (step^[n] f).vars := by
    induction n with
    | zero => exact ⟨fun h => ⟨h,fun l hl => CNF.mem_vars.mpr ⟨r,h,l.2,hl⟩⟩,And.left⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',step_keeps_wide_row _ wide,ih]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun l hl => step_vars _ (h.2 l hl)⟩,h.2⟩⟩
  rw [run_projection]
  exact iter _

theorem run_admits_at_survivors (q : TwoCut.Query) (b : TwoCut.Bits)
    (left : q.2.1 ∈ (run q.1).vars) (right : q.2.2 ∈ (run q.1).vars) :
    TwoCut.admits (run q.1,q.2) b ↔ TwoCut.admits q b := by
  constructor
  · rintro ⟨a,good,x,y⟩
    obtain ⟨u,same,old⟩ := (run_exact q.1 a).mp good
    exact ⟨u,old,(same _ left).trans x,(same _ right).trans y⟩
  · rintro ⟨a,old,x,y⟩
    exact ⟨a,(run_exact q.1 a).mpr ⟨a,fun _ _ => rfl,old⟩,x,y⟩

private theorem direct_none_means_no_port {f : CNF Nat} (openCase : direct f = none) : Articulation.attempt f = none := by
  cases h : Cycle.MixedCover.solve f with
  | none => simpa only [direct,h,Option.orElse_none] using openCase
  | some x => simp [direct,h] at openCase

private theorem one_part_reply (f : CNF Nat) (v : Nat) {s : List Nat}
    (part : Articulation.regions (f,v) = [s]) {lo hi : Bool}
    (answers : Articulation.localProfile (TwoTerminal.localRows f s,v) = (some lo,some hi)) :
    ∃ a, Articulation.tryPort (f,v) = some a := by
  unfold Articulation.tryPort Articulation.inspect Articulation.finish
  simp only [Articulation.prepare,Articulation.arms,part,List.map_cons,List.map_nil,answers,Articulation.checkBit]
  cases (Articulation.guard (f,v)).eval (fun _ => false) <;>
    cases (Articulation.guard (f,v)).eval (fun _ => true) <;>
    cases lo <;> cases hi <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩

theorem run_eq_of_open_single_parts {f : CNF Nat} (openCase : direct f = none)
    (one : ∀ v ∈ f.distinctVars, (Articulation.regions (f,v)).length ≤ 1) : run f = f := by
  have fixed : pick f = none := (pick_none_iff f).mpr (by
    intro v live
    cases offered : selected (f,v) with
    | nil => rfl
    | cons entry rest =>
      have existsEntry : entry ∈ selected (f,v) := offered.symm ▸ List.mem_cons_self
      obtain ⟨s,used,hit⟩ := List.mem_filterMap.mp existsEntry
      have part : Articulation.regions (f,v) = [s] := by
        cases ps : Articulation.regions (f,v) with
        | nil => rw [ps] at used; exact (List.not_mem_nil used).elim
        | cons a rest =>
          have small := one v live
          rw [ps,List.length_cons] at small
          have nil : rest = [] := List.length_eq_zero_iff.mp (by omega)
          rw [ps,nil] at used
          rw [nil]
          exact congrArg (fun k => [k]) (List.mem_singleton.mp used).symm
      cases both : Articulation.localProfile (TwoTerminal.localRows f s,v) with
      | mk lo hi =>
        rcases lo with _ | lo <;> rcases hi with _ | hi
        all_goals simp [both,Contraction.pack] at hit
        obtain ⟨a,found⟩ := one_part_reply f v part both
        have absent := List.findSome?_eq_none_iff.mp (direct_none_means_no_port openCase) v live
        rw [absent] at found
        contradiction)
  rw [run_projection,Function.iterate_fixed (step_fixed fixed)]

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.Guards

open Cslib.Logic.PL
open Articulation.Contraction.Sweep (run run_keeps_wide_row)

theorem screen_survives (q : Query) (different : Bool) :
    screen q.2 different ⊆ run (attach q different).1 ↔
      q.2.1 ∈ (run (attach q different).1).vars ∧ q.2.2 ∈ (run (attach q different).1).vars := by
  constructor
  · intro kept
    have hr : [(q.2.1,true),(q.2.2,different)] ∈ run (attach q different).1 :=
      kept List.mem_cons_self
    exact ⟨CNF.mem_vars.mpr ⟨_,hr,true,by simp⟩,CNF.mem_vars.mpr ⟨_,hr,different,by simp⟩⟩
  · rintro ⟨left,right⟩ r hr
    have wide : 1 < r.length := by
      simp only [screen,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> change 1 < 2 <;> decide
    apply (run_keeps_wide_row (attach q different).1 wide).mpr
    refine ⟨List.mem_append_right _ hr,?_⟩
    intro l hl
    rcases screen_scope hr hl with same | same
    · exact same.symm ▸ left
    · exact same.symm ▸ right

end CanonicalResidual.BinaryTorsoPath.TwoCut.Guards

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
local notation "sweepRun" => CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep.run

theorem P_eq_NP_of_guarded_fixed_solver (answer : CNF Nat → Bool)
    (cost : ComputableInPolyTime answer encCNF encBool)
    (correct : ∀ p, Admissible p →
      (answer (sweepRun (guarded p true)) = true ↔ (sweepRun (guarded p true)).Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_guarded_solver (answer ∘ sweepRun)
    (cost.comp CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep.run_poly) _ enc
  intro p hp
  exact (correct p hp).trans (CanonicalResidual.BinaryTorsoPath.Articulation.Contraction.Sweep.run_sat (guarded p true))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
