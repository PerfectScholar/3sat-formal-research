import ResidualBinaryTorsoCenterSelectorCoverage

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso
open SeedOverlay.UnitConsequences (Feasible rejects rejects_exact)

abbrev Table := GuardImplicationTable.Oracle

def equalUnits (p : Pins) (b : Bool) : Clause Nat := [(p.1,b),(p.2,b)]

private theorem feasible_equal (f : CNF Nat) (p : Pins) (b : Bool) :
    Feasible f (equalUnits p b) ↔ admits (f,p) (b,b) := by
  constructor
  · rintro ⟨a,model,units⟩
    exact ⟨a,model,units _ List.mem_cons_self,units _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · rintro ⟨a,model,left,right⟩
    refine ⟨a,model,?_⟩
    intro l seen
    simp only [equalUnits,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact left
    · exact right

def excludesEqual (table : Table) (p : Pins) : Bool :=
  rejects (table,equalUnits p false) && rejects (table,equalUnits p true)

theorem excludes_equal_iff (f : CNF Nat) (p : Pins) :
    excludesEqual (GuardImplicationTable.build (binaryPart f)) p = true ↔
      ∀ a, (binaryPart f).eval a = true → a p.1 ≠ a p.2 := by
  simp only [excludesEqual,Bool.and_eq_true,rejects_exact (binary_width f),feasible_equal]
  constructor
  · rintro ⟨noFalse,noTrue⟩ a model same
    cases b : a p.1
    · exact noFalse ⟨a,model,b,same.symm.trans b⟩
    · exact noTrue ⟨a,model,b,same.symm.trans b⟩
  · intro opposite
    constructor <;> rintro ⟨a,model,left,right⟩ <;> exact opposite a model (left.trans right.symm)

theorem excludes_equal_sound {f : CNF Nat} {p : Pins}
    (h : excludesEqual (GuardImplicationTable.build (binaryPart f)) p = true)
    (a : Nat → Bool) (model : f.eval a = true) : a p.1 ≠ a p.2 := by
  refine (excludes_equal_iff f p).mp h a ((CNF.eval_eq_true_iff ..).mpr ?_)
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1

theorem absent_pins_hide_opposition {f : CNF Nat} {p : Pins}
    (live : (binaryPart f).Satisfiable)
    (left : p.1 ∉ (binaryPart f).vars) (right : p.2 ∉ (binaryPart f).vars) :
    excludesEqual (GuardImplicationTable.build (binaryPart f)) p = false := by
  obtain ⟨a,model⟩ := live
  let b (v : Nat) := if v = p.1 ∨ v = p.2 then false else a v
  have agreement (v : Nat) (hv : v ∈ (binaryPart f).vars) : b v = a v := by
    have x : v ≠ p.1 := fun e => left (e ▸ hv)
    have y : v ≠ p.2 := fun e => right (e ▸ hv)
    simp [b,x,y]
  have good := (CNF.eval_congr agreement).trans model
  exact Bool.eq_false_iff.mpr fun h => (excludes_equal_iff f p).mp h b good (by simp [b])

def shortRow (p : Pins) (r : Clause Nat) : Bool :=
  if CenterContraction.touches p r then
    CenterContraction.dropped p r || decide ((remainder p r).length ≤ 1)
  else decide (r.length ≤ 2)

def allShort (q : Query) : Bool := q.1.all (shortRow q.2)

theorem all_short_iff (q : Query) : allShort q = true ↔ ∀ r ∈ compile q,r.length ≤ 2 := by
  rw [compile_binary_iff,allShort,List.all_eq_true]
  have row (r : Clause Nat) : shortRow q.2 r = true ↔
      (if CenterContraction.touches q.2 r then
        CenterContraction.dropped q.2 r = true ∨ (remainder q.2 r).length ≤ 1 else r.length ≤ 2) := by
    cases on : CenterContraction.touches q.2 r <;> simp [shortRow,on,Bool.or_eq_true]
  exact forall_congr' fun r => imp_congr_right fun _ => row r

abbrev Prepared := CNF Nat × Table

def eligibleOn (d : Prepared) (p : Pins) : Bool :=
  (p.1 != p.2) && excludesEqual d.2 p && allShort (d.1,p)

def prepare (f : CNF Nat) : Prepared := (f,GuardImplicationTable.build (binaryPart f))

def scan (d : Prepared) : Option Pins := (candidates d.1).find? (eligibleOn d)

def binarySelect (f : CNF Nat) : Option Pins := scan (prepare f)

def Eligible (f : CNF Nat) (p : Pins) : Prop :=
  (p.1 ≠ p.2 ∧ ∀ a, (binaryPart f).eval a = true → a p.1 ≠ a p.2) ∧ ∀ r ∈ compile (f,p),r.length ≤ 2

theorem eligible_on_iff (f : CNF Nat) (p : Pins) : eligibleOn (prepare f) p = true ↔ Eligible f p := by
  simp [eligibleOn,prepare,Eligible,Bool.and_eq_true,excludes_equal_iff,all_short_iff]

theorem binary_selected {f : CNF Nat} {p : Pins} (h : binarySelect f = some p) :
    p ∈ candidates f ∧ Eligible f p := by
  change (candidates f).find? (eligibleOn (prepare f)) = some p at h
  exact ⟨List.mem_of_find?_eq_some h,(eligible_on_iff f p).mp (List.find?_some h)⟩

theorem binary_select_none (f : CNF Nat) : binarySelect f = none ↔ ∀ p ∈ candidates f,¬ Eligible f p := by
  change (candidates f).find? (eligibleOn (prepare f)) = none ↔ _
  rw [List.find?_eq_none]
  exact forall_congr' fun p => imp_congr_right fun _ => not_congr (eligible_on_iff f p)

def select (f : CNF Nat) : Option Pins := (binarySelect f).orElse (fun _ => CenterSelector.select f)

def solve (f : CNF Nat) : Option Bool := (select f).bind fun p => Articulation.Contraction.Sweep.solve (compile (f,p))

theorem selected_exact {f : CNF Nat} {p : Pins} (h : select f = some p) :
    (compile (f,p)).Satisfiable ↔ f.Satisfiable := by
  cases branch : binarySelect f with
  | none =>
    have old : (candidates f).find? (fun r => CenterSelector.eligible (f,r)) = some p :=
      by simpa [select,branch,CenterSelector.select] using h
    have yes := List.find?_some old
    have spec := (CenterSelector.eligible_exact (f,p)).mp yes
    exact compile_guarded (f,p) spec.1 spec.2
  | some r =>
    have same : r = p := by simpa [select,branch] using h
    subst r
    have spec := (binary_selected branch).2
    have cert := (excludes_equal_iff f p).mpr spec.1.2
    exact compile_if_opposite (f,p) spec.1.1 (excludes_equal_sound cert)

theorem solve_exact {f : CNF Nat} {b : Bool} (h : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases chosen : select f with
  | none => simp [solve,chosen] at h
  | some p =>
    have result : Articulation.Contraction.Sweep.solve (compile (f,p)) = some b := by simpa [solve,chosen] using h
    exact (Articulation.Contraction.Sweep.solve_exact result).trans (selected_exact chosen)

theorem binary_decides {f : CNF Nat} {p : Pins} (h : binarySelect f = some p) :
    solve f = some (TwoSAT.solve (compile (f,p))) := by
  simpa only [solve,select,h,Option.orElse_some,Option.bind_some] using
    sweep_solves_binary (compile (f,p)) (binary_selected h).2.2

theorem solve_of_eligible {f : CNF Nat} {p : Pins} (seen : p ∈ candidates f) (ok : Eligible f p) :
    ∃ b,solve f = some b := by
  cases h : binarySelect f with
  | none => exact (((binary_select_none f).mp h p seen) ok).elim
  | some r => exact ⟨_,binary_decides h⟩

theorem solve_retains {f : CNF Nat} {b : Bool} (h : CenterSelector.solve f = some b) : solve f = some b := by
  cases branch : binarySelect f with
  | none => simpa only [solve,select,branch,Option.orElse_none,CenterSelector.solve] using h
  | some p =>
    have result := binary_decides branch
    have same := Bool.eq_iff_iff.mpr ((solve_exact result).trans (CenterSelector.solve_exact h).symm)
    exact result.trans (congrArg some same)

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard
