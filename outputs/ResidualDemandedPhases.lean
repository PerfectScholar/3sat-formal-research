import ResidualTwoTerminalEntry

/-! A context refutation can discharge a boundary phase before any interior query. -/
namespace CanonicalResidual.DemandedPhases

open Cslib.Logic.PL

abbrev Input := CNF Nat × TwoTerminal.Region
abbrev Phase := Bool × Bool

def fix (f : CNF Nat) (border : TwoTerminal.Ends) (bits : Phase) : CNF Nat :=
  (f.restrict border.1 bits.1).restrict border.2 bits.2

def outerPhase (p : Input) (bits : Phase) : CNF Nat :=
  fix (TwoTerminal.outsideRows p.1 p.2.2) p.2.1 bits

def innerPhase (p : Input) (bits : Phase) : CNF Nat :=
  TwoTerminal.specification p.1 p.2.1 p.2.2 bits.1 bits.2

theorem fix_sat_iff {f : CNF Nat} {border : TwoTerminal.Ends} (different : border.1 ≠ border.2)
    (bits : Phase) : (fix f border bits).Satisfiable ↔
      ∃ a : Nat → Bool, a border.1 = bits.1 ∧ a border.2 = bits.2 ∧ f.eval a = true := by
  constructor
  · rintro ⟨w,model⟩
    unfold fix at model
    rw [CNF.eval_restrict,CNF.eval_restrict] at model
    exact ⟨Function.update (Function.update w border.2 bits.2) border.1 bits.1,
      by simp,by simp [Function.update_of_ne different.symm],model⟩
  · rintro ⟨a,left,right,model⟩
    refine ⟨a,?_⟩
    unfold fix
    rw [CNF.eval_restrict,CNF.eval_restrict]
    simpa only [← left,← right,Function.update_eq_self] using model

theorem fixed_sat_iff_sides {p : Input} {k : Nat} (valid : TwoTerminal.Allowed p.1 k p.2.1 p.2.2)
    (bits : Phase) : (fix p.1 p.2.1 bits).Satisfiable ↔ (outerPhase p bits).Satisfiable ∧ (innerPhase p bits).Satisfiable := by
  rw [fix_sat_iff valid.1]
  constructor
  · rintro ⟨a,left,right,model⟩
    have reduced := (TwoTerminal.reduceAt_exact valid a).mpr ⟨a,fun _ _ => rfl,model⟩
    rw [TwoTerminal.reduceAt,CNF.eval_append,Bool.and_eq_true] at reduced
    refine ⟨(fix_sat_iff valid.1 bits).mpr ⟨a,left,right,reduced.1⟩,?_⟩
    have good := (TwoTerminal.summary_eval k p.1 p.2.1 p.2.2 a).mp reduced.2
    rw [left,right] at good
    exact (TwoTerminal.scan_false_iff_sat (TwoTerminal.specification_small valid bits.1 bits.2)).mp good
  · rintro ⟨out,inside⟩
    obtain ⟨a,left,right,model⟩ := (fix_sat_iff valid.1 bits).mp out
    have scan := (TwoTerminal.scan_false_iff_sat (TwoTerminal.specification_small valid bits.1 bits.2)).mpr inside
    have summary := (TwoTerminal.summary_eval k p.1 p.2.1 p.2.2 a).mpr (by simpa only [left,right] using scan)
    have reduced : (TwoTerminal.reduceAt k p.1 p.2.1 p.2.2).eval a = true := by
      rw [TwoTerminal.reduceAt,CNF.eval_append,Bool.and_eq_true]
      exact ⟨model,summary⟩
    obtain ⟨b,agrees,satisfies⟩ := (TwoTerminal.reduceAt_exact valid a).mp reduced
    exact ⟨b,(agrees _ valid.2.1).trans left,(agrees _ valid.2.2.1).trans right,satisfies⟩

theorem sat_iff_phase {p : Input} {k : Nat} (valid : TwoTerminal.Allowed p.1 k p.2.1 p.2.2) :
    p.1.Satisfiable ↔ ∃ bits ∈ TwoTerminal.bits, (fix p.1 p.2.1 bits).Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,TwoTerminal.bits_complete _ _,(fix_sat_iff valid.1 _).mpr ⟨a,rfl,rfl,h⟩⟩
  · rintro ⟨bits,_,h⟩
    obtain ⟨a,_,_,model⟩ := (fix_sat_iff valid.1 bits).mp h
    exact ⟨a,model⟩

def finishUnits (f : CNF Nat) : Option Bool :=
  let simplified := f.unitPropagate
  if simplified.contains [] then some false else TwoTerminal.finishBinary simplified

theorem finishUnits_sound {f : CNF Nat} {result : Bool} (answer : finishUnits f = some result) :
    result = true ↔ f.Satisfiable := by
  by_cases no : [] ∈ f.unitPropagate
  · have bit : result = false := by simpa [finishUnits,no,eq_comm] using answer
    have bad : ¬ f.Satisfiable := by
      intro yes
      obtain ⟨a,model⟩ := (CNF.satisfiable_unitPropagate_iff f).mpr yes
      have empty := (CNF.eval_eq_true_iff ..).mp model [] no
      simp at empty
    simp [bit,bad]
  · have hit : TwoTerminal.finishBinary f.unitPropagate = some result := by simpa [finishUnits,no] using answer
    exact (TwoTerminal.finishBinary_sound hit).trans (CNF.satisfiable_unitPropagate_iff f)

def phaseAnswer (p : Input) (bits : Phase) : Option Bool :=
  match finishUnits (outerPhase p bits) with
  | some false => some false
  | some true => finishUnits (innerPhase p bits)
  | none => if finishUnits (innerPhase p bits) == some false then some false else none

theorem reject_outside_skips_inside {p : Input} {bits : Phase}
    (outside : finishUnits (outerPhase p bits) = some false) : phaseAnswer p bits = some false := by
  simp [phaseAnswer,outside]

theorem phaseAnswer_sound {p : Input} {bits : Phase} {result : Bool} {k : Nat}
    (valid : TwoTerminal.Allowed p.1 k p.2.1 p.2.2) (answer : phaseAnswer p bits = some result) :
    result = true ↔ (fix p.1 p.2.1 bits).Satisfiable := by
  rw [fixed_sat_iff_sides valid]
  cases outer : finishUnits (outerPhase p bits) with
  | none =>
    by_cases internal : finishUnits (innerPhase p bits) = some false
    · have bit : result = false := by simpa [phaseAnswer,outer,internal,eq_comm] using answer
      have bad : ¬ (innerPhase p bits).Satisfiable := by
        simpa using (finishUnits_sound internal).not
      simp [bit,bad]
    · simp [phaseAnswer,outer,internal] at answer
  | some status =>
    cases status
    · have bit : result = false := by simpa [phaseAnswer,outer,eq_comm] using answer
      have bad : ¬ (outerPhase p bits).Satisfiable := by
        simpa using (finishUnits_sound outer).not
      simp [bit,bad]
    · have hit : finishUnits (innerPhase p bits) = some result := by simpa [phaseAnswer,outer] using answer
      have good : (outerPhase p bits).Satisfiable := (finishUnits_sound outer).mp rfl
      simpa only [good,true_and] using finishUnits_sound hit

def demanded (p : Input) : List Phase :=
  TwoTerminal.bits.filter fun bits => finishUnits (outerPhase p bits) != some false

theorem demanded_count (p : Input) : (demanded p).length ≤ 4 := List.length_filter_le ..

def resolve (results : List (Option Bool)) : Option Bool :=
  if results.contains (some true) then some true else
    if results.all (· == some false) then some false else none

def solve (p : Input) : Option Bool :=
  if TwoTerminal.checkLayout true p.1 p.2 then resolve (TwoTerminal.bits.map (phaseAnswer p)) else none

theorem solve_sound {p : Input} {result : Bool} (answer : solve p = some result) :
    result = true ↔ p.1.Satisfiable := by
  by_cases layout : TwoTerminal.checkLayout true p.1 p.2 = true
  · have valid := (TwoTerminal.checkLayout_iff p.1 p.2).mp layout
    have hit : resolve (TwoTerminal.bits.map (phaseAnswer p)) = some result := by simpa [solve,layout] using answer
    by_cases yes : some true ∈ TwoTerminal.bits.map (phaseAnswer p)
    · have bit : result = true := by simpa [resolve,yes,eq_comm] using hit
      obtain ⟨bits,listed,phase⟩ := List.mem_map.mp yes
      have sat := (sat_iff_phase valid).mpr ⟨bits,listed,(phaseAnswer_sound valid phase).mp rfl⟩
      simp [bit,sat]
    · let results := TwoTerminal.bits.map (phaseAnswer p)
      change resolve results = some result at hit
      have absent : results.contains (some true) = false :=
        Bool.eq_false_iff.mpr (fun positive => yes (List.contains_iff_mem.mp positive))
      have all : results.all (· == some false) = true := by
        by_contra missing
        have negative := Bool.eq_false_iff.mpr missing
        have impossible : (none : Option Bool) = some result := by
          simpa only [resolve,absent,negative,Bool.false_eq_true,ite_false] using hit
        cases impossible
      have no (bits : Phase) (listed : bits ∈ TwoTerminal.bits) : phaseAnswer p bits = some false :=
        beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem listed))
      have bit : result = false := by
        have eq : some false = some result := by
          simpa only [resolve,absent,all,Bool.false_eq_true,ite_false,ite_true] using hit
        exact (Option.some.inj eq).symm
      have bad : ¬ p.1.Satisfiable := by
        intro sat
        obtain ⟨bits,listed,works⟩ := (sat_iff_phase valid).mp sat
        exact Bool.noConfusion ((phaseAnswer_sound valid (no bits listed)).mpr works)
      simp [bit,bad]
  · simp [solve,layout] at answer

theorem finishUnits_answers_binary {f : CNF Nat}
    (small : ∀ r ∈ f.unitPropagate, r.length ≤ 2) : ∃ result, finishUnits f = some result := by
  have ready : f.unitPropagate.all (fun r => decide (r.length ≤ 2)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (small r hr)
  unfold finishUnits
  by_cases empty : ([] : Clause Nat) ∈ f.unitPropagate
  · exact ⟨false,by simp [empty]⟩
  · refine ⟨Cslib.Complexity.TwoSAT.solve f.unitPropagate,?_⟩
    simp only [List.contains_iff_mem,empty,ite_false]
    change (if f.unitPropagate.all (fun r => decide (r.length ≤ 2)) then _ else none) = _
    simp only [ready,ite_true]

theorem demanded_exact {p : Input} {bits : Phase}
    (small : ∀ r ∈ (outerPhase p bits).unitPropagate, r.length ≤ 2) :
    bits ∈ demanded p ↔ bits ∈ TwoTerminal.bits ∧ (outerPhase p bits).Satisfiable := by
  obtain ⟨answer,known⟩ := finishUnits_answers_binary small
  have correct := finishUnits_sound known
  cases answer <;> simp [demanded,known,← correct]

theorem solve_answers_binary_sides {p : Input} (layout : TwoTerminal.checkLayout true p.1 p.2 = true)
    (outside : ∀ bits ∈ TwoTerminal.bits, ∀ r ∈ (outerPhase p bits).unitPropagate, r.length ≤ 2)
    (inside : ∀ bits ∈ demanded p, ∀ r ∈ (innerPhase p bits).unitPropagate, r.length ≤ 2) :
    ∃ result, solve p = some result := by
  let results := TwoTerminal.bits.map (phaseAnswer p)
  have allKnown (bits : Phase) (listed : bits ∈ TwoTerminal.bits) : ∃ b, phaseAnswer p bits = some b := by
    obtain ⟨outer,known⟩ := finishUnits_answers_binary (outside bits listed)
    cases outer
    · exact ⟨false,reject_outside_skips_inside known⟩
    · have used : bits ∈ demanded p := List.mem_filter.mpr ⟨listed,by simp [known]⟩
      obtain ⟨inner,classified⟩ := finishUnits_answers_binary (inside bits used)
      exact ⟨inner,by simp [phaseAnswer,known,classified]⟩
  change ∃ result, (if TwoTerminal.checkLayout true p.1 p.2 then resolve results else none) = some result
  simp only [layout,ite_true]
  by_cases witness : some true ∈ results
  · exact ⟨true,by simp [resolve,witness]⟩
  · have all : results.all (· == some false) = true := by
      apply List.all_eq_true.mpr
      intro report present
      obtain ⟨phase,listed,rfl⟩ := List.mem_map.mp present
      obtain ⟨b,decision⟩ := allKnown phase listed
      cases b
      · simp [decision]
      · exact False.elim (witness (decision ▸ present))
    have absent : results.contains (some true) = false :=
      Bool.eq_false_iff.mpr (fun positive => witness (List.contains_iff_mem.mp positive))
    exact ⟨false,by simp only [resolve,absent,all,Bool.false_eq_true,ite_false,ite_true]⟩

end CanonicalResidual.DemandedPhases

#print axioms CanonicalResidual.DemandedPhases.fixed_sat_iff_sides
#print axioms CanonicalResidual.DemandedPhases.phaseAnswer_sound
#print axioms CanonicalResidual.DemandedPhases.solve_sound
#print axioms CanonicalResidual.DemandedPhases.solve_answers_binary_sides
