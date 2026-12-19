import ResidualTernaryAffineFanoPrivateStar

/-! One pin keeps the omitted private stars sufficient for every selected clause block. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

theorem false_row_color {d : Entry} {a : Assignment} (falseRow : (clause d).eval a = false)
    {v : Nat} (on : v ∈ d.1) : a v = !d.2 := by
  have opposite : a v ≠ d.2 := by
    intro same
    have hit : (clause d).eval a = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨(v,d.2),List.mem_map_of_mem on,same⟩
    exact Bool.noConfusion (falseRow.symm.trans hit)
  cases sign : d.2 <;> simpa [sign] using opposite

private theorem false_of_color {d : Entry} {a : Assignment} (color : ∀ v ∈ d.1, a v = !d.2) :
    (clause d).eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp hit
  obtain ⟨v,on,rfl⟩ := List.mem_map.mp used
  have eq := (color v on).symm.trans value
  cases sign : d.2 <;> simp [sign] at eq

private theorem violated (a : Assignment) : ∃ d ∈ entries, (clause d).eval a = false := by
  by_contra no
  apply Feedback.Pairwise.Fano.unsat_stalled.1
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rw [← entries_rows] at hr
  obtain ⟨d,source,rfl⟩ := List.mem_map.mp hr
  by_contra h
  exact no ⟨d,source,Bool.eq_false_iff.mpr h⟩

private theorem violated_active {g : Literal Nat} {d : Entry} {a : Assignment}
    (pin : a g.1 = g.2) (bad : (clause d).eval a = false) : active g.1 g.2 d = true := by
  by_contra inactive
  exact Bool.noConfusion (bad.symm.trans (active_of_inactive_not_holds pin (Bool.eq_false_iff.mpr inactive)))

private theorem false_omitted {todo : Form} {d : Entry} {a : Assignment}
    (model : todo.eval a = true) (bad : (clause d).eval a = false) : clause d ∉ todo := by
  intro present
  exact Bool.noConfusion (bad.symm.trans ((CNF.eval_eq_true_iff ..).mp model _ present))

set_option synthInstance.maxSize 360 in
private theorem crossing : ∀ p ∈ activeNames, ∀ v ∈ activeNames, ∀ L ∈ fanoTriples,
    p ∉ L → v ∉ L → p ≠ v →
    lineOf p v ∈ fanoTriples ∧ p ∈ lineOf p v ∧ mate p v ∈ L ∧
      ∀ x ∈ lineOf p v, x = p ∨ x = v ∨ x = mate p v := by decide +kernel

/-- A weak violated line identifies the whole assignment on the Fano labels
unless a strong violated line is available. -/
theorem weak_only_point {g : Literal Nat} (inScope : g.1 ∈ activeNames)
    {a : Assignment} (pin : a g.1 = g.2)
    (noneStrong : ¬ ∃ d ∈ entries, strong g.1 g.2 d = true ∧ (clause d).eval a = false)
    {d : Entry} (source : d ∈ entries) (weakRow : weak g.1 g.2 d = true)
    (bad : (clause d).eval a = false) :
    ∀ v ∈ activeNames, a v = basePoint g d v := by
  have sign := weak_sign weakRow
  have pOff : g.1 ∉ d.1 := by simpa using (Bool.and_eq_true_iff.mp weakRow).1
  intro v domain
  by_cases eqPin : v = g.1
  · subst v
    simpa [basePoint,weakRow,phase,sign] using pin
  by_cases onLine : v ∈ d.1
  · simpa [basePoint,weakRow,phase,onLine] using false_row_color bad onLine
  have vOther : a v ≠ g.2 := by
    intro same
    let row : Entry := (lineOf g.1 v,!g.2)
    obtain ⟨listed,hit,mateOn,shape⟩ := crossing g.1 inScope v domain d.1 (entry_mem.mp source)
      pOff onLine (Ne.symm eqPin)
    have sourceRow : row ∈ entries := entry_mem.mpr listed
    have strongRow : strong g.1 g.2 row = true := by
      rcases g with ⟨p,b⟩
      cases b <;> simp [row,strong,active,weak,hit]
    have color : ∀ u ∈ row.1, a u = !row.2 := by
      intro u present
      change a u = !(!g.2)
      rw [Bool.not_not]
      rcases shape u present with rfl | rfl | rfl
      · exact pin
      · exact same
      · exact (false_row_color bad mateOn).trans sign
    exact noneStrong ⟨row,sourceRow,strongRow,false_of_color color⟩
  have value : a v = !g.2 := by
    rcases g with ⟨p,b⟩
    cases b <;> simpa using vOther
  simpa [basePoint,weakRow,phase,onLine,Ne.symm eqPin,sign] using value

theorem check_sound {g : Literal Nat} (inScope : g.1 ∈ activeNames) {todo : Form} {e : Eqn}
    (passed : check g todo e = true) (a : Assignment) (pin : a g.1 = g.2)
    (model : todo.eval a = true) : e.Holds a := by
  have fromRow {d : Entry} (source : d ∈ entries) (bad : (clause d).eval a = false)
      (edges : ∀ v, a v ≠ basePoint g d v → canFlip g d v = true) : e.Holds a := by
    have passes := checks_omitted passed source (violated_active pin bad) (false_omitted model bad)
    obtain ⟨base,tests⟩ := Bool.and_eq_true_iff.mp passes
    apply holds_from_star ((equationCheck_exact ..).mp base)
    intro v used diff
    have edge := List.all_eq_true.mp tests v used
    exact (equationCheck_exact ..).mp (by simpa [edges v diff] using edge)
  by_cases strongViolated : ∃ d ∈ entries, strong g.1 g.2 d = true ∧ (clause d).eval a = false
  · obtain ⟨d,source,kind,bad⟩ := strongViolated
    refine fromRow source bad (fun v different => ?_)
    have noWeak : weak g.1 g.2 d = false := by simpa using (Bool.and_eq_true_iff.mp kind).2
    have off : v ∉ d.1 := by
      intro on
      apply different
      simpa [basePoint,noWeak,phase,on] using false_row_color bad on
    have notPin : v ≠ g.1 := by
      rintro rfl
      exact different (pin.trans (basePoint_private g source (violated_active pin bad)).2.symm)
    simp [canFlip,kind,off,notPin]
  · obtain ⟨d,source,bad⟩ := violated a
    have weakRow : weak g.1 g.2 d = true := by
      by_contra noWeak
      have live := violated_active pin bad
      exact strongViolated ⟨d,source,by simp [strong,live,noWeak],bad⟩
    refine fromRow source bad (fun v different => ?_)
    have external : v ∉ activeNames :=
      fun domain => different (weak_only_point inScope pin strongViolated source weakRow bad v domain)
    simp [canFlip,external]

theorem check_exact {g : Literal Nat} (inScope : g.1 ∈ activeNames) {todo : Form}
    (subset : todo ⊆ fano) (e : Eqn) :
    check g todo e = true ↔ ∀ a : Assignment, a g.1 = g.2 → todo.eval a = true → e.Holds a :=
  ⟨check_sound inScope,check_complete inScope subset e⟩

def checked (g : Literal Nat) (todo : Form) (e : Eqn) : Option Bool :=
  if activeNames.contains g.1 && todo.all (fun r => fano.contains r) then some (check g todo e)
  else none

theorem checked_exact {g : Literal Nat} {todo : Form} {e : Eqn} {b : Bool}
    (result : checked g todo e = some b) :
    g.1 ∈ activeNames ∧ todo ⊆ fano ∧
      (b = true ↔ ∀ a : Assignment, a g.1 = g.2 → todo.eval a = true → e.Holds a) := by
  unfold checked at result
  split at result
  · rename_i admitted
    obtain ⟨scope,rows⟩ := Bool.and_eq_true_iff.mp admitted
    have domain := List.contains_iff_mem.mp scope
    have subset : todo ⊆ fano := fun r used =>
      List.contains_iff_mem.mp (List.all_eq_true.mp rows r used)
    cases result
    exact ⟨domain,subset,check_exact domain subset _⟩
  · contradiction

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar
