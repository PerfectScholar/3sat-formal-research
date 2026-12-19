import ResidualTernaryAffineFanoOnePinClosure

/-! Testing a coordinate star suffices for every affine equation on its face. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

def flipAt (a : Assignment) (v : Nat) : Assignment :=
  fun w => if w = v then !(a w) else a w

private theorem flip_changes_read (a : Assignment) {v : Nat} {xs : Names}
    (unique : xs.Nodup) (used : v ∈ xs) :
    (xs.map (flipAt a v)).sum ≠ (xs.map a).sum := by
  induction xs with
  | nil => exact (List.not_mem_nil used).elim
  | cons w xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp used with rfl | member
    · have unchanged : xs.map (flipAt a v) = xs.map a :=
        List.map_congr_left fun x hx => by
          have ne : x ≠ v := fun eq => absent (eq ▸ hx)
          simp [flipAt,ne]
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,unchanged]
      intro same
      have bit := add_right_cancel same
      simp [flipAt] at bit
    · have different : w ≠ v := fun eq => absent (eq.symm ▸ member)
      simp only [List.map_cons,List.sum_cons,flipAt,ite_eq_right different]
      intro same
      exact ih tail member (add_left_cancel same)

/-- Only coordinates where the point differs from the center need to be tested. -/
theorem holds_from_star {e : Eqn} {center a : Assignment} (base : e.Holds center)
    (step : ∀ v ∈ e.vars, a v ≠ center v → e.Holds (flipAt center v)) : e.Holds a := by
  let h := reducedEquation e
  have unique : h.vars.Nodup := (XORSAT.nodup_labels [e]).filter _
  have inSource : h.vars ⊆ e.vars := by
    intro v hv
    obtain ⟨f,hf,present⟩ := XORSAT.mem_labels.mp ((List.mem_filter.mp hv).1)
    simpa only [List.mem_singleton.mp hf] using present
  have hBase : h.Holds center := (reducedEquation_exact _ _).mpr base
  have agree (v : Nat) (hv : v ∈ h.vars) : a v = center v := by
    by_contra different
    have hFlip : h.Holds (flipAt center v) :=
      (reducedEquation_exact _ _).mpr (step v (inSource hv) different)
    exact flip_changes_read center unique hv (hFlip.trans hBase.symm)
  apply (reducedEquation_exact _ _).mp
  change h.Holds a
  have equiv : h.vars.map a = h.vars.map center := List.map_congr_left agree
  simpa only [AffineEquation.Holds,equiv] using hBase

def basePoint (g : Literal Nat) (d : Entry) : Assignment :=
  phase d.1 (!d.2) (if weak g.1 g.2 d then some g.1 else none)

def canFlip (g : Literal Nat) (d : Entry) (v : Nat) : Bool :=
  !activeNames.contains v ||
    (strong g.1 g.2 d && (!d.1.contains v && (v != g.1)))

theorem weak_sign {g : Literal Nat} {d : Entry} (kind : weak g.1 g.2 d = true) :
    (!d.2) = g.2 := by
  have different : d.2 ≠ g.2 := by simpa using (Bool.and_eq_true_iff.mp kind).2
  rcases d with ⟨L,s⟩
  rcases g with ⟨p,b⟩
  cases s <;> cases b <;> simp_all

theorem basePoint_private (g : Literal Nat) {d : Entry} (source : d ∈ entries)
    (live : active g.1 g.2 d = true) :
    PrivateModel fano (clause d) (basePoint g d) ∧ basePoint g d g.1 = g.2 := by
  by_cases weakRow : weak g.1 g.2 d = true
  · simpa only [basePoint,weakRow,ite_true,weak_sign weakRow] using
      And.intro (weak_phase_private source weakRow) (weak_phase_pin g.1 g.2 d)
  · have kind : strong g.1 g.2 d = true := by simp [strong,live,weakRow]
    simp only [basePoint,weakRow]
    exact ⟨phase_private (entry_mem.mp source) d.2 none,strong_phase_pin kind none (by simp)⟩

private theorem flip_preserves_row {a : Assignment} {v : Nat} {r : Clause Nat}
    (outside : v ∉ namesOf r) : r.eval (flipAt a v) = r.eval a := by
  have diff (l : Literal Nat) (inRow : l ∈ r) : l.1 ≠ v :=
    fun same => outside (List.mem_map.mpr ⟨l,inRow,same⟩)
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_right fun used => by simp [flipAt,diff l used]

theorem flippedPoint_private {g : Literal Nat} (inScope : g.1 ∈ activeNames)
    {d : Entry} (source : d ∈ entries) (live : active g.1 g.2 d = true) {v : Nat}
    (allowed : canFlip g d v = true) :
    PrivateModel fano (clause d) (flipAt (basePoint g d) v) ∧
      flipAt (basePoint g d) v g.1 = g.2 := by
  obtain ⟨before,guard⟩ := basePoint_private g source live
  rcases Bool.or_eq_true_iff.mp allowed with external | localFlip
  · have outside : v ∉ activeNames := by simpa using external
    have notPin : g.1 ≠ v := fun eq => outside (eq ▸ inScope)
    have selected : clause d ∈ fano := by rw [← entries_rows]; exact List.mem_map_of_mem source
    exact ⟨⟨(flip_preserves_row (fun h => outside (row_inside selected h))).trans before.1,
      fun r hr ne => (flip_preserves_row (fun h => outside (row_inside hr h))).trans (before.2 r hr ne)⟩,
      by simpa [flipAt,notPin] using guard⟩
  · have kind : strong g.1 g.2 d = true := (Bool.and_eq_true_iff.mp localFlip).1
    have noWeak : weak g.1 g.2 d = false := by simpa using (Bool.and_eq_true_iff.mp kind).2
    obtain ⟨off,pin⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp localFlip).2
    have offLine : v ∉ d.1 := by simpa using off
    have other : v ≠ g.1 := by simpa using pin
    have convert : flipAt (basePoint g d) v = phase d.1 (!d.2) (some v) := by
      funext w
      by_cases atFlip : w = v
      · subst w
        simp [flipAt,basePoint,noWeak,phase,offLine]
      · simp [flipAt,basePoint,noWeak,phase,atFlip,Ne.symm atFlip]
    rw [convert]
    exact ⟨phase_private (entry_mem.mp source) d.2 (some v),
      strong_phase_pin kind (some v) (by simpa using other)⟩

def equationCheck (e : Eqn) (a : Assignment) : Bool := (e.vars.map a).sum == e.rhs

theorem equationCheck_exact (e : Eqn) (a : Assignment) :
    equationCheck e a = true ↔ e.Holds a := by simp [equationCheck,AffineEquation.Holds]

def checkStar (g : Literal Nat) (d : Entry) (e : Eqn) : Bool :=
  equationCheck e (basePoint g d) &&
    e.vars.all (fun v => !canFlip g d v || equationCheck e (flipAt (basePoint g d) v))

def check (g : Literal Nat) (todo : Form) (e : Eqn) : Bool :=
  entries.all fun d => todo.contains (clause d) || (!active g.1 g.2 d || checkStar g d e)

theorem checks_omitted {g : Literal Nat} {todo : Form} {e : Eqn} (passed : check g todo e = true)
    {d : Entry} (source : d ∈ entries) (live : active g.1 g.2 d = true) (omitted : clause d ∉ todo) :
    checkStar g d e = true := by
  have row := List.all_eq_true.mp passed d source
  simpa [omitted,live] using row

theorem check_complete {g : Literal Nat} (inScope : g.1 ∈ activeNames) {todo : Form}
    (subset : todo ⊆ fano) (e : Eqn)
    (entails : ∀ a : Assignment, a g.1 = g.2 → todo.eval a = true → e.Holds a) :
    check g todo e = true := by
  apply List.all_eq_true.mpr
  intro d source
  by_cases included : clause d ∈ todo
  · simp [included]
  by_cases live : active g.1 g.2 d = true
  · have base := basePoint_private g source live
    have center : equationCheck e (basePoint g d) = true := (equationCheck_exact ..).mpr
      (entails _ base.2 (private_satisfies_omission base.1 subset included))
    have edges : e.vars.all (fun v => !canFlip g d v || equationCheck e (flipAt (basePoint g d) v)) = true := by
      apply List.all_eq_true.mpr
      intro v _
      by_cases allowed : canFlip g d v = true
      · have edge := flippedPoint_private inScope source live allowed
        exact Bool.or_eq_true_iff.mpr (.inr ((equationCheck_exact ..).mpr
          (entails _ edge.2 (private_satisfies_omission edge.1 subset included))))
      · simp [allowed]
    simp [included,live,checkStar,center,edges]
  · simp [live]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar
