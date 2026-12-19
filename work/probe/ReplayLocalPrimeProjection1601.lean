import ResidualLocalPrimeProjectionNative
import ReplayLocalBinaryProjection1599

namespace CanonicalResidual.LocalClauseRepair.PrimeProjection.Tests

open Cslib.Logic.PL Cslib.Complexity
open BinaryProjection (Allowed WidthThree family family_projects bits)
open BinaryProjection.Tests (book target boundary_exact)
open HornProjection (Closed mix AtMostOne one_sign_closed)

set_option maxRecDepth 9200
set_option maxHeartbeats 1550000
attribute [local irreducible] basis recognizes project HornProjection.compile

def mixedFormula : CNF Nat :=
  [target,[(0,false),(3,true),(4,true)],[(1,false),(5,false)],[(2,false),(6,false)]]

private abbrev mixed : Job := (mixedFormula,target)

private def boundary : Clause Nat := [(3,true),(4,true),(5,false),(6,false)]

private theorem mixed_width : WidthThree mixed := by
  simp [WidthThree,mixedFormula,target]

private theorem mixed_witness (a : Nat → Bool) :
    Allowed mixed a ↔ ∃ b : Nat → Bool, mixedFormula.eval b = true ∧
      ∀ v ∉ scope target, b v = a v := by
  have focus : nearby mixed = mixedFormula := by decide +kernel
  have guards : exteriorBinary mixed = [] := by decide +kernel
  simpa only [Allowed,guards,CNF.eval_nil,eq_self,true_and,focus] using
    family_projects (q := mixed) rfl a

theorem mixed_boundary (a : Nat → Bool) : Allowed mixed a ↔ boundary.eval a = true := by
  rw [mixed_witness]
  constructor
  · rintro ⟨b,valid,same⟩
    have a3 := same 3 (by simp [scope,target])
    have a4 := same 4 (by simp [scope,target])
    have a5 := same 5 (by simp [scope,target])
    have a6 := same 6 (by simp [scope,target])
    apply Bool.eq_true_of_not_eq_false
    intro no
    have off : a 3 = false ∧ a 4 = false ∧ a 5 = true ∧ a 6 = true := by
      simpa [boundary,Clause.eval_cons,Bool.or_eq_false_iff,and_assoc] using no
    simp [mixedFormula,target,CNF.eval_cons,Clause.eval_cons,a3,a4,a5,a6,off] at valid
    all_goals grind
  · intro hit
    let b (v : Nat) : Bool :=
      if v = 0 then a 3 || a 4 else if v = 1 then !a 5 else if v = 2 then !a 6 else a v
    have same (v : Nat) (out : v ∉ scope target) : b v = a v := by
      simp [scope,target] at out
      simp [b,out.1,out.2.1,out.2.2]
    have e3 := same 3 (by simp [scope,target])
    have e4 := same 4 (by simp [scope,target])
    have e5 := same 5 (by simp [scope,target])
    have e6 := same 6 (by simp [scope,target])
    have h0 : b 0 = (a 3 || a 4) := rfl
    have h1 : b 1 = !a 5 := rfl
    have h2 : b 2 = !a 6 := rfl
    refine ⟨b,?_,same⟩
    have one : a 3 = true ∨ a 4 = true ∨ a 5 = false ∨ a 6 = false := by
      simpa [boundary,Clause.eval_cons,Bool.or_eq_true,or_assoc] using hit
    simp [mixedFormula,target,CNF.eval_cons,Clause.eval_cons,e3,e4,e5,e6,h0,h1,h2,
      Bool.or_eq_true,or_assoc,one]
    all_goals cases h3 : a 3 <;> cases h4 : a 4 <;> simp [h3,h4]

private def baseline (v : Nat) : Bool := (v == 5) || (v == 6)

private def upFrom (w v : Nat) : Bool := (v == w) || baseline v

private def downFrom (w v : Nat) : Bool := !(v == w) && baseline v

theorem fixed_signs_fail :
    ¬ Closed true (Allowed mixed) ∧ ¬ Closed false (Allowed mixed) := by
  constructor
  · intro closed
    have left : Allowed mixed (upFrom 3) := (mixed_boundary _).mpr (by decide +kernel)
    have right : Allowed mixed (upFrom 4) := (mixed_boundary _).mpr (by decide +kernel)
    have yes := (mixed_boundary _).mp (closed _ _ left right)
    have no : boundary.eval (fun v => mix true (upFrom 3 v) (upFrom 4 v)) = false := by decide +kernel
    exact Bool.false_ne_true (no.symm.trans yes)
  · intro closed
    have left : Allowed mixed (downFrom 5) := (mixed_boundary _).mpr (by decide +kernel)
    have right : Allowed mixed (downFrom 6) := (mixed_boundary _).mpr (by decide +kernel)
    have yes := (mixed_boundary _).mp (closed _ _ left right)
    have no : boundary.eval (fun v => mix false (downFrom 5 v) (downFrom 6 v)) = false := by decide +kernel
    exact Bool.false_ne_true (no.symm.trans yes)

private def flipFour (v : Nat) : Bool := v == 4

theorem mixed_renaming_found : recognizes mixed = true := by
  apply (recognizes_exact (q := mixed) rfl mixed_width).mpr
  refine ⟨flipFour,?_⟩
  let row := PolarityChange.row flipFour boundary
  have mode : ((HornProjection.selected true row).length ≤ 1) := by decide +kernel
  have structural : ∀ r ∈ ([row] : CNF Nat), AtMostOne true r :=
    fun r seen => (List.mem_singleton.mp seen).symm ▸ mode
  have equiv (a : Nat → Bool) :
      Allowed mixed (PolarityChange.assignment flipFour a) ↔ CNF.eval a [row] = true := by
    rw [mixed_boundary]
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,row,PolarityChange.row_eval]
  intro a b ha hb
  exact (equiv _).mpr (one_sign_closed structural a b ((equiv _).mp ha) ((equiv _).mp hb))

theorem mixed_contraction_exact {g : CNF Nat} (found : project mixed = some g) (a : Nat → Bool) :
    bits g < bits mixedFormula ∧ (g.eval a = true ↔ boundary.eval a = true) := by
  have result := project_exact found a
  exact ⟨result.1,result.2.trans ((mixed_witness a).symm.trans (mixed_boundary a))⟩

private def positiveTriple : Clause Nat := [(3,true),(4,true),(5,true)]

private def restrictions : CNF Nat := [[(3,false),(4,false)],[(3,false),(5,false)],[(4,false),(5,false)]]

private abbrev exclusive : Job := (book 5 ++ restrictions,target)

private theorem unique_choice (a : Nat → Bool) :
    Allowed exclusive a ↔ restrictions.eval a = true ∧ positiveTriple.eval a = true := by
  have guards : exteriorBinary exclusive = restrictions := by decide +kernel
  have empty : exteriorBinary (book 5,target) = [] := by decide +kernel
  have same : family exclusive = family (book 5,target) := by
    have localEq : nearby exclusive = nearby (book 5,target) := by decide +kernel
    simp only [family,localEq,BinaryProjection.words]
  have part : (∃ p ∈ family (book 5,target), p.eval a = true) ↔ positiveTriple.eval a = true := by
    have relation : Allowed (book 5,target) a ↔ positiveTriple.eval a = true :=
      boundary_exact 5 (by decide) a
    simpa only [Allowed,empty,CNF.eval_nil,eq_self,true_and] using relation
  simp only [Allowed,guards,same,part]

private def on (i : Nat) (v : Nat) : Bool := v == i

private def conjugate (m : Nat → Bool) (a b : Nat → Bool) (v : Nat) : Bool :=
  if m v then a v || b v else a v && b v

private theorem conjugate_eq (m : Nat → Bool) (a b : Nat → Bool) :
    PolarityChange.assignment m (fun v => mix true (PolarityChange.assignment m a v)
      (PolarityChange.assignment m b v)) = conjugate m a b := by
  funext v
  cases hm : m v <;> cases ha : a v <;> cases hb : b v <;>
    simp [PolarityChange.assignment,SignedPropagationSubstitution.signedValue,mix,conjugate,hm,ha,hb]

private def threeBits (x y z : Bool) (v : Nat) : Bool := if v = 3 then x else if v = 4 then y else z

private def satisfiesOne (a : Nat → Bool) : Prop :=
  restrictions.eval a = true ∧ positiveTriple.eval a = true

private theorem noMask (x y z : Bool) :
    ¬ (satisfiesOne (conjugate (threeBits x y z) (on 3) (on 4)) ∧
       satisfiesOne (conjugate (threeBits x y z) (on 3) (on 5)) ∧
       satisfiesOne (conjugate (threeBits x y z) (on 4) (on 5))) := by
  unfold satisfiesOne
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem no_renaming_for_exactly_one : recognizes exclusive = false := by
  have short : WidthThree exclusive := by simp [WidthThree,book,target,restrictions]
  apply Bool.eq_false_of_not_eq_true
  intro yes
  obtain ⟨m,closed⟩ := (recognizes_exact (q := exclusive) rfl short).mp yes
  have i3 : Allowed exclusive (on 3) := (unique_choice _).mpr (by decide +kernel)
  have i4 : Allowed exclusive (on 4) := (unique_choice _).mpr (by decide +kernel)
  have i5 : Allowed exclusive (on 5) := (unique_choice _).mpr (by decide +kernel)
  have combine (a b : Nat → Bool) (ha : Allowed exclusive a) (hb : Allowed exclusive b) :
      satisfiesOne (conjugate m a b) := by
    have left : Allowed exclusive (PolarityChange.assignment m (PolarityChange.assignment m a)) := by
      simpa only [PolarityChange.assignment_inverse] using ha
    have right : Allowed exclusive (PolarityChange.assignment m (PolarityChange.assignment m b)) := by
      simpa only [PolarityChange.assignment_inverse] using hb
    exact (unique_choice _).mp (by simpa only [conjugate_eq] using closed _ _ left right)
  have compare (a b : Nat → Bool) :
      satisfiesOne (conjugate (threeBits (m 3) (m 4) (m 5)) a b) ↔ satisfiesOne (conjugate m a b) := by
    simp [satisfiesOne,restrictions,positiveTriple,CNF.eval_cons,Clause.eval_cons,conjugate,threeBits]
  exact noMask (m 3) (m 4) (m 5)
    ⟨(compare (on 3) (on 4)).mpr (combine (on 3) (on 4) i3 i4),
      (compare (on 3) (on 5)).mpr (combine (on 3) (on 5) i3 i5),
      (compare (on 4) (on 5)).mpr (combine (on 4) (on 5) i4 i5)⟩

end CanonicalResidual.LocalClauseRepair.PrimeProjection.Tests
