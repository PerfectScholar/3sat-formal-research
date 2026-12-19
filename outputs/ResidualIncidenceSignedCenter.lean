import ResidualIncidenceClauseSquareCutoff

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1800000

/-- At a variable spoke, a slot is unconstrained or requires one of the two values. -/
abbrev Flags := Option Bool × Option Bool × Option Bool

def flagAt (t : Flags) (k : Nat) : Option Bool :=
  if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2

def flagRelation (t : Flags) : Relation :=
  choicePairs.filter fun pair =>
    decide ((choiceIndex pair.1).val < 3) && !pair.2.1 &&
      (flagAt t (choiceIndex pair.1).val).elim true (fun bit => bit == pair.2.2)

theorem flag_center_exact : ∀ (t : Flags) (p q : Mode),
    checks (flagRelation t) p q = true ↔
      flagAt t (center p) = none ∨
        ∃ k : Fin 3, k.val ≠ center p ∧ flagAt t k.val = flagAt t (center p) := by
  decide +kernel

theorem center_surjective : ∀ k : Fin 3, ∃ p : Mode, center p = k.val := by decide +kernel

def requires (x : Nat) (l : Literal Nat) : Option Bool :=
  if l.1 = x then some l.2 else none

def rowFlags (r : Clause Nat) (x : Nat) : Flags :=
  (((r[0]?).bind (requires x)),((r[1]?).bind (requires x)),((r[2]?).bind (requires x)))

private theorem flag_reads (r : Clause Nat) (x i : Nat) (bound : i < 3) :
    flagAt (rowFlags r x) i = (r[i]?).bind (requires x) := by
  interval_cases i <;> rfl

private theorem permits (l : Literal Nat) (x : Nat) (b : Bool) :
    (requires x l).elim true (fun bit => bit == b) = ((l.1 != x) || (l.2 == b)) := by
  by_cases same : l.1 = x <;> simp [requires,same]

private theorem spoke_flag_relation (r : Clause Nat) (width : r.length = 3) (x : Nat) :
    (choicePairs.filter fun pair => allowed r x pair.1 pair.2) = flagRelation (rowFlags r x) := by
  unfold flagRelation
  apply List.filter_congr
  rintro ⟨a,b⟩ _
  change allowed r x a b =
    (decide ((choiceIndex a).val < 3) && !b.1 && (flagAt (rowFlags r x) (choiceIndex a).val).elim true (fun v => v == b.2))
  by_cases inside : (choiceIndex a).val < 3
  · have inRow : (choiceIndex a).val < r.length := by simpa only [width] using inside
    have selected : r[(choiceIndex a).val]? = some r[(choiceIndex a).val] := List.getElem?_eq_getElem inRow
    rw [flag_reads r x _ inside]
    simp [allowed,slot,selected,inside,permits]
  · have off : slot r a = none := List.getElem?_eq_none (by omega)
    simp [allowed,off,inside]

/-- A duplicate must occupy a different slot and have the same signed literal. -/
def RepeatsAt (r : Clause Nat) (p : Mode) : Prop :=
  ∃ k : Fin 3, k.val ≠ center p ∧ r[k.val]? = r[center p]?

private theorem center_slot {r : Clause Nat} (width : r.length = 3) (p : Mode) :
    ∃ l, r[center p]? = some l := by
  have inside : center p < r.length := by simpa only [width] using center_range p
  exact ⟨r[center p],List.getElem?_eq_getElem inside⟩

private theorem flags_repeat {r : Clause Nat} (width : r.length = 3) {p : Mode} {x : Nat} {l : Literal Nat}
    (chosen : r[center p]? = some l) (owner : l.1 = x) :
    (∃ k : Fin 3, k.val ≠ center p ∧ flagAt (rowFlags r x) k.val = flagAt (rowFlags r x) (center p)) ↔
      RepeatsAt r p := by
  have active : flagAt (rowFlags r x) (center p) = some l.2 := by
    rw [flag_reads r x _ (center_range p),chosen]
    simp [requires,owner]
  constructor
  · rintro ⟨k,apart,sameFlag⟩
    have hk : k.val < r.length := by simpa only [width] using k.isLt
    have actual : r[k.val]? = some r[k.val] := List.getElem?_eq_getElem hk
    rw [flag_reads r x _ k.isLt,actual,active] at sameFlag
    have bits : requires x r[k.val] = some l.2 := sameFlag
    have sameName : r[k.val].1 = x := by
      by_contra no
      simp [requires,no] at bits
    have sameSign : r[k.val].2 = l.2 := by simpa [requires,sameName] using bits
    refine ⟨k,apart,?_⟩
    calc
      r[k.val]? = some r[k.val] := actual
      _ = some l := congrArg some (Prod.ext (sameName.trans owner.symm) sameSign)
      _ = r[center p]? := chosen.symm
  · rintro ⟨k,apart,same⟩
    refine ⟨k,apart,?_⟩
    rw [flag_reads r x _ k.isLt,flag_reads r x _ (center_range p),same]

theorem signed_spoke_exact {r : Clause Nat} (width : r.length = 3) (x : Nat) (p q : Mode) :
    Compatible (fun a b => allowed r x a b = true) p q ↔
      ∀ l, r[center p]? = some l → l.1 = x → RepeatsAt r p := by
  have equal : Compatible (fun a b => allowed r x a b = true) p q ↔
      checks (flagRelation (rowFlags r x)) p q = true := by
    rw [← spoke_flag_relation r width x,checks_exact]
    simp only [Compatible,List.mem_filter,mem_choicePairs,true_and]
  rw [equal,flag_center_exact]
  obtain ⟨c,chosen⟩ := center_slot width p
  by_cases owner : c.1 = x
  · have active : flagAt (rowFlags r x) (center p) = some c.2 := by
      rw [flag_reads r x _ (center_range p),chosen]
      simp [requires,owner]
    constructor
    · intro h l read _
      rw [chosen] at read
      obtain rfl := Option.some.inj read
      rcases h with absent | again
      · rw [active] at absent
        cases absent
      · exact (flags_repeat width chosen owner).mp again
    · intro h
      exact Or.inr ((flags_repeat width chosen owner).mpr (h c chosen owner))
  · have off : flagAt (rowFlags r x) (center p) = none := by
      rw [flag_reads r x _ (center_range p),chosen]
      simp [requires,owner]
    simp only [off,true_or]
    refine ⟨?_,fun _ => trivial⟩
    intro _ l read same
    rw [chosen] at read
    exact (owner ((congrArg Prod.fst (Option.some.inj read)).trans same)).elim

#print axioms flag_center_exact
#print axioms center_surjective
#print axioms signed_spoke_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
