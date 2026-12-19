import ResidualBinaryBankHullBarrierComplexity

/-! For unit banks, invert the reduction by writing one clause per denied bank. -/
namespace CanonicalResidual.BinaryBankHull.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 790000

def avoidBank (g : CNF Nat) : Clause Nat := g.flatten.map Std.Sat.Literal.negate

def avoidAll (fs : Banks) : CNF Nat := fs.map avoidBank

def obstruction (fs : Banks) : CNF Nat := compact (hull fs) ++ avoidAll fs

theorem bank_flatten_count (g : CNF Nat) (units : ∀ c ∈ g,c.length = 1) :
    g.flatten.length = g.length := by
  induction g with
  | nil => rfl
  | cons c g ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons]
    rw [units c List.mem_cons_self,ih (fun r used => units r (List.mem_cons_of_mem _ used))]
    omega

private theorem unit_row {r : Clause Nat} (size : r.length = 1) : ∃ l : Literal Nat,r = [l] := by
  rcases r with _ | ⟨l,_ | ⟨m,rest⟩⟩
  · simp at size
  · exact ⟨l,rfl⟩
  · simp at size

theorem avoidBank_iff (g : CNF Nat) (unit : ∀ c ∈ g,c.length = 1) (a : Nat → Bool) :
    (avoidBank g).eval a = false ↔ g.eval a = true := by
  have rowMeaning : (avoidBank g).eval a = false ↔ ∀ l ∈ g.flatten,a l.1 = l.2 := by
    simp only [avoidBank,Clause.eval_eq_false_iff,List.forall_mem_map]
    refine forall_congr' fun l => forall_congr' fun _ => ?_
    change a l.1 = !(!l.2) ↔ a l.1 = l.2
    rw [Bool.not_not]
  rw [rowMeaning,CNF.eval_eq_true_iff]
  constructor
  · intro selected c used
    obtain ⟨l,rfl⟩ := unit_row (unit c used)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,by simp,selected l (List.mem_flatten.mpr ⟨[l],used,by simp⟩)⟩
  · intro each l visible
    obtain ⟨c,used,inside⟩ := List.mem_flatten.mp visible
    obtain ⟨m,rfl⟩ := unit_row (unit c used)
    obtain ⟨j,hj,yes⟩ := (Clause.eval_eq_true_iff ..).mp (each _ used)
    have equiv : j = l := (List.mem_singleton.mp hj).trans (List.mem_singleton.mp inside).symm
    simpa only [equiv] using yes

theorem avoidAll_exact {fs : Banks} (shape : UnitShape fs) (a : Nat → Bool) :
    (avoidAll fs).eval a = true ↔ ¬ Models fs a := by
  constructor
  · rintro all ⟨g,used,good⟩
    have clash := (CNF.eval_eq_true_iff ..).mp all _ (List.mem_map.mpr ⟨g,used,rfl⟩)
    exact Bool.false_ne_true (((avoidBank_iff g (shape g used).2.1 a).mpr good).symm.trans clash)
  · intro no
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp used
    cases h : (avoidBank g).eval a
    · exact (no ⟨g,hg,(avoidBank_iff g (shape g hg).2.1 a).mp h⟩).elim
    · rfl

theorem obstruction_width {fs : Banks} (shape : UnitShape fs) :
    ∀ r ∈ obstruction fs,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact (hull_width fs r ((compact_sublist _).subset old)).trans (by decide)
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp new
    rw [avoidBank,List.length_map,bank_flatten_count g (shape g hg).2.1]
    exact (shape g hg).1

theorem obstruction_exact {fs : Banks} (shape : UnitShape fs) :
    (obstruction fs).Satisfiable ↔ ¬ Reverse fs := by
  classical
  constructor
  · rintro ⟨a,yes⟩ cover
    rw [obstruction,CNF.eval_append,Bool.and_eq_true,compact_eval,avoidAll_exact shape] at yes
    exact yes.2 (cover a yes.1)
  · intro no
    obtain ⟨a,h⟩ := not_forall.mp no
    obtain ⟨yes,bad⟩ := not_imp.mp h
    exact ⟨a,by rw [obstruction,CNF.eval_append,Bool.and_eq_true,compact_eval,avoidAll_exact shape]; exact ⟨yes,bad⟩⟩

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool

theorem avoidBank_poly : ComputableInPolyTime avoidBank C R := by
  have flip : ComputableInPolyTime (Std.Sat.Literal.negate : Literal Nat → Literal Nat) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact (map flip).comp (ComputableInPolyTime.flatten L)

theorem obstruction_poly : ComputableInPolyTime obstruction encBanks C :=
  listAppend' (compact_poly.comp hull_poly) (map avoidBank_poly)

theorem obstruction_count_on_reduction (f : CNF Nat) :
    (obstruction (reduce f)).length = (reduce f).length := by
  simp [obstruction,reduce_compact,avoidAll]

def reduceBack (fs : Banks) : CNF Nat :=
  if shapeCheck fs then obstruction fs else []

theorem reduceBack_poly : ComputableInPolyTime reduceBack encBanks C :=
  shapeCheck_poly.ite obstruction_poly (const [])

theorem reduceBack_exact (fs : Banks) : reduceBack fs ∈ ThreeSAT ↔ fs ∉ Language := by
  cases h : shapeCheck fs
  · have no : ¬ UnitShape fs := fun fit => Bool.false_ne_true (h.symm.trans ((shapeCheck_iff fs).mpr fit))
    simp [reduceBack,h,ThreeSAT,CNF.Satisfiable,CNF.eval_nil,Language,no]
  · have fit := (shapeCheck_iff fs).mp h
    rw [show reduceBack fs = obstruction fs from by simp [reduceBack,h]]
    change ((∀ c ∈ obstruction fs,c.length ≤ 3) ∧ (obstruction fs).Satisfiable) ↔
      ¬ (UnitShape fs ∧ Reverse fs)
    rw [and_iff_right (obstruction_width fit),and_iff_right fit,obstruction_exact fit]

theorem nonrepresentation_reduces_to_threeSAT : PolyTimeReducible encBanks encCNF Languageᶜ ThreeSAT :=
  ⟨reduceBack,reduceBack_poly,fun fs => (reduceBack_exact fs).symm⟩

end CanonicalResidual.BinaryBankHull.Barrier
