import ResidualPhaseChoiceRepairSynthesisExact
import AffinePeriodHardness

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Domain State Model)
open BinaryAffine (Lit boundary)

def shift (n : Nat) : Nat := n + 6

def pad (r : Clause Nat) : Clause Nat :=
  let h := r.headD (0,false)
  if r.length = 1 then h :: h :: r else if r.length = 2 then h :: r else r

theorem pad_eval (r : Clause Nat) (a : Nat → Bool) : (pad r).eval a = r.eval a := by
  rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨v,tail⟩⟩⟩ <;>
    simp [pad,Clause.eval_cons,Clause.eval_nil,← Bool.or_assoc]

theorem pad_width {r : Clause Nat} (nonempty : r ≠ []) (width : r.length ≤ 3) :
    (pad r).length = 3 := by
  rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨v,tail⟩⟩⟩
  · exact (nonempty rfl).elim
  · simp [pad]
  · simp [pad]
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by
      change tail.length + 1 + 1 + 1 ≤ 3 at width
      omega)
    subst tail
    simp [pad]

def body (f : CNF Nat) : CNF Nat := ((AffinePeriodHardness.query f).relabel shift).map pad

theorem body_eval (f : CNF Nat) (a : Nat → Bool) :
    (body f).eval a = (AffinePeriodHardness.query f).eval (a ∘ shift) := by
  have same : (body f).eval a = ((AffinePeriodHardness.query f).relabel shift).eval a := by
    apply Bool.eq_iff_iff.mpr
    rw [body,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [pad_eval]
  exact same.trans (CNF.eval_relabel ..)

theorem body_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ body f) : r.length = 3 := by
  obtain ⟨renamed,seen,rfl⟩ := List.mem_map.mp used
  obtain ⟨old,before,rfl⟩ := List.mem_map.mp seen
  obtain ⟨a,sat⟩ := AffinePeriodHardness.query_sat f
  have oldLive : old ≠ [] := by
    intro nil
    have yes := (CNF.eval_eq_true_iff ..).mp sat old before
    simp [nil] at yes
  apply pad_width
  · intro nil
    apply oldLive
    apply List.length_eq_zero_iff.mp
    simpa [Clause.relabel] using congrArg List.length nil
  · simpa [Clause.relabel] using AffinePeriodHardness.query_width f old before

theorem body_scope {f : CNF Nat} {r : Clause Nat} (used : r ∈ body f) {l : Lit} (hl : l ∈ r) :
    6 ≤ l.1 := by
  obtain ⟨renamed,seen,rfl⟩ := List.mem_map.mp used
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp seen
  have still {r : Clause Nat} (can : l ∈ pad r) : l ∈ r := by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
    · simp [pad] at can
    · simpa [pad] using can
    · simpa [pad] using can
    · simpa [pad] using can
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp (still hl)
  change 6 ≤ k.1 + 6
  omega

def pivot : Domain := ([(0,true),(1,true),(2,true)],0)

def binary : CNF Nat := [[(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(5,true)]]
def links : CNF Nat := [[(3,false),(7,true),(7,true)],[(4,false),(7,true),(7,true)],[(5,false),(7,true),(7,true)]]

def rest (f : CNF Nat) : CNF Nat := links ++ body f
def rows (f : CNF Nat) : CNF Nat := pivot.1 :: rest f
def formula (f : CNF Nat) : CNF Nat := binary ++ rows f

def source (f : CNF Nat) : State :=
  ChoicePair.start (BinaryAffine.setup (formula f)).2 (ChoicePath.remaining (formula f))

theorem binary_eval (a : Nat → Bool) :
    binary.eval a = true ↔ ∀ i : Fin 3, a i.val = true → a (i.val+3) = true := by
  have form : binary.eval a = true ↔
      (a 0 = false ∨ a 3 = true) ∧ (a 1 = false ∨ a 4 = true) ∧ (a 2 = false ∨ a 5 = true) := by
    simp [binary,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  rw [form]
  constructor
  · intro all i pass
    have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases slots with h | h | h
    · simpa [h,show a 0 = true by simpa [h] using pass] using all.1
    · simpa [h,show a 1 = true by simpa [h] using pass] using all.2.1
    · simpa [h,show a 2 = true by simpa [h] using pass] using all.2.2
  · intro all
    refine ⟨?_,?_,?_⟩
    · cases h : a 0
      · exact Or.inl rfl
      · exact Or.inr (all 0 h)
    · cases h : a 1
      · exact Or.inl rfl
      · exact Or.inr (all 1 h)
    · cases h : a 2
      · exact Or.inl rfl
      · exact Or.inr (all 2 h)

theorem links_eval (a : Nat → Bool) :
    links.eval a = true ↔ ∀ i : Fin 3, a (i.val+3) = true → a 7 = true := by
  have form : links.eval a = true ↔
      (a 3 = false ∨ a 7 = true) ∧ (a 4 = false ∨ a 7 = true) ∧ (a 5 = false ∨ a 7 = true) := by
    simp [links,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  rw [form]
  constructor
  · intro all i pass
    have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases slots with h | h | h
    · simpa [show a 3 = true by simpa [h] using pass] using all.1
    · simpa [show a 4 = true by simpa [h] using pass] using all.2.1
    · simpa [show a 5 = true by simpa [h] using pass] using all.2.2
  · intro all
    refine ⟨?_,?_,?_⟩
    · cases h : a 3
      · exact Or.inl rfl
      · exact Or.inr (all 0 h)
    · cases h : a 4
      · exact Or.inl rfl
      · exact Or.inr (all 1 h)
    · cases h : a 5
      · exact Or.inl rfl
      · exact Or.inr (all 2 h)

theorem pivot_eval (a : Nat → Bool) : pivot.1.eval a = true ↔ ∃ i : Fin 3, a i.val = true := by
  simp only [pivot,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,Literal.eval]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,by simpa using h⟩
    · exact ⟨1,by simpa using h⟩
    · exact ⟨2,by simpa using h⟩
  · rintro ⟨i,h⟩
    have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases slots with eq | eq | eq
    · exact Or.inl (by simpa [eq] using h)
    · exact Or.inr (Or.inl (by simpa [eq] using h))
    · exact Or.inr (Or.inr (by simpa [eq] using h))

def extend (p g : Bool) (a : Nat → Bool) (n : Nat) : Bool :=
  if n < 3 then p else if n < 6 then g else a (n-6)

theorem extend_shift (p g : Bool) (a : Nat → Bool) : extend p g a ∘ shift = a := by
  funext n
  simp [extend,shift,show ¬n+6 < 3 by omega]

theorem extend_pivot (p g : Bool) (a : Nat → Bool) (i : Fin 3) : extend p g a i.val = p := by
  simp [extend,i.isLt]

theorem extend_guard (p g : Bool) (a : Nat → Bool) (i : Fin 3) : extend p g a (i.val+3) = g := by
  simp [extend,show ¬i.val+3 < 3 by omega,show i.val+3 < 6 by omega]

theorem formula_sat_iff (f : CNF Nat) : (formula f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    simp only [formula,rows,rest,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true_iff] at model
    obtain ⟨i,on⟩ := (pivot_eval a).mp model.2.1
    have small := (binary_eval a).mp model.1 i on
    have active := (links_eval a).mp model.2.2.1 i small
    exact (AffinePeriodHardness.query_guard_true_iff f).mp
      ⟨a ∘ shift,(body_eval f a) ▸ model.2.2.2,active⟩
  · intro sat
    obtain ⟨a,model,guard⟩ := (AffinePeriodHardness.query_guard_true_iff f).mpr sat
    let b := extend true true a
    have active : b 7 = true := by simpa [b,extend] using guard
    refine ⟨b,?_⟩
    simp only [formula,rows,rest,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true_iff]
    refine ⟨(binary_eval b).mpr (fun i _ => extend_guard true true a i), (pivot_eval b).mpr
      ⟨0,extend_pivot true true a 0⟩,(links_eval b).mpr (fun _ _ => active),?_⟩
    rw [body_eval,extend_shift]
    exact model

theorem binary_width : ∀ r ∈ binary, r.length = 2 := by
  intro r used
  simp only [binary,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

theorem links_width {r : Clause Nat} (used : r ∈ links) : r.length = 3 := by
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

theorem rest_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ rest f) : r.length = 3 :=
  (List.mem_append.mp used).elim links_width body_width

theorem rows_width {f : CNF Nat} {r : Clause Nat} (used : r ∈ rows f) : r.length = 3 := by
  rcases List.mem_cons.mp used with rfl | later
  · rfl
  · exact rest_width later

theorem formula_width (f : CNF Nat) : ∀ r ∈ formula f, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with h | h
  · exact (binary_width _ h).le.trans (by decide)
  · exact (rows_width h).le

theorem split_core (f : CNF Nat) : BinaryAffine.binaryCore (formula f) = binary := by
  unfold BinaryAffine.binaryCore formula
  rw [List.filter_append,List.filter_eq_self.mpr]
  · have no : (rows f).filter (fun r => decide (r.length ≤ 2)) = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [rows_width hr])
    simp [no]
  · intro r hr
    simp [binary_width _ hr]

theorem split_rows (f : CNF Nat) : ChoicePath.remaining (formula f) = rows f := by
  unfold ChoicePath.remaining formula
  have keep : (rows f).filter (fun r => decide (2 < r.length)) = rows f :=
    List.filter_eq_self.mpr (fun r hr => by simp [rows_width hr])
  rw [List.filter_append,keep]
  have no : binary.filter (fun r => decide (2 < r.length)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [binary_width _ hr])
  simp [no]

theorem binary_sat : binary.Satisfiable :=
  ⟨fun _ => false,(binary_eval _).mpr (by simp)⟩

theorem rows_scope (f : CNF Nat) : ChoiceLeaf.Scoped (boundary (formula f)) (rows f) := by
  intro r hr l hl
  exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,l.2,hl⟩))

theorem source_eq (f : CNF Nat) :
    source f = ChoicePair.start (BinaryAffine.summary binary (boundary (formula f))) (rows f) := by
  simp [source,BinaryAffine.setup,split_core,split_rows]

theorem source_sat_iff (f : CNF Nat) : Model (source f) ↔ f.Satisfiable := by
  rw [source_eq]
  exact (ChoicePair.start_exact (fun r hr => (binary_width r hr).le) binary_sat (rows_scope f)).trans
    ((show ChoiceLeaf.Models binary (rows f) ↔ (formula f).Satisfiable by
      simp only [ChoiceLeaf.Models,CNF.Satisfiable,formula,CNF.eval_append,Bool.and_eq_true_iff]).trans
    (formula_sat_iff f))

end CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier

#print axioms CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier.source_sat_iff
