import ResidualPairProjectionSharing

/-! Four guarded copies of each clause yield a family with complete phase sharing. -/
namespace CanonicalResidual.PairProjection

open Cslib.Logic.PL

def guardedRow (r : Clause Nat) : CNF Nat :=
  [(0,false)::(1,false)::r,(0,false)::(1,true)::r,(0,true)::(1,false)::r,(0,true)::(1,true)::r]

def guarded (f : CNF Nat) : Input := (f.flatMap guardedRow,(0,1))

def Away (f : CNF Nat) : Prop := ∀ r ∈ f, ∀ l ∈ r, l.1 ≠ 0 ∧ l.1 ≠ 1

private theorem guarded_touch (f : CNF Nat) (r : Clause Nat) (used : r ∈ (guarded f).1) :
    touches (guarded f).2 r = true := by
  obtain ⟨s,_,formed⟩ := List.mem_flatMap.mp used
  simp only [guardedRow,List.mem_cons,List.not_mem_nil,or_false] at formed
  rcases formed with rfl | rfl | rfl | rfl <;> simp [guarded,touches]

private theorem restrict_append (f g : CNF Nat) (v : Nat) (b : Bool) :
    CNF.restrict (f ++ g) v b = f.restrict v b ++ g.restrict v b := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem guard_row (r : Clause Nat) (away : ∀ l ∈ r, l.1 ≠ 0 ∧ l.1 ≠ 1) (x y : Bool) :
    ((guardedRow r).restrict 0 x).restrict 1 y = [r] := by
  have no0 (b : Bool) : (0,b) ∉ r := fun h => (away _ h).1 rfl
  have no1 (b : Bool) : (1,b) ∉ r := fun h => (away _ h).2 rfl
  cases x <;> cases y <;> simp [guardedRow,CNF.restrict,no0,no1]
  · exact fun v h => ⟨(away (v,true) h).2,(away (v,true) h).1⟩
  · exact fun v => ⟨fun h => (away (v,false) h).2,fun h => (away (v,true) h).1⟩
  · exact fun v => ⟨fun h => (away (v,false) h).1,fun h => (away (v,true) h).2⟩
  · exact fun v h => ⟨(away (v,false) h).2,(away (v,false) h).1⟩

theorem guarded_phase (f : CNF Nat) (away : Away f) (x y : Bool) : phase (guarded f) x y = f := by
  have all : localRows (guarded f) = (guarded f).1 := List.filter_eq_self.mpr (guarded_touch f)
  unfold phase
  rw [all]
  clear all
  change CNF.restrict (CNF.restrict (f.flatMap guardedRow) 0 x) 1 y = f
  induction f with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.flatMap_cons,restrict_append,guard_row r (away r List.mem_cons_self) x y]
    rw [ih (fun c used => away c (List.mem_cons_of_mem _ used))]
    rfl

theorem guarded_counts (f : CNF Nat) (away : Away f) :
    (sharedProject (guarded f)).length = f.length ∧ (project (guarded f)).length = f.length^4 := by
  have none : outsideRows (guarded f) = [] := List.filter_eq_nil_iff.mpr
    (fun r used => by simp [guarded_touch f r used])
  simpa only [none,List.length_nil,Nat.zero_add] using same_phase_count _ f (guarded_phase f away)

end CanonicalResidual.PairProjection

#print axioms CanonicalResidual.PairProjection.guarded_counts
