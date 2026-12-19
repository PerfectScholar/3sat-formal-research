import ResidualPairThreeBoundaryProfile

/-! A three-literal clause on four names excludes an edge of the Boolean cube. -/
namespace CanonicalResidual.PairProjection.FourBoundary

open Cslib.Logic.PL

set_option maxHeartbeats 1550000

abbrev Border := Nat × Nat × Nat × Nat
abbrev Phase := Bool × Bool × Bool × Bool
abbrev Axis := Bool × Bool

def axes : List Axis := [(false,false),(false,true),(true,false),(true,true)]

theorem mem_axes (d : Axis) : d ∈ axes := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> decide

def phases : List Phase :=
  [false,true].flatMap fun b => CanonicalResidual.ProjectionWidth.RelativeBorder.phases.map (b, ·)

theorem mem_phases (s : Phase) : s ∈ phases := by
  obtain ⟨b,t⟩ := s
  exact List.mem_flatMap.mpr ⟨b,by cases b <;> decide,
    List.mem_map_of_mem (CanonicalResidual.ProjectionWidth.RelativeBorder.mem_phases t)⟩

def coordinate {A : Type} (e : A × A × A × A) : Axis → A
  | (false,false) => e.1
  | (false,true) => e.2.1
  | (true,false) => e.2.2.1
  | (true,true) => e.2.2.2

def names (e : Border) : List Nat := [e.1,e.2.1,e.2.2.1,e.2.2.2]

theorem names_axes (e : Border) : names e = axes.map (coordinate e) := rfl

private theorem phase_ext {s t : Phase} (eq : ∀ d,coordinate s d = coordinate t d) : s = t :=
  Prod.ext (eq (false,false)) (Prod.ext (eq (false,true)) (Prod.ext (eq (true,false)) (eq (true,true))))

def phaseOf (e : Border) (a : Nat → Bool) : Phase := (a e.1,a e.2.1,a e.2.2.1,a e.2.2.2)

theorem coordinate_phaseOf (e : Border) (a : Nat → Bool) (d : Axis) :
    coordinate (phaseOf e a) d = a (coordinate e d) := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> rfl

def assignment (e : Border) (s : Phase) (v : Nat) : Bool :=
  if v == e.1 then s.1 else if v == e.2.1 then s.2.1 else
    if v == e.2.2.1 then s.2.2.1 else (v == e.2.2.2) && s.2.2.2

theorem assignment_coordinate {e : Border} (different : (names e).Nodup) (s : Phase) (d : Axis) :
    assignment e s (coordinate e d) = coordinate s d := by
  simp only [names,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,
    not_or] at different
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd,_⟩ := different
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> simp [coordinate,assignment,Ne.symm ab,Ne.symm ac,Ne.symm ad,
    Ne.symm bc,Ne.symm bd,Ne.symm cd]

theorem assignment_phase {e : Border} (different : (names e).Nodup) (s : Phase) :
    phaseOf e (assignment e s) = s :=
  phase_ext fun d => (coordinate_phaseOf ..).trans (assignment_coordinate different s d)

def flip (s : Phase) : Axis → Phase
  | (false,false) => (!s.1,s.2)
  | (false,true) => (s.1,!s.2.1,s.2.2)
  | (true,false) => (s.1,s.2.1,!s.2.2.1,s.2.2.2)
  | (true,true) => (s.1,s.2.1,s.2.2.1,!s.2.2.2)

theorem coordinate_flip (s : Phase) (d j : Axis) :
    coordinate (flip s d) j = if j = d then !coordinate s j else coordinate s j := by
  obtain ⟨a,b⟩ := d
  obtain ⟨c,d⟩ := j
  cases a <;> cases b <;> cases c <;> cases d <;> simp [flip,coordinate]

def edge (e : Border) (s : Phase) (d : Axis) : Clause Nat :=
  (axes.filter fun j => j != d).map fun j => (coordinate e j,!coordinate s j)

theorem edge_length (e : Border) (s : Phase) (d : Axis) : (edge e s d).length = 3 := by
  obtain ⟨a,b⟩ := d
  cases a <;> cases b <;> rfl

theorem edge_scope {e : Border} {s : Phase} {d : Axis} {l : Literal Nat}
    (seen : l ∈ edge e s d) : l.1 ∈ names e := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp seen
  rw [names_axes]
  exact List.mem_map_of_mem (List.mem_filter.mp hj).1

theorem edge_false (e : Border) (s : Phase) (d : Axis) (a : Nat → Bool) :
    (edge e s d).eval a = false ↔ phaseOf e a = s ∨ phaseOf e a = flip s d := by
  have check : (edge e s d).eval a = false ↔ ∀ j, j ≠ d →
      coordinate (phaseOf e a) j = coordinate s j := by
    rw [Clause.eval_eq_false_iff]
    constructor
    · intro h j away
      have seen : (coordinate e j,!coordinate s j) ∈ edge e s d :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_axes j,by simp [away]⟩)
      simpa [coordinate_phaseOf] using h _ seen
    · intro h l used
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
      have away : j ≠ d := by simpa using (List.mem_filter.mp hj).2
      simpa [coordinate_phaseOf] using h j away
  rw [check]
  constructor
  · intro side
    by_cases same : coordinate (phaseOf e a) d = coordinate s d
    · apply Or.inl
      apply phase_ext
      intro j
      by_cases h : j = d
      · simpa [h] using same
      · exact side j h
    · apply Or.inr
      apply phase_ext
      intro j
      rw [coordinate_flip]
      by_cases h : j = d
      · subst j
        rw [ite_eq_left rfl]
        cases x : coordinate (phaseOf e a) d <;> cases y : coordinate s d <;> simp_all
      · exact (side j h).trans (ite_eq_right h).symm
  · rintro (same | same) j away
    · rw [same]
    · simp [same,coordinate_flip,away]

def neighbor (good : List Phase) (s : Phase) : Option Axis :=
  axes.find? fun d => !good.contains (flip s d)

def offer (good bad : List Phase) : Bool :=
  bad.all fun s => !good.contains s && (neighbor good s).isSome

def compile (e : Border) (good bad : List Phase) : Option (CNF Nat) :=
  if offer good bad then some (bad.map fun s => edge e s ((neighbor good s).getD (false,false)))
  else none

theorem compile_shape {e : Border} {good bad : List Phase} {out : CNF Nat}
    (found : compile e good bad = some out) :
    out.length = bad.length ∧ ∀ r ∈ out,r.length = 3 ∧ ∀ l ∈ r,l.1 ∈ names e := by
  unfold compile at found
  split at found
  · cases Option.some.inj found
    refine ⟨by simp,?_⟩
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨edge_length ..,fun _ hl => edge_scope hl⟩
  · contradiction

theorem compile_good_and_bad {e : Border} {good bad : List Phase} {out : CNF Nat}
    (found : compile e good bad = some out) (a : Nat → Bool) :
    (phaseOf e a ∈ good → out.eval a = true) ∧ (phaseOf e a ∈ bad → out.eval a = false) := by
  unfold compile at found
  split at found
  · rename_i checked
    cases Option.some.inj found
    have selected (s : Phase) (hs : s ∈ bad) :
        s ∉ good ∧ flip s ((neighbor good s).getD (false,false)) ∉ good := by
      have h := List.all_eq_true.mp checked s hs
      rw [Bool.and_eq_true] at h
      cases hn : neighbor good s with
      | none => simp [hn] at h
      | some d =>
        have away := List.find?_some hn
        simpa [hn] using And.intro h.1 away
    constructor
    · intro goodHere
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      apply Bool.eq_true_of_not_eq_false
      intro failed
      rcases (edge_false ..).mp failed with eq | eq
      · exact (selected s hs).1 (eq ▸ goodHere)
      · exact (selected s hs).2 (eq ▸ goodHere)
    · intro badHere
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      have seen := (CNF.eval_eq_true_iff ..).mp accepted _
        (List.mem_map_of_mem (f := fun s => edge e s ((neighbor good s).getD (false,false))) badHere)
      rw [(edge_false ..).mpr (.inl rfl)] at seen
      contradiction
  · contradiction

theorem obstruction {e : Border} {good bad : List Phase} {s : Phase}
    (different : (names e).Nodup) (required : s ∈ bad) (adjacent : ∀ d,flip s d ∈ good)
    {f : CNF Nat} (scope : ∀ r ∈ f, r.length ≤ 3)
    (keeps : ∀ a,phaseOf e a ∈ good → f.eval a = true) :
    ¬ ∀ a, phaseOf e a ∈ bad → f.eval a = false := by
  intro rejects
  have failed := rejects (assignment e s) (by simpa [assignment_phase different] using required)
  have someFalse : ∃ r ∈ f,r.eval (assignment e s) = false := by
    by_contra! h
    have yes := (CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_not_eq_false (h r hr))
    simp [failed] at yes
  obtain ⟨r,hr,failedRow⟩ := someFalse
  have absent : ∃ d, coordinate e d ∉ r.map Prod.fst := by
    by_contra! all
    have subset : names e ⊆ r.map Prod.fst := by
      rw [names_axes]
      intro v hv
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hv
      exact all d
    have large := different.length_le_of_subset subset
    have small := scope r hr
    simp [names] at large
    omega
  obtain ⟨d,absent⟩ := absent
  have stillFalse : r.eval (assignment e (flip s d)) = false := by
    apply (Clause.eval_eq_false_iff ..).mpr
    intro l hl
    have avoid : l.1 ≠ coordinate e d := fun h => absent (h ▸ List.mem_map_of_mem hl)
    have same : assignment e (flip s d) l.1 = assignment e s l.1 := by
      obtain ⟨a,b⟩ := d
      cases a <;> cases b <;> simp only [coordinate] at avoid
      · simp [assignment,flip,avoid]
      · simp [assignment,flip,avoid]
      · simp [assignment,flip,avoid]
      · have miss : (l.1 == e.2.2.2) = false := by simpa using avoid
        simp [assignment,flip,miss]
    rw [same]
    exact (Clause.eval_eq_false_iff ..).mp failedRow l hl
  have other := keeps (assignment e (flip s d)) (by simpa [assignment_phase different] using adjacent d)
  have yes := (CNF.eval_eq_true_iff ..).mp other r hr
  simp [stillFalse] at yes

theorem decline_has_witness {e : Border} {good bad : List Phase}
    (disjoint : ∀ s ∈ bad,s ∉ good) (declined : compile e good bad = none) :
    ∃ s ∈ bad,∀ d,flip s d ∈ good := by
  by_contra! absent
  have accepted : offer good bad = true := List.all_eq_true.mpr (fun s hs => by
    obtain ⟨d,away⟩ := absent s hs
    have hit : (neighbor good s).isSome = true := by
      cases h : neighbor good s with
      | some a => rfl
      | none =>
        have all := List.find?_eq_none.mp h d (mem_axes d)
        simp [away] at all
    simp [disjoint s hs,hit])
  simp [compile,accepted] at declined

end CanonicalResidual.PairProjection.FourBoundary
