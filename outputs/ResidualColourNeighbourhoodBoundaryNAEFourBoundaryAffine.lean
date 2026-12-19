import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)

set_option maxRecDepth 19000
set_option maxHeartbeats 7200000

abbrev Spec := Phase × Bool

def zeroForm : Phase := (false,false,false)

def scalar (form b : Phase) : Bool :=
  ((form.1 && b.1) ^^ (form.2.1 && b.2.1)) ^^ (form.2.2 && b.2.2)

def accepts (r : Spec) (b : Phase) : Bool := scalar r.1 b == r.2

def rowCatalogue : List Spec := phases.flatMap (fun f => [(f,false),(f,true)])

theorem mem_catalogue (r : Spec) : r ∈ rowCatalogue := by
  refine List.mem_flatMap.mpr ⟨r.1,mem_phases _,?_⟩
  obtain ⟨v,b⟩ := r
  cases b <;> simp

def consequences (relation : List Phase) : List Spec :=
  rowCatalogue.filter (fun r => r != (zeroForm,false) && relation.all (accepts r))

def permitsAll (rows : List Spec) (b : Phase) : Bool := rows.all (fun r => accepts r b)

def exactTable (relation : List Phase) (rows : List Spec) : Bool :=
  phases.all (fun b => permitsAll rows b == relation.contains b)

def decode (relation : List Phase) : Option (List Spec) :=
  if relation.isEmpty then some [(zeroForm,true)] else
    let laws := consequences relation
    if exactTable relation laws then some laws else none

theorem decode_exact {relation : List Phase} {rows : List Spec} (found : decode relation = some rows)
    (b : Phase) : permitsAll rows b = true ↔ b ∈ relation := by
  cases h : relation.isEmpty
  · by_cases exact : exactTable relation (consequences relation) = true
    · have eq : consequences relation = rows := by simpa [decode,h,exact] using found
      subst rows
      have known := beq_iff_eq.mp (List.all_eq_true.mp exact b (mem_phases b))
      rw [known,List.contains_iff_mem]
    · simp [decode,h,exact] at found
  · have z : relation = [] := by simpa using h
    have eq : [(zeroForm,true)] = rows := by simpa [decode,z] using found
    subst relation
    subst rows
    simp [permitsAll,accepts,scalar,zeroForm]

theorem decode_rows_le {relation : List Phase} {rows : List Spec} (found : decode relation = some rows) :
    rows.length ≤ 16 := by
  cases h : relation.isEmpty
  · by_cases exact : exactTable relation (consequences relation) = true
    · have eq : consequences relation = rows := by simpa [decode,h,exact] using found
      subst rows
      exact (List.length_filter_le _ _).trans (show rowCatalogue.length ≤ 16 by decide)
    · simp [decode,h,exact] at found
  · have z : relation = [] := by simpa using h
    have eq : [(zeroForm,true)] = rows := by simpa [decode,z] using found
    subst rows
    decide

theorem decode_complete (relation : List Phase) (spec : List Spec)
    (represents : ∀ b, permitsAll spec b = true ↔ b ∈ relation) : ∃ rows, decode relation = some rows := by
  cases h : relation.isEmpty
  · have exact : exactTable relation (consequences relation) = true := by
      apply List.all_eq_true.mpr
      intro b _
      apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem,permitsAll,List.all_eq_true]
      constructor
      · intro full
        apply (represents b).mp
        apply List.all_eq_true.mpr
        intro r used
        by_cases trivial : r = (zeroForm,false)
        · simp [trivial,accepts,scalar,zeroForm]
        have applies : relation.all (accepts r) = true := by
          apply List.all_eq_true.mpr
          intro v hv
          exact List.all_eq_true.mp ((represents v).mpr hv) r used
        exact full r (List.mem_filter.mpr ⟨mem_catalogue r,by simp [trivial,applies]⟩)
      · intro yes r used
        have entailed : relation.all (accepts r) = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2).2
        exact List.all_eq_true.mp entailed b yes
    exact ⟨consequences relation,by simp [decode,h,exact]⟩
  · have z : relation = [] := by simpa using h
    exact ⟨[(zeroForm,true)],by simp [decode,z]⟩

def terms (p : Pins) (f : Phase) : Names :=
  (if (f.1 ^^ f.2.1) ^^ f.2.2 then [p.1] else []) ++
    (if f.1 then [p.2.1] else []) ++ (if f.2.1 then [p.2.2.1] else []) ++
    (if f.2.2 then [p.2.2.2] else [])

def equation (p : Pins) (r : Spec) : AffineEquation Nat := ⟨terms p r.1,r.2⟩

def render (p : Pins) (rows : List Spec) : XORSAT.System := rows.map (equation p)

theorem equation_exact (p : Pins) (r : Spec) (a : Nat → Bool) :
    (equation p r).Holds a ↔ accepts r (phase p a) = true := by
  obtain ⟨⟨i,j,k⟩,b⟩ := r
  cases i <;> cases j <;> cases k <;>
    cases h0 : a p.1 <;> cases h1 : a p.2.1 <;>
    cases h2 : a p.2.2.1 <;> cases h3 : a p.2.2.2 <;>
    simp [AffineEquation.Holds,equation,terms,accepts,scalar,phase,Bool.add_eq_xor,h0,h1,h2,h3] <;>
    cases b <;> decide

theorem render_exact (p : Pins) (rows : List Spec) (a : Nat → Bool) :
    (render p rows).Holds a ↔ permitsAll rows (phase p a) = true := by
  simp only [render,AffineSystem.Holds,List.forall_mem_map,permitsAll,List.all_eq_true,equation_exact]

theorem render_local {p : Pins} {rows : List Spec} {e : AffineEquation Nat} (used : e ∈ render p rows) :
    e.vars.length ≤ 4 ∧ e.vars ⊆ pinNames p := by
  obtain ⟨⟨⟨i,j,k⟩,b⟩,_,rfl⟩ := List.mem_map.mp used
  cases i <;> cases j <;> cases k <;>
    simp [equation,terms,pinNames,List.cons_subset]

#print axioms decode_exact
#print axioms decode_rows_le
#print axioms decode_complete
#print axioms equation_exact
#print axioms render_exact
#print axioms render_local

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine
