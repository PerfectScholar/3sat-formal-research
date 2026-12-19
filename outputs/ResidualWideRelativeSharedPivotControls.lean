import ResidualWideRelativeSharedPivot

namespace CanonicalResidual.WideRelativeCompletion.SharedPivot.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open ScopeConsistency (Word)
open Entry (word)

private abbrev Batch := Entry.Exterior.Batch
private abbrev Report := Entry.Exterior.Report

def portsL : List Nat := [0,1,2]
def portsR : List Nat := [3,4,5]

def hardRows : List Word :=
  [[true,false,false],[false,true,false],[false,false,true],[false,true,true]]

def report (base : CNF Nat) (ports : List Nat) : Report :=
  let feasible := ProjectedPins.projection base ports
  (ports,feasible,feasible.filter fun pins => hardRows.contains (word pins))

def build (base : CNF Nat) : Batch := (base,[report base portsL, report base portsR])

theorem build_ready {base : CNF Nat} (thin : ProjectedPins.Binary base) :
    Entry.Exterior.Ready (build base) := by
  refine ⟨thin,?_⟩
  intro r used
  simp only [build,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;>
    exact ⟨fun _ => Iff.rfl,fun _ listed => (List.mem_filter.mp listed).1⟩

def equals (v w : Nat) : CNF Nat := [[(v,true),(w,false)],[(v,false),(w,true)]]

def tied : Batch := build (equals 0 6 ++ equals 3 6)
def separate : Batch := build []

theorem tied_ready : Entry.Exterior.Ready tied := by
  apply build_ready
  intro c used
  simp only [equals,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> decide

theorem separate_ready : Entry.Exterior.Ready separate :=
  build_ready (by intro _ h; exact (List.not_mem_nil h).elim)

private def exampleAssignment (v : Nat) : Bool := v == 0 || v == 3 || v == 6

theorem tied_model : ∃ a,Entry.Exterior.Model tied a := by
  have outside : tied.1.eval exampleAssignment = true := by decide
  refine ⟨exampleAssignment,outside,?_⟩
  intro r included
  change r ∈ [report tied.1 portsL,report tied.1 portsR] at included
  simp only [List.mem_cons,List.not_mem_nil,or_false] at included
  rcases included with rfl | rfl
  · exact List.mem_filter.mpr
      ⟨(ProjectedPins.projection_exact tied_ready.1 portsL _).mpr ⟨exampleAssignment,outside,rfl⟩,by decide⟩
  · exact List.mem_filter.mpr
      ⟨(ProjectedPins.projection_exact tied_ready.1 portsR _).mpr ⟨exampleAssignment,outside,rfl⟩,by decide⟩

/-- info: (8, 8, 4, 4, true) -/
#guard_msgs in
#eval ((report tied.1 portsL).2.1.length, (report tied.1 portsR).2.1.length,
  (report tied.1 portsL).2.2.length, (report tied.1 portsR).2.2.length,
  (Entry.assemble tied).isNone)

/-- info: (true, true, true) -/
#guard_msgs in
#eval ((names tied).contains 6,(forPivot tied 6).isSome,(pick separate).isNone)

end CanonicalResidual.WideRelativeCompletion.SharedPivot.Controls
