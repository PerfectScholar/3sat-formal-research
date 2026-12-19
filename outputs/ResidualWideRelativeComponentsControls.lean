import ResidualWideRelativeComponentsNative
import ResidualWideRelativeSharedPivotControls

namespace CanonicalResidual.WideRelativeCompletion.Components.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open Entry.Exterior (Batch Ready)
open SharedPivot.Controls (build build_ready separate portsL portsR hardRows report)

def linked : Batch := build [[(0,true),(3,true)]]

def nullaryReject : Batch := ([],[([],[[]],[])])

def deadExterior : Batch := ([[(9,true)],[(9,false)]],[])

theorem linked_ready : Ready linked := by
  apply build_ready
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  decide

def freeRows (ns : List Nat) : List (Clause Nat) :=
  ns.foldr ProjectedPins.children [[]]

theorem free_rows_exact {ns : List Nat} (unique : ns.Nodup) :
    freeRows ns = ProjectedPins.projection [] ns := by
  have thin : ProjectedPins.Binary ([] : CNF Nat) := by
    intro _ bad
    simp at bad
  induction ns with
  | nil => decide
  | cons v tail ih =>
    have tailUnique := List.nodup_cons.mp unique
    change ProjectedPins.children v (freeRows tail) =
      (ProjectedPins.children v (ProjectedPins.projection [] tail)).filter (ProjectedPins.viable [])
    rw [ih tailUnique.2]
    symm
    apply List.filter_eq_self.mpr
    intro row inRow
    have extend (b : Bool) {p : Clause Nat} (present : p ∈ ProjectedPins.projection [] tail) :
        ProjectedPins.viable [] ((v,b)::p) = true := by
      obtain ⟨a,_,rfl⟩ := (ProjectedPins.projection_exact thin tail p).mp present
      let assign (x : Nat) := if x = v then b else a x
      refine (ProjectedPins.viable_exact thin _).mpr ⟨assign,rfl,?_⟩
      intro l used
      rcases List.mem_cons.mp used with rfl | other
      · exact ite_eq_left rfl
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp other
        change (if x = v then b else a x) = a x
        exact ite_eq_right (fun eq : x = v => tailUnique.1 (eq ▸ hx))
    rcases List.mem_append.mp inRow with left | right
    · obtain ⟨p,used,rfl⟩ := List.mem_map.mp left
      exact extend false used
    · obtain ⟨p,used,rfl⟩ := List.mem_map.mp right
      exact extend true used

private def listedReport (ns : List Nat) : Entry.Exterior.Report :=
  (ns,freeRows ns,(freeRows ns).filter fun p => hardRows.contains (Entry.word p))

def listedSeparate : Batch := ([],[listedReport portsL,listedReport portsR])

theorem listed_separate_eq : listedSeparate = separate := by
  have left : portsL.Nodup := by decide
  have right : portsR.Nodup := by decide
  simp only [listedSeparate,separate,build,listedReport,report,free_rows_exact left,free_rows_exact right]

/-- info: ([0, 3, 3], [0, 6]) -/
#guard_msgs in
#eval ((blocks separate).map List.length,(blocks linked).map List.length)

/-- info: (true, some true) -/
#guard_msgs in
#eval ((Entry.assemble listedSeparate).isNone,solveParts 2 listedSeparate)

/-- info: (some false, some false) -/
#guard_msgs in
#eval (solveParts 2 nullaryReject,solveParts 2 deadExterior)

end CanonicalResidual.WideRelativeCompletion.Components.Controls
