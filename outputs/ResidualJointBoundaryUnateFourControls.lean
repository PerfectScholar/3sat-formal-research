import ResidualJointBoundaryUnateFourNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.Controls

open Cslib.Logic.PL

def a : Clause Nat := [(0,true),(1,false)]
def b : Clause Nat := [(2,false),(3,true)]
def c : Clause Nat := [(4,true),(5,false)]
def d : Clause Nat := [(6,false),(7,true)]

def complete : CNF Nat := [a++c,a++d,b++c,b++d]
def missing : CNF Nat := [a++c,a++d,b++c]
def reordered : CNF Nat := [(b++d).reverse,(a++d).reverse,a++c,b++c,a++c]
def inconsistent : CNF Nat := [(0,false)::(a++c).tail,a++d,b++c,b++d]

theorem complete_accepts : ((compile complete).map List.length) = some 4 := by
  decide +kernel

theorem reordered_accepts : ((compile reordered).map List.length) = some 4 := by
  decide +kernel

theorem missing_rejects : compile missing = none := by
  decide +kernel

theorem missing_passes_shape : gate missing.flatten (normalized missing) = true := by
  decide +kernel

theorem same_names : complete.distinctVars.toFinset = missing.distinctVars.toFinset := by
  decide +kernel

theorem missing_needs_more_than_one {f : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ f,r.length ≤ 3) (meaning : RepresentsRelation f aux (fun a => missing.eval a = true)) :
    1 < aux.card := by
  by_contra! few
  have hit := (accepts_iff missing_passes_shape).mpr ⟨f,aux,few,width,meaning⟩
  rw [missing_rejects] at hit
  cases hit

theorem inconsistent_declines : compile inconsistent = none := by
  decide +kernel

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.Controls
