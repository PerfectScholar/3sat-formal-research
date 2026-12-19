import ResidualUnitBankAdaptiveSharedGateMajorityPocketSparseClosureChain

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1300000
set_option maxRecDepth 3900

theorem one_pass_still_has_candidate : scheduled [0] (sweep [0] (Chain.source 0 5)) = [Chain.wire 1] := by
  rw [Chain.sweep_succ,Chain.exact_schedule]

theorem entire_chain_leaves_one_unit : close ([0],Chain.source 0 5) = [[(0,true)]] := by
  decide +kernel

def yesSource : CNF Nat := Chain.source 0 5 ++ [[(0,true)]]
def noSource : CNF Nat := Chain.source 0 5 ++ [[(0,false)]]
def probe : Pair := ((20,true),(21,true))

theorem positive_decided : answer (yesSource,probe) = some true := by decide +kernel
theorem negative_decided : answer (noSource,probe) = some false := by decide +kernel

def wider : CNF Nat := [[(0,true),(1,true),(9,true)],[(9,false),(2,true),(3,true)]]
def boundary : Clause Nat := [(0,true),(1,true),(2,true),(3,true)]

theorem four_literal_projection : close ([0,1,2,3],wider) = [boundary] := by decide +kernel

theorem exact_boundary_needs_four (g : CNF Nat) (exact_ : ∀ a : Nat → Bool,g.eval a = boundary.eval a) :
    ∃ r ∈ g,4 ≤ r.length := by
  classical
  let zero : Nat → Bool := fun _ => false
  have no : ¬ g.eval zero = true := by rw [exact_]; simp [boundary,zero,Clause.eval_cons,Literal.eval]
  simp only [CNF.eval_eq_true_iff,not_forall] at no
  obtain ⟨r,used,miss⟩ := no
  have all : [0,1,2,3] ⊆ r.map Prod.fst := by
    intro v hv
    let one : Nat → Bool := fun w => w == v
    have lit : (v,true) ∈ boundary := by simpa [boundary] using hv
    have yes : boundary.eval one = true := (Clause.eval_eq_true_iff ..).mpr ⟨_,lit,by simp [one]⟩
    obtain ⟨l,inside,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp
      ((exact_ one).trans yes) r used)
    have eq : l.1 = v := by
      by_contra other
      have unchanged : one l.1 = zero l.1 := by simp [one,zero,other]
      exact miss ((Clause.eval_eq_true_iff ..).mpr ⟨l,inside,unchanged.symm.trans truth⟩)
    exact List.mem_map.mpr ⟨l,inside,eq⟩
  refine ⟨r,used,?_⟩
  have nd : ([0,1,2,3] : List Nat).Nodup := by decide
  simpa using nd.length_le_of_subset all

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure.Controls
