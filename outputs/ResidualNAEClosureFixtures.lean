import ResidualConsequenceClosure

/-! Short incidence cycles can allow affine contradictions even if the first probe declines. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL Cslib.Complexity ConsequenceClosure
open AffineCertificate (certifies)

def fanoTriples : List (List Nat) :=
  [[1,2,3],[1,4,5],[1,6,7],[2,4,6],[2,5,7],[3,4,7],[3,5,6]]

def fano : CNF Nat :=
  fanoTriples.flatMap fun vs => [vs.map (·,true),vs.map (·,false)]

private def oppositeUnits : XORSAT.System := [⟨[1],false⟩,⟨[1],true⟩]

set_option maxRecDepth 12000 in
theorem fano_probe_declines : Probe.scan 2 fano = false := by decide

private theorem opposite_certified :
    oppositeUnits ⊆ inferred (prepare fano).2.2 ((prepare fano).1 ++ []) := by
  have all : oppositeUnits.all (fun e => decide (e.vars.length ≤ 3) &&
      e.vars.all (fun v => decide (v ∈ fano.distinctVars)) &&
      AffineScopes.checked fano e) = true := by decide
  intro e he
  obtain ⟨shape,proof⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all e he)
  obtain ⟨width,live⟩ := Bool.and_eq_true_iff.mp shape
  exact List.mem_filter.mpr ⟨equation_offered (of_decide_eq_true width)
    (fun v hv => of_decide_eq_true (List.all_eq_true.mp live v hv)),by
      change AffineScopes.checked (fano ++ []) e = true
      simpa only [List.append_nil] using proof⟩

theorem fano_affine_rejects_first : ([] : Clause Nat) ∈ atRound (prepare fano) 1 := by
  rw [atRound_succ]
  exact step_affine (row_offered (by simp) (by simp))
    (affineImplies_mono opposite_certified (by decide : affineImplies oppositeUnits [] = true))

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.fano_probe_declines
#print axioms CanonicalResidual.NAE.fano_affine_rejects_first
