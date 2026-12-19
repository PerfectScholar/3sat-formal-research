import ResidualNAEQuadraticParityCoreSignedCliqueCharge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

/-- The exact lower-bound surface is a single signed cardinality constraint. -/
theorem tight_iff (a : Nat→Bool) (ls : Vertices) (live : 0<ls.length) :
    Trace.badCount (badPin a) (cliquePins ls)=cliqueFloor ls.length↔|tally a ls|≤1 := by
  let n := ls.length
  let k := Trace.badCount (badPin a) (cliquePins ls)
  have low : cliqueFloor n≤k := clique_lower a ls live
  have sq : (4:Int)*(k:Int)+2*(n:Int)=(n:Int)^2+(tally a ls)^2 := clique_square a ls
  have pred : (n-1)^2+2*n=n^2+1 := by
    have grow : n-1+1=n := Nat.sub_add_cancel (by omega)
    nlinarith only [grow]
  have cast : ((n-1:Nat):Int)^2+2*(n:Int)=(n:Int)^2+1 := by exact_mod_cast pred
  change k=cliqueFloor n↔_
  rw [←sq_le_one_iff_abs_le_one]
  constructor
  · intro exactCost
    have bound : 4*k≤(n-1)^2 := by
      rw [exactCost]
      unfold cliqueFloor
      omega
    have b : (4:Int)*(k:Int)≤((n-1:Nat):Int)^2 := by exact_mod_cast bound
    omega
  · intro balanced
    have b : (4:Int)*(k:Int)≤((n-1:Nat):Int)^2 := by omega
    have bound : 4*k≤(n-1)^2 := by exact_mod_cast b
    unfold cliqueFloor at *
    omega

/-- Even duplicate capacity rows cannot weaken the signed balance required for exact payment. -/
theorem exact_charge_requires_balance (a : Nat→Bool) {cs : Capacities} {ls : Vertices}
    (width : 4≤ls.length) (nd : (cliquePins ls).Nodup) (sub : cliquePins ls⊆cs.map Prod.fst) :
    (cs.filter (fun r=>(cliquePins ls).contains r.1 && badPin a r.1)).length=cliqueFloor ls.length ↔
    |tally a ls|≤1 ∧ (cs.filter (fun r=>(cliquePins ls).contains r.1 && badPin a r.1)).length=
      Trace.badCount (badPin a) (cliquePins ls) := by
  have l := clique_lower a ls (by omega)
  have c := selected_count_le (badPin a) nd sub
  rw [←tight_iff a ls (by omega)]
  omega

#print axioms tight_iff
#print axioms exact_charge_requires_balance

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique

