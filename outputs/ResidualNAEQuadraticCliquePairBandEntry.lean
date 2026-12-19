import ResidualNAEQuadraticCliquePairBandEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Iteration (Feasible)

set_option maxHeartbeats 2300000

def scale (rows : List Coupling) : Int :=
  (((rows.map (fun r => r.2.natAbs)).foldl max 0 / 9 : Nat) : Int)

def lockCandidates (k : Int) (rows : List Coupling) : List Key :=
  (rows.filter (fun r => r.2 == -(9*k))).map Prod.fst

def negative (rows : List Coupling) (p q : Key) : Bool :=
  decide (TwoClasses.lookupWeight rows p.1 q.1 < 0)

def align (rows : List Coupling) (pivot p : Key) : Key :=
  if negative rows pivot p then (p.2,p.1) else p

def inferBand (rows : List Coupling) (ps : List Key) : List Key :=
  ps.filter (fun p => ps.any (fun q => (p != q) && negative rows p q))

abbrev Frame := Int × List Key × List Key

def proposal (k : Int) (rows : List Coupling) (ps : List Key) (pivot : Key) : Frame :=
  let oriented := ps.map (align rows pivot)
  (k,oriented,inferBand rows oriented)

def frameCheck (f : Frame) : Bool :=
  let vs := endpoints f.2.1
  decide (0 < f.1) && (vs.length == vs.eraseDups.length) &&
    decide ((f.2.1.filter f.2.2.contains).length ≤ 8)

def differenceRows (rows template : List Coupling) : List Coupling :=
  (Budget.normalize (0,rows ++ template.map (fun r => (r.1,-r.2)))).2

def carriersCheck (ps : List Key) (rows : List Coupling) : Bool :=
  let keep := ps.map (keeper rows)
  rows.all (fun r => keep.contains r.1.1 && keep.contains r.1.2)

def validate (e : Energy) (f : Frame) : Option Energy :=
  if frameCheck f then
    let fixed := scaffold f.1 f.2.1 f.2.2
    let rest := differenceRows e.2 fixed
    let rebuilt := Budget.normalize (e.1,fixed ++ rest)
    if carriersCheck f.2.1 rest && sameEnergyCheck e rebuilt then
      some (e.1+9*f.1*(f.2.1.length : Int),rest)
    else none
  else none

def recover (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  let k := scale c.2
  let ps := lockCandidates k c.2
  ps.findSome? (fun pivot => validate c (proposal k c.2 ps pivot))

def precondition (e : Energy) : Energy := (recover e).getD e

private theorem feasible_same {e f : Energy} (same : SameEnergy e f) : Feasible e ↔ Feasible f := by
  apply exists_congr
  intro a
  rw [same.1,show energyCost a e.2 = energyCost a f.2 from (same.2.map _).sum_eq]

theorem validate_exact {e : Energy} {f : Frame} {r : Energy} (canon : Fixed.Canonical e.2)
    (hit : validate e f = some r) : Feasible r ↔ Feasible e := by
  let ps := f.2.1
  let bs := f.2.2
  let fixed := scaffold f.1 ps bs
  let rest := differenceRows e.2 fixed
  let rebuilt := Budget.normalize (e.1,fixed ++ rest)
  let out : Energy := (e.1+9*f.1*(ps.length : Int),rest)
  change (if frameCheck f then (if carriersCheck ps rest && sameEnergyCheck e rebuilt then some out else none)
    else none) = some r at hit
  have good : frameCheck f = true := by
    cases h : frameCheck f
    · simp only [h,Bool.false_eq_true,ite_false] at hit
      cases hit
    · rfl
  have check : (carriersCheck ps rest && sameEnergyCheck e rebuilt) = true := by
    rw [ite_eq_left good] at hit
    cases h : carriersCheck ps rest && sameEnergyCheck e rebuilt
    · simp only [h,Bool.false_eq_true,ite_false] at hit
      cases hit
    · rfl
  rw [ite_eq_left good,ite_eq_left check] at hit
  have eq := Option.some.inj hit
  have data := Bool.and_eq_true_iff.mp check
  have same := (same_energy_check_exact canon).mp data.2
  have carry (r : Coupling) (hr : r ∈ rest) :
      r.1.1 ∈ ps.map (keeper rest) ∧ r.1.2 ∈ ps.map (keeper rest) := by
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp data.1 r hr)
    exact ⟨List.contains_iff_mem.mp both.1,List.contains_iff_mem.mp both.2⟩
  have limits := Bool.and_eq_true_iff.mp good
  have kpos : 0 < f.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp limits.1).1
  have size : (ps.filter bs.contains).length ≤ 8 := of_decide_eq_true limits.2
  have nd : (endpoints ps).Nodup := by
    have equal : (endpoints ps).length = (endpoints ps).eraseDups.length :=
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp limits.1).2
    have same := (List.eraseDups_sublist (endpoints ps)).eq_of_length equal.symm
    exact same ▸ List.nodup_eraseDups _
  have small : Feasible (e.1,fixed ++ rest) ↔ Feasible out :=
    scaffold_delete_exact f.1 e.1 ps bs rest kpos.le size nd carry
  exact eq ▸ (small.symm.trans ((Budget.normalize_feasible _).symm.trans (feasible_same same).symm))

theorem recover_exact {e r : Energy} (hit : recover e = some r) : Feasible r ↔ Feasible e := by
  obtain ⟨p,_,h⟩ := List.exists_of_findSome?_eq_some hit
  exact (validate_exact (Fixed.normalize_canonical e) h).trans (Budget.normalize_feasible e)

theorem precondition_exact (e : Energy) : Feasible (precondition e) ↔ Feasible e := by
  cases h : recover e with
  | none => simp [precondition,h]
  | some r => simpa [precondition,h] using recover_exact h

#print axioms validate_exact
#print axioms recover_exact
#print axioms precondition_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
