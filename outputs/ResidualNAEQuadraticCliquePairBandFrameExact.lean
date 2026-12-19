import ResidualNAEQuadraticCliquePairBandDiscovery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Iteration (evalInteger)
open Recover

set_option maxHeartbeats 2400000

private theorem scores_perm {xs ys : List Coupling} (p : xs.Perm ys) (a : Nat → Bool) :
    evalInteger xs a = evalInteger ys a := (p.map _).sum_eq

private theorem keeper_perm {xs ys : List Coupling} (p : xs.Perm ys) (q : Key) :
    keeper xs q = keeper ys q := by
  have live : q.2 ∈ liveNames xs ↔ q.2 ∈ liveNames ys := by
    rw [Iteration.live_hit,Iteration.live_hit]
    exact exists_congr (fun _ => and_congr p.mem_iff Iff.rfl)
  unfold keeper
  simp only [List.contains_iff_mem,live]

theorem validate_recovers_frame {e : Energy} {f : Frame} {rows : List Coupling}
    (ec : Fixed.Canonical e.2) (rc : Fixed.Canonical rows)
    (frame : frameCheck f = true) (carriers : carriersCheck f.2.1 rows = true)
    (image : ∀ a, evalInteger e.2 a = evalInteger (scaffold f.1 f.2.1 f.2.2 ++ rows) a) :
    ∃ q, validate e f = some q ∧ SameEnergy q (e.1+9*f.1*(f.2.1.length : Int),rows) := by
  let fixed := scaffold f.1 f.2.1 f.2.2
  let neg := TripleBoundary.scaleRows (-1) fixed
  let d := Budget.normalize (0,e.2 ++ neg)
  let rest := differenceRows e.2 fixed
  have row_eq : rest = d.2 := by
    unfold rest differenceRows d neg TripleBoundary.scaleRows
    simp only [neg_mul,one_mul]
  have sub : SameEnergy d (0,rows) := by
    apply same_energy_of_scores (Fixed.normalize_canonical _) rc
    intro a
    change evalInteger (Budget.normalize (0,e.2 ++ neg)).2 a -
      (Budget.normalize (0,e.2 ++ neg)).1 = evalInteger rows a - 0
    rw [normalize_score,TripleBoundary.eval_append,image,TripleBoundary.eval_append]
    change evalInteger fixed a + evalInteger rows a + evalInteger neg a - 0 = evalInteger rows a - 0
    rw [show evalInteger neg a = -evalInteger fixed a by
      unfold neg
      rw [TripleBoundary.eval_scale]
      ring]
    ring
  have perm : rest.Perm rows := row_eq.symm ▸ sub.2
  have kept : f.2.1.map (keeper rest) = f.2.1.map (keeper rows) :=
    List.map_congr_left (fun p _ => keeper_perm perm p)
  have check : carriersCheck f.2.1 rest = true := by
    unfold carriersCheck at carriers ⊢
    rw [kept]
    exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp carriers r (perm.subset hr))
  let rebuilt := Budget.normalize (e.1,fixed ++ rest)
  have reconstructed : SameEnergy e rebuilt := by
    apply same_energy_of_scores ec (Fixed.normalize_canonical _)
    intro a
    rw [normalize_score,image,TripleBoundary.eval_append,TripleBoundary.eval_append,scores_perm perm a]
  have ok : sameEnergyCheck e rebuilt = true := (same_energy_check_exact ec).mpr reconstructed
  refine ⟨(e.1+9*f.1*(f.2.1.length : Int),rest),?_,rfl,perm⟩
  change (if frameCheck f then (if carriersCheck f.2.1 rest && sameEnergyCheck e rebuilt then
    some (e.1+9*f.1*(f.2.1.length : Int),rest) else none) else none) = _
  rw [frame,check,ok]
  rfl

theorem recover_finds_frame {e : Energy}
    (witness : let c := Budget.normalize e
     let k := scale c.2
     let ps := lockCandidates k c.2
     ∃ pivot ∈ ps, ∃ rows : List Coupling,
       let f := proposal k c.2 ps pivot
       Fixed.Canonical rows ∧ frameCheck f = true ∧ carriersCheck f.2.1 rows = true ∧
         (∀ a, evalInteger c.2 a = evalInteger (scaffold f.1 f.2.1 f.2.2 ++ rows) a)) :
    ∃ q, recover e = some q := by
  obtain ⟨p,used,rows,clean,frame,carried,score⟩ := witness
  obtain ⟨q,hit,_⟩ := validate_recovers_frame (Fixed.normalize_canonical e) clean frame carried score
  cases outcome : recover e with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have no := List.findSome?_eq_none_iff.mp outcome p used
    rw [hit] at no
    cases no

#print axioms validate_recovers_frame
#print axioms recover_finds_frame

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
