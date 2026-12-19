import ResidualHornSharedProductFactoredTransversalTriangleDualParityMass

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Query Covered worlds mem_worlds)
open ConditionalMass (surviving)
open OverlapPeel (Uses)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem dual_padded_scope {q : Query} {s : Finset Nat} {vs : Names}
    (affine : Covered s q.1) (seen : ∀ v ∈ vs,v ∈ s) : Covered s (padded q vs).1 := by
  intro e he v hv
  rcases List.mem_append.mp he with left | right
  · exact affine e left v hv
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp right
    have eq : v = w := by simpa [marker] using hv
    exact eq.symm ▸ seen w hw

private theorem padded_worlds_after (q : Query) (es : Equations) (vs : Names) (s : Finset Nat) :
    worlds s (es ++ (padded q vs).1) = worlds s (es ++ q.1) := by
  ext a
  simp only [padded,← List.append_assoc,mem_worlds,holds_append]
  refine and_iff_left_of_imp ?_
  intro _ row used
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  let b := AffineClauseVolume.extend s a v
  change b + (b + 0) = false
  cases b <;> rfl

private theorem dual_padded_surviving (q : Query) (e f : Eqn) (s : Finset Nat) :
    surviving s (e::f::(padded q (e.vars ++ f.vars)).1) q.2 =
      surviving s (e::f::q.1) q.2 := by
  unfold surviving
  exact congrArg (fun ws => ws.filter (fun a => q.2.eval (AffineClauseVolume.extend s a) = true))
    (padded_worlds_after q [e,f] (e.vars ++ f.vars) s)

def dualParityOn (q : Query) (e f : Eqn) : Option Ratio :=
  if XORSAT.solve (e::f::q.1) then
    (dualParityBlend (padded q (e.vars ++ f.vars)) e f).map
      (fun r => (r.1 * relativeDenominator q.1 [e,f],r.2))
  else some (0,1)

theorem dual_parity_on_exact {q : Query} {s : Finset Nat} {e f : Eqn} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2)
    (seenE : ∀ v ∈ e.vars,v ∈ s) (seenF : ∀ v ∈ f.vars,v ∈ s)
    (hit : dualParityOn q e f = some r) :
    0 < r.2 ∧ r.1 * (worlds s (e::f::q.1)).card = r.2 * (surviving s (e::f::q.1) q.2).card := by
  by_cases live : XORSAT.solve (e::f::q.1) = true
  · have found : (dualParityBlend (padded q (e.vars ++ f.vars)) e f).map
        (fun v => (v.1 * relativeDenominator q.1 [e,f],v.2)) = some r := by
      simpa only [dualParityOn,live,ite_true] using hit
    obtain ⟨value,known,rfl⟩ := Option.map_eq_some_iff.mp found
    have seen (v : Nat) (hv : v ∈ e.vars ++ f.vars) : v ∈ s :=
      (List.mem_append.mp hv).elim (seenE v) (seenF v)
    have covered := padded_regions q (e.vars ++ f.vars)
    have ⟨pos,law⟩ := dual_parity_blend_exact (dual_padded_scope affine seen) uses
      (fun v hv => covered v (List.mem_append_left _ hv))
      (fun v hv => covered v (List.mem_append_right _ hv)) known
    have extra : Covered s ([e,f] : Equations) :=
      DenialRank.covered_prepend (DenialRank.covered_prepend (by intro _ h; contradiction) seenF) seenE
    have gain : relativeDenominator q.1 [e,f] * (worlds s (e::f::q.1)).card = (worlds s q.1).card :=
      DenialRank.rank_volume affine extra
        (show XORSAT.Satisfiable (e::f::q.1) from (XORSAT.solve_eq_true_iff _).mp live)
    change value.1 * (worlds s (padded q (e.vars ++ f.vars)).1).card =
      value.2 * (surviving s (e::f::(padded q (e.vars ++ f.vars)).1) q.2).card at law
    have base := padded_worlds_after q [] (e.vars ++ f.vars) s
    change worlds s (padded q (e.vars ++ f.vars)).1 = worlds s q.1 at base
    rw [base,dual_padded_surviving] at law
    exact ⟨pos,by rw [Nat.mul_assoc,gain,law]⟩
  · have eq : (0,1) = r := by simpa [dualParityOn,live] using hit
    subst r
    have empty : surviving s (e::f::q.1) q.2 = ∅ := by
      ext a
      simp only [surviving,Finset.mem_filter,mem_worlds,Finset.notMem_empty,iff_false]
      exact fun yes => live ((XORSAT.solve_eq_true_iff _).mpr ⟨_,yes.1⟩)
    simp [empty]

def dualSecondOffer (q : Query) (e : Eqn) (pick : Eqn × Nat) : Option Ratio :=
  dualParityOn (q.1.eraseIdx pick.2,q.2) e pick.1

def dualSecond (q : Query) (e : Eqn) : Option Ratio :=
  q.1.zipIdx.findSome? (dualSecondOffer q e)

def dualFirstOffer (q : Query) (pick : Eqn × Nat) : Option Ratio :=
  dualSecond (q.1.eraseIdx pick.2,q.2) pick.1

def dualParitySurvival (q : Query) : Option Ratio :=
  q.1.zipIdx.findSome? (dualFirstOffer q)

theorem dual_parity_survival_exact : ExactMeasure dualParitySurvival := by
  intro s q r affine uses hit
  obtain ⟨⟨e,i⟩,picked,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp picked)
  change (q.1.eraseIdx i).zipIdx.findSome? (dualSecondOffer (q.1.eraseIdx i,q.2) e) = some r at found
  obtain ⟨⟨f,j⟩,picked₂,found₂⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨hj,eq₂⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp picked₂)
  have one : (e :: q.1.eraseIdx i).Perm q.1 := by
    rw [← eq]; exact List.getElem_cons_eraseIdx_perm hi
  have two : (f :: (q.1.eraseIdx i).eraseIdx j).Perm (q.1.eraseIdx i) := by
    rw [← eq₂]; exact List.getElem_cons_eraseIdx_perm hj
  have perm := (two.cons e).trans one
  have before : Covered s (q.1.eraseIdx i) :=
    fun d hd => affine d ((List.eraseIdx_sublist _ _).subset hd)
  have apart : Covered s ((q.1.eraseIdx i).eraseIdx j) :=
    fun d hd => before d ((List.eraseIdx_sublist _ _).subset hd)
  have ⟨pos,law⟩ := dual_parity_on_exact (q := ((q.1.eraseIdx i).eraseIdx j,q.2)) apart uses
    (affine e (eq ▸ List.getElem_mem hi)) (before f (eq₂ ▸ List.getElem_mem hj)) found₂
  have same : worlds s (e :: f :: (q.1.eraseIdx i).eraseIdx j) = worlds s q.1 := by
    ext a
    simp only [mem_worlds,AffineSystem.Holds]
    exact forall_congr' fun d => imp_congr_left perm.mem_iff
  exact ⟨pos,by simpa only [surviving,same] using law⟩

def dualParityMeasure (q : Query) : Option Ratio :=
  (dualParitySurvival q).orElse fun _ => parityMeasure q

theorem dual_parity_measure_exact : ExactMeasure dualParityMeasure := by
  intro s q r affine uses hit
  cases trial : dualParitySurvival q with
  | none => exact parity_measure_exact affine uses (by simpa [dualParityMeasure,trial] using hit)
  | some value =>
    have eq : value = r := by simpa [dualParityMeasure,trial] using hit
    subst r
    exact dual_parity_survival_exact affine uses trial

abbrev solveDualParity := solveWith dualParityMeasure

theorem solve_dual_parity_exact {q : Query} {out : Bool} (hit : solveDualParity q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q :=
  solve_with_exact dual_parity_measure_exact hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
