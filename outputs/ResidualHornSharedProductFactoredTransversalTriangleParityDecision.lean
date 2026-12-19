import ResidualHornSharedProductFactoredTransversalTriangleParityBlend

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn)
open AffineClauseVolume (Query Covered worlds mem_worlds)
open ConditionalMass (surviving)
open OverlapPeel (Uses)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scopes scaffold rowSupport)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (region_cover)

set_option maxRecDepth 20000
set_option maxHeartbeats 3900000

/-- Give a variable that occurs only on the removed row its own region. -/
def marker (v : Nat) : Eqn := ⟨[v,v],false⟩

def padded (q : Query) (vs : Names) : Query := (q.1 ++ vs.map marker,q.2)

private theorem marker_holds (v : Nat) (a : Assignment) : (marker v).Holds a := by
  change a v + (a v + 0) = false
  cases a v <;> rfl

private theorem padded_scope {q : Query} {s : Finset Nat} {vs : Names}
    (affine : Covered s q.1) (seen : ∀ v ∈ vs,v ∈ s) : Covered s (padded q vs).1 := by
  intro e he v hv
  rcases List.mem_append.mp he with left | right
  · exact affine e left v hv
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp right
    have eq : v = w := by simpa [marker] using hv
    exact eq.symm ▸ seen w hw

private theorem padded_worlds (q : Query) (vs : Names) (s : Finset Nat) :
    worlds s (padded q vs).1 = worlds s q.1 := by
  ext a
  simp only [mem_worlds,padded,holds_append]
  refine and_iff_left_of_imp ?_
  intro _ e he
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  exact marker_holds v _

private theorem padded_surviving (q : Query) (e : Eqn) (s : Finset Nat) :
    surviving s (e::(padded q e.vars).1) q.2 = surviving s (e::q.1) q.2 := by
  unfold surviving
  exact congrArg (fun ws => ws.filter (fun a => q.2.eval (AffineClauseVolume.extend s a) = true))
    (padded_worlds (e::q.1,q.2) e.vars s)

theorem padded_regions (q : Query) (vs : Names) : RegionCovered (padded q vs) vs := by
  intro v hv
  have row : marker v ∈ (padded q vs).1 := List.mem_append_right _ (List.mem_map_of_mem hv)
  have inScaffold : rowSupport (marker v) ∈ scaffold (padded q vs) :=
    List.mem_append_right _ (List.mem_map_of_mem row)
  exact region_cover (CNF.mem_vars.mpr ⟨rowSupport (marker v),inScaffold,true,by simp [rowSupport,marker]⟩)

def parityOn (q : Query) (e : Eqn) : Option Ratio :=
  if XORSAT.solve (e::q.1) then
    (parityBlend (padded q e.vars) e).map fun r => (r.1 * relativeDenominator q.1 [e],r.2)
  else some (0,1)

theorem parity_on_exact {q : Query} {s : Finset Nat} {e : Eqn} {r : Ratio}
    (affine : Covered s q.1) (uses : Uses s q.2) (seen : ∀ v ∈ e.vars,v ∈ s)
    (hit : parityOn q e = some r) :
    0 < r.2 ∧ r.1 * (worlds s (e::q.1)).card = r.2 * (surviving s (e::q.1) q.2).card := by
  by_cases live : XORSAT.solve (e::q.1) = true
  · have found : (parityBlend (padded q e.vars) e).map
      (fun v => (v.1 * relativeDenominator q.1 [e],v.2)) = some r := by
      simpa only [parityOn,live,ite_true] using hit
    obtain ⟨v,known,rfl⟩ := Option.map_eq_some_iff.mp found
    have ⟨pos,law⟩ := parity_blend_exact (padded_scope affine seen) uses (padded_regions q e.vars) known
    have gain : relativeDenominator q.1 [e] * (worlds s (e::q.1)).card = (worlds s q.1).card :=
      DenialRank.rank_volume affine (fun d hd => List.mem_singleton.mp hd ▸ seen)
        (show XORSAT.Satisfiable (e::q.1) from (XORSAT.solve_eq_true_iff _).mp live)
    change v.1 * (worlds s (padded q e.vars).1).card =
      v.2 * (surviving s (e::(padded q e.vars).1) q.2).card at law
    rw [padded_worlds,padded_surviving] at law
    exact ⟨pos,by rw [Nat.mul_assoc,gain,law]⟩
  · have eq : (0,1) = r := by simpa [parityOn,live] using hit
    subst r
    have empty : surviving s (e::q.1) q.2 = ∅ := by
      ext a
      simp only [surviving,Finset.mem_filter,mem_worlds,Finset.notMem_empty,iff_false]
      exact fun yes => live ((XORSAT.solve_eq_true_iff _).mpr ⟨_,yes.1⟩)
    simp [empty]

def parityOffer (q : Query) (picked : Eqn × Nat) : Option Ratio :=
  parityOn (q.1.eraseIdx picked.2,q.2) picked.1

def paritySurvival (q : Query) : Option Ratio :=
  q.1.zipIdx.findSome? (parityOffer q)

theorem parity_survival_exact : ExactMeasure paritySurvival := by
  intro s q r affine uses hit
  obtain ⟨⟨e,i⟩,picked,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp picked)
  have perm : (e :: q.1.eraseIdx i).Perm q.1 := by
    rw [← eq]
    exact List.getElem_cons_eraseIdx_perm hi
  have apart : Covered s (q.1.eraseIdx i) :=
    fun d hd => affine d ((List.eraseIdx_sublist _ _).subset hd)
  have ⟨pos,law⟩ := parity_on_exact (q := (q.1.eraseIdx i,q.2))
    apart uses (affine e (eq ▸ List.getElem_mem hi)) found
  have same : worlds s (e :: q.1.eraseIdx i) = worlds s q.1 := by
    ext a
    simp only [mem_worlds,AffineSystem.Holds]
    exact forall_congr' fun d => imp_congr_left perm.mem_iff
  exact ⟨pos,by simpa only [surviving,same] using law⟩

def parityMeasure (q : Query) : Option Ratio :=
  (paritySurvival q).orElse fun _ => rankedSurvival q

theorem parity_measure_exact : ExactMeasure parityMeasure := by
  intro s q r affine uses hit
  cases trial : paritySurvival q with
  | none => exact ranked_survival_exact affine uses (by simpa [parityMeasure,trial] using hit)
  | some value =>
    have eq : value = r := by simpa [parityMeasure,trial] using hit
    subst r
    exact parity_survival_exact affine uses trial

abbrev solveParity := solveWith parityMeasure

theorem solve_parity_exact {q : Query} {out : Bool} (hit : solveParity q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q :=
  solve_with_exact parity_measure_exact hit

def paritySource (f : CNF Nat) : Query := AffineAbsorption.reduce (f,[])

theorem parity_source_sat (f : CNF Nat) : AffineClauseVolume.Satisfiable (paritySource f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,board,ordinary⟩
    obtain ⟨b,_,valid⟩ := (AffineAbsorption.reduce_exact (f,[]) a).mp ⟨board,ordinary⟩
    exact ⟨b,valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨a,(AffineAbsorption.reduce_exact (f,[]) a).mpr ⟨a,fun _ _ => rfl,valid⟩⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
