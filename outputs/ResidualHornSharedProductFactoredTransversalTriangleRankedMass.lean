import ResidualHornSharedProductFactoredTransversalTriangleProjectedMass
import ResidualHornSharedProductFactoredTransversalTriangleComponentDecision
import ResidualAffinePhaseMaskRankOneClosure

/-! Count on the closed affine board, then account for the fraction of the
    original board retained by its independent new equations. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Bits Covered worlds mem_worlds scopeOf eqnsScope cnfScope nonempty_worlds restrict_world)
open ConditionalMass (surviving)
open OverlapPeel (Uses)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 19000
set_option maxHeartbeats 3200000

def relativeDenominator (F G : Equations) : Nat := 2^(AffineRelativeBasis.select F G).length

private theorem closed_board {q : Query} {a : Assignment} (h : (RankOneClosure.close q).1.Holds a) :
    q.1.Holds a := by
  have inside (i : Nat) : (RankOneClosure.step^[i] q).1.Holds a → q.1.Holds a := by
    induction i with
    | zero => exact id
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun h => ih (RankOneClosure.step_board h)
  exact inside q.2.length h

private theorem close_scope {q : Query} {s : Finset Nat} (board : Covered s q.1) (uses : Uses s q.2) :
    Covered s (RankOneClosure.close q).1 ∧ Uses s (RankOneClosure.close q).2 := by
  obtain ⟨affine,ordinary,_⟩ := RankOneClosure.iterate_scope q q.2.length
  refine ⟨?_,fun c hc => uses c (ordinary.subset hc)⟩
  intro e he v hv
  rcases List.mem_append.mp (affine he) with base | fromClause
  · exact board e base v hv
  · simp only [RankOneClosure.pool,AffineUnitPropagation.available,List.mem_cons,List.mem_map] at fromClause
    rcases fromClause with eq | eq | ⟨l,hl,rfl⟩
    · simp [eq] at hv
    · simp [eq] at hv
    · obtain ⟨c,hc,lc⟩ := List.mem_flatMap.mp hl
      have label : v = l.1 := by simpa [AffineClauseLearning.pin] using hv
      exact label ▸ uses c hc l lc

theorem closed_surviving (q : Query) (s : Finset Nat) :
    surviving s (RankOneClosure.close q).1 (RankOneClosure.close q).2 = surviving s q.1 q.2 := by
  ext a
  simp only [surviving,Finset.mem_filter,mem_worlds]
  exact RankOneClosure.close_exact q _

theorem closed_board_volume {q : Query} {s : Finset Nat} (board : Covered s q.1) (uses : Uses s q.2)
    (live : XORSAT.Satisfiable (RankOneClosure.close q).1) :
    relativeDenominator q.1 (RankOneClosure.close q).1 * (worlds s (RankOneClosure.close q).1).card =
      (worlds s q.1).card := by
  let G := (RankOneClosure.close q).1
  have same : worlds s (G ++ q.1) = worlds s G := by
    ext a
    simp only [mem_worlds,holds_append]
    exact and_iff_left_of_imp (fun h => closed_board (q := q) h)
  obtain ⟨a,ha⟩ := live
  have law := DenialRank.rank_volume board (close_scope board uses).1
    (show XORSAT.Satisfiable (G ++ q.1) from ⟨a,(holds_append ..).mpr ⟨ha,closed_board ha⟩⟩)
  exact same ▸ law

def absorbedSurvival (q : Query) : Option Ratio :=
  let t := RankOneClosure.close q
  if XORSAT.solve t.1 then
    let scale := relativeDenominator q.1 t.1
    if t.2.isEmpty then some (1,scale)
    else (projectedSurvival t).map fun r => (r.1,scale * r.2)
  else some (0,1)

theorem absorbed_when_closed_empty (q : Query) (empty : (RankOneClosure.close q).2 = []) :
    absorbedSurvival q = if XORSAT.solve (RankOneClosure.close q).1 then
      some (1,relativeDenominator q.1 (RankOneClosure.close q).1) else some (0,1) := by
  simp [absorbedSurvival,empty]

theorem absorbed_survival_exact : ExactMeasure absorbedSurvival := by
  intro s q r board uses hit
  let t := RankOneClosure.close q
  by_cases good : XORSAT.solve (RankOneClosure.close q).1 = true
  · have live : XORSAT.Satisfiable t.1 := (XORSAT.solve_eq_true_iff _).mp good
    have vol := closed_board_volume board uses live
    have scale : 0 < relativeDenominator q.1 t.1 := by unfold relativeDenominator; positivity
    by_cases empty : (RankOneClosure.close q).2 = []
    · have eq : (1,relativeDenominator q.1 t.1) = r := by
        simpa [absorbed_when_closed_empty q empty,good] using hit
      subst r
      rw [← closed_surviving q s,empty]
      simpa [surviving,CNF.eval_nil] using And.intro scale vol.symm
    · have nonempty : (RankOneClosure.close q).2.isEmpty = false := by simpa using empty
      have found : (projectedSurvival t).map (fun v => (v.1,relativeDenominator q.1 t.1 * v.2)) = some r := by
        simpa only [absorbedSurvival,good,ite_true,nonempty,Bool.false_eq_true,ite_false] using hit
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp found
      have ⟨closed,remaining⟩ := close_scope board uses
      have ⟨pos,measure⟩ := projected_survival_exact closed remaining hv
      refine ⟨Nat.mul_pos scale pos,?_⟩
      change v.1 * (worlds s q.1).card =
        relativeDenominator q.1 t.1 * v.2 * (surviving s q.1 q.2).card
      rw [← vol,← closed_surviving q s,Nat.mul_left_comm v.1,Nat.mul_assoc,measure]
  · have eq : (0,1) = r := by simpa [absorbedSurvival,good] using hit
    subst r
    have empty : surviving s t.1 t.2 = ∅ := by
      ext a
      simp only [surviving,Finset.mem_filter,mem_worlds,Finset.notMem_empty,iff_false]
      intro h
      exact good ((XORSAT.solve_eq_true_iff _).mpr ⟨_,h.1⟩)
    rw [← closed_surviving q s,show surviving s (RankOneClosure.close q).1
      (RankOneClosure.close q).2 = ∅ from empty]
    simp

def rankedSurvival (q : Query) : Option Ratio :=
  (absorbedSurvival q).orElse fun _ => projectedSurvival q

theorem ranked_survival_exact : ExactMeasure rankedSurvival := by
  intro s q r scope uses hit
  cases trial : absorbedSurvival q with
  | none => exact projected_survival_exact scope uses (by simpa [rankedSurvival,trial] using hit)
  | some value =>
    have eq : value = r := by simpa [rankedSurvival,trial] using hit
    subst r
    exact absorbed_survival_exact scope uses trial

def solveRanked (q : Query) : Option Bool :=
  if XORSAT.solve q.1 then
    ((rankedSurvival q).map fun r => decide (0 < r.1)).orElse fun _ => solveWith rankedSurvival q
  else some false

private theorem whole_measure_exact {q : Query} {r : Ratio} (live : XORSAT.Satisfiable q.1)
    (hit : rankedSurvival q = some r) : 0 < r.1 ↔ AffineClauseVolume.Satisfiable q := by
  have ⟨positive,measure⟩ := ranked_survival_exact (eqnsScope q) (cnfScope q) hit
  have possible := Finset.card_pos.mpr ((nonempty_worlds (eqnsScope q)).mpr live)
  have pos : 0 < r.1 ↔ 0 < (surviving (scopeOf q) q.1 q.2).card := by
    rw [← Nat.mul_pos_iff_of_pos_right (a := r.1) possible,measure,Nat.mul_pos_iff_of_pos_left positive]
  rw [pos,Finset.card_pos]
  constructor
  · rintro ⟨a,ha⟩
    have h := Finset.mem_filter.mp ha
    exact ⟨_,mem_worlds.mp h.1,h.2⟩
  · rintro ⟨a,board,sat⟩
    let b : Bits (scopeOf q) := fun v => a v
    refine ⟨b,Finset.mem_filter.mpr ⟨restrict_world (eqnsScope q) board,?_⟩⟩
    have same : q.2.eval (AffineClauseVolume.extend (scopeOf q) b) = q.2.eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨c,hc,value,used⟩ := CNF.mem_vars.mp hv
      have name := cnfScope q c hc (v,value) used
      simp [AffineClauseVolume.extend,name,b]
    exact same.trans sat

theorem solve_ranked_exact {q : Query} {out : Bool} (hit : solveRanked q = some out) :
    out = true ↔ AffineClauseVolume.Satisfiable q := by
  by_cases live : XORSAT.solve q.1 = true
  · cases trial : rankedSurvival q with
    | none => exact solve_with_exact ranked_survival_exact (by simpa [solveRanked,live,trial] using hit)
    | some r =>
      have eq : decide (0 < r.1) = out := by simpa [solveRanked,live,trial] using hit
      subst out
      rw [decide_eq_true_eq]
      exact whole_measure_exact ((XORSAT.solve_eq_true_iff _).mp live) trial
  · have eq : false = out := by simpa [solveRanked,live] using hit
    subst out
    exact iff_of_false Bool.false_ne_true (fun ⟨a,board,_⟩ => live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,board⟩))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
