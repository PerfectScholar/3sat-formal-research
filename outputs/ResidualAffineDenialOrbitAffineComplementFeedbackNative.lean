import ResidualAffineDenialOrbitAffineComplementFeedback
import ResidualAffineDenialOrbitCollectiveCoverNative
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations Eqn encSystem encEqn encNames)
open CollectiveCover (Fiber)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)

set_option maxRecDepth 23000
set_option maxHeartbeats 5200000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev K := encNames
private abbrev N := encNat
private abbrev U := encUnary
private abbrev F := encPair (encPair G G) encBits
private abbrev T := encPair G (encList encBits)
private abbrev Ts := encList T
private abbrev I := encPair F Ts
private abbrev W := encPair G Ts
private abbrev S := encPair B W
private abbrev Note := encOption G
private abbrev Item := encPair Note T
private abbrev Book := encList Item
private abbrev O := encOption B

private theorem origin_poly : ComputableInPolyTime origin I W :=
  (CollectiveCover.conditioned_poly.comp (fst F Ts)).prod (snd F Ts)

theorem names_poly : ComputableInPolyTime names I K :=
  AffineRows.labels_poly.comp (listAppend' origin_poly.fst'
    ((flatten E).comp ((map (fst G (encList encBits))).comp (snd F Ts))))

theorem canonical_poly : ComputableInPolyTime
    (fun p : List Nat × Equations => canonical p.1 p.2) (encPair K G) G := by
  let support := (fst (encPair K G) E).fst'
  let row := snd (encPair K G) E
  exact mapWithInput (f := fun (p : List Nat × Equations) e => AffineRows.canonical p.1 e)
    (snd K G) (AffineRows.canonical_poly.comp (support.prod row))

attribute [local irreducible] canonical names origin in
theorem start_poly : ComputableInPolyTime start I S :=
  (const (encOut := B) false).prod
    ((canonical_poly.comp (names_poly.prod origin_poly.fst')).prod (snd F Ts))

theorem bare_poly : ComputableInPolyTime bare G F :=
  (id'.prod (const (encOut := G) [])).prod (const (encOut := encBits) [])

attribute [local irreducible] AffineComplement.learn bare in
private theorem memo_poly : ComputableInPolyTime memo W Book := by
  let old := fst W T
  let t := snd W T
  let learn := CollectiveCover.affineLearn_poly.comp ((bare_poly.comp old.fst').prod t)
  exact mapWithInput (f := fun (s : Board) t => (AffineComplement.learn (bare s.1,t),t)) (snd G Ts)
    (learn.prod t)

private theorem learnedRows_poly : ComputableInPolyTime learnedRows Book G := by
  let emit := (flatten E).comp ((present_poly G).comp (map (fst Note T)))
  exact emit.of_enc_eq (fun _ => by
    simp only [learnedRows,Function.comp_apply,List.filterMap_map]
    rfl)

private theorem pending_poly : ComputableInPolyTime pending Book Ts := by
  let check := bool_not.comp (optionIsSome (snd Book Item).fst')
  have absent : ComputableInPolyTime (fun p : Notes × (Option Equations × Table) => p.2.1.isNone)
      (encPair Book Item) B := check.of_enc_eq (fun p => by
        simp only [Function.comp_apply]
        cases p.2.1 <;> rfl)
  let rest := filterWithInput (test := fun (_ : Notes) x => x.1.isNone) id' absent
  exact (map (snd Note T)).comp rest

attribute [local irreducible] canonical learnedRows pending in
private theorem applyMemo_poly :
    ComputableInPolyTime (fun p : List Nat × Equations × Notes => applyMemo p.1 p.2.1 p.2.2)
      (encPair K (encPair G Book)) W := by
  let ctx := snd K (encPair G Book)
  let learned := learnedRows_poly.comp ctx.snd'
  let added := canonical_poly.comp ((fst K (encPair G Book)).prod learned)
  exact (listAppend' ctx.fst' added).prod (pending_poly.comp ctx.snd')

attribute [local irreducible] applyMemo memo in
theorem advance_poly : ComputableInPolyTime (fun p : List Nat × Board => advance p.1 p.2)
    (encPair K W) W :=
  applyMemo_poly.comp ((fst K W).prod ((snd K W).fst'.prod (memo_poly.comp (snd K W))))

attribute [local irreducible] advance in
private theorem tick_poly : ComputableInPolyTime (fun p : List Nat × State => tick p.1 p.2)
    (encPair K S) S := by
  let ctx := encPair K S
  let prior := (fst ctx W).snd'
  let next := snd ctx W
  let count := (length_list T).comp (snd G Ts)
  let decreases := unary_lt' (count.comp next) (count.comp prior.snd')
  let choice := decreases.ite ((const (encOut := B) false).prod next)
    ((const (encOut := B) true).prod prior.snd')
  let s := snd K S
  let proposed := advance_poly.comp ((fst K S).prod s.snd')
  let update := choice.comp ((id' (encIn := ctx)).prod proposed)
  exact (s.fst'.ite s update).of_enc_eq
    (fun _ => by simp only [tick,Function.comp_apply,decide_eq_true_eq])

private theorem budget_poly : ComputableInPolyTime budget Ts U := by
  let chartRows := (length_list E).comp ((flatten E).comp (map (fst G (encList encBits))))
  have count (ts : List Table) : (ts.flatMap Prod.fst).length + ts.length = budget ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,budget,List.map_cons,
        List.sum_cons,allowance] at ih ⊢
      omega
  exact (unary_add' chartRows (length_list T)).of_enc_eq
    (fun ts => by simpa only [List.flatMap_def,Function.comp_apply] using congrArg U (count ts).symm)

def capacity (p : Input) : Nat := (origin p).1.length + budget p.2

theorem capacity_poly : ComputableInPolyTime capacity I U :=
  unary_add' ((length_list E).comp origin_poly.fst') (budget_poly.comp (snd F Ts))

private def stateSize (p : Input) : Nat :=
  4 + 2 * (capacity p * (4 * (K (names p)).length + 5)) + (Ts p.2).length

theorem tapeSize_bound {p : Input} {s : State} {cap : Nat} (remaining : s.2.2.Sublist p.2)
    (rows : s.2.1.length ≤ cap) (scope : ∀ e ∈ s.2.1,e.vars.Sublist (names p)) :
    (S s).length ≤ 4 + 2 * (cap * (4 * (K (names p)).length + 5)) + (Ts p.2).length := by
  have tableBits : (Ts s.2.2).length ≤ (Ts p.2).length := length_encList_sublist T remaining
  let n := (K (names p)).length
  have bounds : (G s.2.1).length ≤ cap * (4*n+5) := by
    change (encList E s.2.1).length ≤ _
    refine (PeriodQuotient.Reclassify.list_bound E s.2.1 (2*n+2) (fun e he => ?_)).trans ?_
    · have scope : (K e.vars).length ≤ n := length_encList_sublist N (scope e he)
      change (encAffineEquation N e).length ≤ _
      rw [encAffineEquation_apply,length_encPair,encBool_apply,List.length_singleton]
      change 2*(K e.vars).length+1+1 ≤ 2*n+2
      omega
    · have pack : 2*(2*n+2)+1 = 4*n+5 := by omega
      rw [pack]
      exact Nat.mul_le_mul_right _ rows
  change (encPair B (encPair G Ts) s).length ≤ _
  rw [length_encPair,encBool_apply,List.length_singleton,length_encPair]
  change 2*1+1+(2*(G s.2.1).length+1+(Ts s.2.2).length) ≤
    4 + 2*(cap*(4*n+5))+(Ts p.2).length
  omega

private theorem stateSize_bound {p : Input} {s : State} (inv : SizeInv p s) :
    (S s).length ≤ stateSize p :=
  tapeSize_bound inv.1 ((Nat.le_add_right ..).trans inv.2.1) inv.2.2

private theorem stateSize_polyBounded : PolyBounded (fun (p : Input) => (I p).length) stateSize := by
  have cap : PolyBounded (fun (p : Input) => (I p).length) capacity := by
    simpa only [encUnary_apply,List.length_replicate] using capacity_poly.polyBounded_length
  have row := ((PolyBounded.const 4).mul names_poly.polyBounded_length).add (.const 5)
  exact (((PolyBounded.const 4).add ((PolyBounded.const 2).mul (cap.mul row))).add
    (snd F Ts).polyBounded_length)

attribute [local irreducible] names start tick in
theorem close_poly : ComputableInPolyTime close I S := by
  let count := unary_add' ((length_list T).comp (snd F Ts)) (const 1)
  exact (iterateWith_spec names_poly count start_poly tick_poly (fun p _ s => SizeInv p s)
    start_inv (fun _ _ _ _ inv => tick_inv inv) stateSize_polyBounded
    (fun _ _ _ _ inv => stateSize_bound inv)).1

theorem verdict_poly : ComputableInPolyTime verdict W O := by
  let solvable := XORSAT.computableInPolyTime_solve.comp (fst G Ts)
  let empty := (listIsEmpty' T).comp (snd G Ts)
  exact solvable.ite (empty.ite (const (some true)) (const none)) (const (some false))

attribute [local irreducible] close verdict in
theorem run_poly : ComputableInPolyTime run I O := verdict_poly.comp close_poly.snd'

attribute [local irreducible] run in
theorem refutes_poly : ComputableInPolyTime refutes I B :=
  beq run_poly (const (some false))

#print axioms close_poly
#print axioms run_poly
#print axioms refutes_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback
