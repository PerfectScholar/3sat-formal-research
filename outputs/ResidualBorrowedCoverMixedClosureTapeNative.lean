import ResidualBorrowedCoverMixedClosure
import ResidualAffineObservationRankSharedShape

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared (nodup_encoding_le)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build encOracle build_poly)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime

def denialAlphabet (ns : List Nat) : Rows :=
  ns.flatMap fun a => ns.map fun b => [(a,false),(b,false)]

def envelope (q : Query) : Query := (q.1 ++ denialAlphabet (q.2.2.map Prod.fst),q.2)

structure Within (root q : Query) : Prop where
  rows : q.2.1.Sublist root.2.1
  jobs : q.2.2.Sublist root.2.2
  clauses : q.1 ⊆ (envelope root).1
  normalized : q.1 = root.1 ∨ q.1.Nodup

private theorem name_record_source {q : Query} {plan : List Entry} {o : Oracle}
    {p : NameRecord} (hit : p ∈ viableRecords o (nameRecords q.1 plan (exterior q plan))) :
    p.1 ∈ q.2.2.map Prod.fst := by
  obtain ⟨a,seen,rfl⟩ := List.mem_map.mp ((List.mem_filter.mp hit).1)
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
  exact List.mem_map.mpr ⟨j,(local_jobs_iff.mp hj).1,eq⟩

theorem next_clause_origin {q : Query} {plan : List Entry} {o : Oracle} {c : Clause'}
    (hit : c ∈ (nextBoard q plan o).1) :
    c ∈ q.1 ∨ c ∈ denialAlphabet (q.2.2.map Prod.fst) := by
  have existsRaw : c ∈ (reducedQuery q plan o).1 := List.mem_dedup.mp hit
  rcases List.mem_append.mp existsRaw with old | new
  · exact Or.inl old
  · obtain ⟨a,ha,tail⟩ := List.mem_flatMap.mp new
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp tail
    exact Or.inr (List.mem_flatMap.mpr
      ⟨a.1,name_record_source ha,List.mem_map_of_mem (name_record_source ((List.mem_filter.mp hb).1))⟩)

theorem Within.next {root q : Query} (kept : Within root q) (plan : List Entry) (o : Oracle) :
    Within root (nextBoard q plan o) := by
  refine ⟨(next_rows_sublist q plan o).trans kept.rows,(next_jobs_sublist q plan o).trans kept.jobs,?_,
    Or.inr (List.nodup_dedup _)⟩
  intro c hc
  rcases next_clause_origin hc with previous | learned
  · exact kept.clauses previous
  · obtain ⟨a,ha,found⟩ := List.mem_flatMap.mp learned
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp found
    have names : q.2.2.map Prod.fst ⊆ root.2.2.map Prod.fst := (kept.jobs.map Prod.fst).subset
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,names ha,List.mem_map_of_mem (names hb)⟩)

private def Budgeted (root : Query) (i : Nat) (s : ClosureState) : Prop :=
  Within root s.2.1 ∧ (∀ q ∈ s.2.2, Within root q) ∧ s.2.2.length ≤ i

private theorem budget_initial (q : Query) : Budgeted q 0 (initial q) := by
  refine ⟨⟨List.Sublist.refl _,List.Sublist.refl _,?_ ,Or.inl rfl⟩,by simp [initial],by simp [initial]⟩
  exact fun _ h => List.mem_append_left _ h

private theorem budget_tick {root : Query} {i : Nat} {s : ClosureState} (bound : Budgeted root i s) :
    Budgeted root (i+1) (tick s) := by
  rcases bound with ⟨current,frames,amount⟩
  have carry : Budgeted root (i+1) s :=
    ⟨current,frames,amount.trans (Nat.le_succ i)⟩
  unfold tick
  split
  next => exact carry
  next =>
    dsimp only []
    split
    next => exact carry
    next =>
      split
      next => exact carry
      next =>
        refine ⟨current.next _ _,?_,Nat.succ_le_succ amount⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | other
        · exact current
        · exact frames q other

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev J := encPair N (encPair R R)
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev Q := encPair F (encPair Ns Js)
private abbrev Pick := encOption Js
private abbrev ModesEnc := encPair Pick Pick
private abbrev E := encPair N (encOption ModesEnc)
private abbrev Plan := encList E
private abbrev O := encOracle
private abbrev Tape := encList Q
private abbrev StateEnc := encPair B (encPair Q Tape)

private theorem alphabet_poly : ComputableInPolyTime denialAlphabet Ns F := by
  let args := encPair Ns N
  let input := fst args N
  let left := input.snd'.prod (const (encOut := B) false)
  let right := (snd args N).prod (const (encOut := B) false)
  let row := cons' left (cons' right (const []))
  let line := mapWithInput (f := fun (p : List Nat × Nat) b => [(p.2,false),(b,false)])
    (fst Ns N) row
  exact flatMapWithInput (f := fun (p : List Nat) a => p.map fun b => [(a,false),(b,false)]) id' line

attribute [local irreducible] denialAlphabet in
private theorem envelope_poly : ComputableInPolyTime envelope Q Q := by
  let tail := snd F (encPair Ns Js)
  let names := (map (fst N (encPair R R))).comp tail.snd'
  exact (listAppend' (fst F (encPair Ns Js)) (alphabet_poly.comp names)).prod tail

private theorem frame_bound {root q : Query} (within : Within root q) :
    (Q q).length ≤ (Q (envelope root)).length := by
  have table : (F q.1).length ≤ (F (envelope root).1).length := by
    rcases within.normalized with original | cleaned
    · rw [original]
      exact length_encList_sublist R (List.sublist_append_left _ _)
    · exact nodup_encoding_le R cleaned within.clauses
  have rows : (Ns q.2.1).length ≤ (Ns root.2.1).length := length_encList_sublist N within.rows
  have jobs : (Js q.2.2).length ≤ (Js root.2.2).length := length_encList_sublist J within.jobs
  change (encPair F (encPair Ns Js) q).length ≤ _
  simp only [length_encPair,envelope] at table ⊢
  omega

private def budget (q : Query) : Nat :=
  let largest := (Q (envelope q)).length
  4 + 2 * largest + rounds q * (2 * largest + 1)

private theorem budget_bound {root : Query} {i : Nat} {s : ClosureState}
    (within : Budgeted root i s) (count : i ≤ rounds root) : (StateEnc s).length ≤ budget root := by
  obtain ⟨board,frames,tapeLen⟩ := within
  have frame := frame_bound board
  have each (q : Query) (hq : q ∈ s.2.2) : (Q q).length ≤ (Q (envelope root)).length :=
    frame_bound (frames q hq)
  have tape : (Tape s.2.2).length ≤ rounds root * (2 * (Q (envelope root)).length + 1) :=
    (length_encList_le Q s.2.2 each).trans (Nat.mul_le_mul_right _ (tapeLen.trans count))
  change (encPair B (encPair Q Tape) s).length ≤ _
  rw [length_encPair,length_encPair]
  simp only [encBool_apply,List.length_singleton,budget]
  omega

private theorem rounds_poly : ComputableInPolyTime rounds Q Y :=
  unary_add' ((length_list N).comp (snd F (encPair Ns Js)).fst') (const 1)

private theorem budget_poly : PolyBounded (fun q : Query => (Q q).length) budget := by
  let size := envelope_poly.polyBounded_length
  have double := (PolyBounded.const 2).mul size
  exact ((PolyBounded.const 4).add double).add (rounds_poly.polyBounded.mul (double.add (.const 1)))

private theorem admitted_cost : ComputableInPolyTime admitted Q Plan :=
  filterWithInput (test := fun (_ : Query) (e : Entry) => e.2.isSome) mode_plan_poly
    (optionIsSome (snd Q E).snd')

private theorem normalize_cost : ComputableInPolyTime normalize Q Q :=
  ((AutarkyProfile.dedup_poly R).comp (fst F (encPair Ns Js))).prod (snd F (encPair Ns Js))

attribute [local irreducible] normalize reducedQuery in
private theorem next_cost :
    ComputableInPolyTime (fun p : (Query × List Entry) × Oracle => nextBoard p.1.1 p.1.2 p.2)
      (encPair (encPair Q Plan) O) Q :=
  normalize_cost.comp reduced_query_poly

private theorem initial_cost : ComputableInPolyTime initial Q StateEnc :=
  (const false).prod (id'.prod (const []))

attribute [local irreducible] compileModes build admitted nextBoard in
theorem tick_poly : ComputableInPolyTime tick StateEnc StateEnc := by
  let s := id' (encIn := StateEnc)
  let q := s.snd'.fst'
  let p := admitted_cost.comp q
  let base := compile_modes_poly.comp (q.fst'.prod p)
  let o := build_poly.comp base
  let dead := (const (encOut := B) true).prod s.snd'
  let next := next_cost.comp ((q.prod p).prod o)
  let saved := cons' q s.snd'.snd'
  let continued := (const (encOut := B) false).prod (next.prod saved)
  have empty : ComputableInPolyTime (fun q : List Entry => q.isEmpty) Plan B :=
    (beq id' (const (encOut := Plan) [])).of_enc_eq (fun xs => by cases xs <;> rfl)
  exact s.fst'.ite s ((empty.comp p).ite s (o.fst'.ite dead continued))

theorem closed_poly : ComputableInPolyTime closed Q StateEnc :=
  (iterate_spec rounds_poly initial_cost tick_poly Budgeted budget_initial
    (fun _ _ _ _ h => budget_tick h) budget_poly (fun _ _ _ fits h => budget_bound h fits)).1

#print axioms next_clause_origin
#print axioms Within.next
#print axioms tick_poly
#print axioms closed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure
