import ResidualIncidencePhaseIdentificationDirectedBatch

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (eligiblePair eligible_pair_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots pivots_poly narrow narrow_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev K := encPair N N
private abbrev I := encPair F K
private abbrev Child := encPair F N
private abbrev E := encPair N L
private abbrev Es := encList E
private abbrev Cells := encPair (encPair F F) (encPair F F)
private abbrev Data := encPair F (encPair F Cells)
private abbrev Try := encOption E
private abbrev Lookup := encPair Es N
private abbrev Verdict := encOption B

attribute [local irreducible] Contextual.covers in
private theorem false_poly :
    ComputableInPolyTime (fun d : Rows × Sheet => allows d.1 d.2 false) Data B := by
  let out := fst F (encPair F Cells)
  let frame := (snd F (encPair F Cells)).fst'
  let bank := (snd F (encPair F Cells)).snd'
  let branch := listAppend' frame bank.fst'.snd'
  let other := listAppend' frame bank.snd'.fst'
  let r := out.prod (bank.fst'.fst'.prod (const (encOut := F) [[]]))
  let s := out.prod (bank.snd'.snd'.prod (const (encOut := F) [[]]))
  exact bool_and' (Contextual.covers_poly.comp (branch.prod r)) (Contextual.covers_poly.comp (other.prod s))

attribute [local irreducible] Contextual.covers in
private theorem true_poly :
    ComputableInPolyTime (fun d : Rows × Sheet => allows d.1 d.2 true) Data B := by
  let out := fst F (encPair F Cells)
  let frame := (snd F (encPair F Cells)).fst'
  let bank := (snd F (encPair F Cells)).snd'
  let branch := listAppend' frame bank.fst'.fst'
  let other := listAppend' frame bank.snd'.snd'
  let r := out.prod (bank.fst'.snd'.prod (const (encOut := F) [[]]))
  let s := out.prod (bank.snd'.fst'.prod (const (encOut := F) [[]]))
  exact bool_and' (Contextual.covers_poly.comp (branch.prod r)) (Contextual.covers_poly.comp (other.prod s))

private theorem context_poly :
    ComputableInPolyTime (fun z : Rows × (Nat × Nat) => Contextual.context z.1 z.2.1 z.2.2) I Data :=
  (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.shared_rows_poly).prod prepare_poly

attribute [local irreducible] allows Contextual.context eligiblePair in
theorem anyCandidate_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => anyCandidate p.1 p.2.1 p.2.2) I Try := by
  let ids := snd F K
  let good := eligible_pair_poly
  let answer (b : Bool) := (optionSome E).comp (ids.fst'.prod (ids.snd'.prod (const b)))
  let low := false_poly.comp context_poly
  let high := true_poly.comp context_poly
  exact good.ite (low.ite (answer false) (high.ite (answer true) (const none))) (const none)

attribute [local irreducible] anyCandidate in
theorem candidate_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => candidate p.1 p.2.1 p.2.2) I Try := by
  let ids := snd F K
  exact ((binary_lt' ids.fst' ids.snd').ite anyCandidate_poly (const none)).of_enc_eq
    (fun p => by simp [candidate])

attribute [local irreducible] candidate pivots in
private theorem parent_poly :
    ComputableInPolyTime (fun z : Rows × Nat => parent z.1 z.2) Child Try := by
  let env := fst Child N
  let inputs := env.fst'.prod ((snd Child N).prod env.snd')
  exact findSome_poly (pivots_poly.comp (fst F N)) (candidate_poly.comp inputs)

private theorem ordered_poly : ComputableInPolyTime ordered F Ns := by
  let e := fst (encPair F N) N
  exact insertionSortWithInput (r := fun (_ : Rows) a b => a ≤ b) pivots_poly
    (binary_le' e.snd' (snd (encPair F N) N))

private theorem optionList_poly : ComputableInPolyTime (Option.toList (α := Rule)) Try Es := by
  let q := snd Try E
  apply (optionElimWithInput (body := fun (_ : Option Rule) e => [e])
    id' (const []) (cons' q (const []))).of_enc_eq
  intro k
  cases k <;> rfl

attribute [local irreducible] parent ordered in
theorem plan_poly : ComputableInPolyTime plan F Es := by
  let run := flatMapWithInput (f := fun (f : Rows) y => (parent f y).toList)
    ordered_poly (optionList_poly.comp parent_poly)
  apply run.of_enc_eq
  intro f
  unfold plan
  induction ordered f with
  | nil => rfl
  | cons y rest ih => cases h : parent f y <;> simp [h,ih]

private theorem value_poly :
    ComputableInPolyTime (fun p : Bool × Bool => signedValue p.1 p.2) (encPair B B) B :=
  (snd B B).ite (bool_not.comp (fst B B)) (fst B B)

private theorem redirect_poly :
    ComputableInPolyTime (fun p : Rule × Literal Nat => redirect p.1 p.2) (encPair E L) L := by
  let e := fst E L
  let v := snd E L
  let sign := value_poly.comp (e.snd'.snd'.prod v.snd')
  let run := (beq v.fst' e.snd'.fst').ite (e.fst'.prod sign) v
  apply run.of_enc_eq
  intro p
  by_cases h : p.2.1 = p.1.2.1 <;> simp [redirect,h]

attribute [local irreducible] redirect in
theorem address_poly :
    ComputableInPolyTime (fun p : List Rule × Nat => address p.1 p.2) Lookup L := by
  let edge := snd (encPair Lookup L) E
  let prior := (fst (encPair Lookup L) E).snd'
  let entries := (listReverse E).comp (fst Es N)
  have folded : ComputableInPolyTime
      (fun p : List Rule × Nat => p.1.reverse.foldl (fun acc e => redirect e acc) (p.2,false)) Lookup L := by
    refine foldlWithInput_of_bounded_growth (encA := E) (encL := Es) (encB := L)
      (list := fun p : List Rule × Nat => p.1.reverse) (step := fun (_ : List Rule × Nat) acc e => redirect e acc)
      (growth := fun p => 2 * (Lookup p).length + 4)
      ((snd Es N).prod (const false)) ⟨entries,redirect_poly.comp (edge.prod prior),inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 4),?_⟩
    intro p acc e member
    have sub : (N e.1).length ≤ (Lookup p).length := (length_le_encPair_left N L e).trans
      ((length_le_encList_of_mem E (List.mem_reverse.mp member)).trans (length_le_encPair_left Es N p))
    unfold redirect
    split
    · change (encPair N B (e.1,signedValue e.2.2 acc.2)).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    · omega
  exact folded.of_enc_eq (fun p => by rw [address,List.foldr_eq_foldl_reverse])

attribute [local irreducible] address in
theorem table_poly : ComputableInPolyTime table Es Es := by
  let e := snd Es E
  let name := e.snd'.fst'
  exact mapWithInput (f := fun (es : List Rule) edge => (edge.2.1,address es edge.2.1)) id'
    (name.prod (address_poly.comp ((fst Es E).prod name)))

private theorem lookup_poly : ComputableInPolyTime (fun p : List Rule × Nat => lookup p.1 p.2) Lookup L := by
  let field := snd Lookup E
  let chosen := findWithInput (test := fun (q : List Rule × Nat) e => e.1 == q.2)
    (fst Es N) (beq field.fst' (fst Lookup E).snd')
  let mapped := optionMapWithInput (f := fun (_ : List Rule × Nat) e => e.2) chosen field.snd'
  exact optionGetDWithInput mapped ((snd Es N).prod (const false))

private theorem rename_poly :
    ComputableInPolyTime (fun p : List Rule × Literal Nat =>
      SignedPropagationSubstitution.rename (lookup p.1) p.2) (encPair Es L) L := by
  let l := snd Es L
  let read := lookup_poly.comp ((fst Es L).prod l.fst')
  exact read.fst'.prod (value_poly.comp (l.snd'.prod read.snd'))

attribute [local irreducible] SignedPropagationSubstitution.rename in
theorem table_rewrite_poly :
    ComputableInPolyTime (fun p : List Rule × Rows => SignedPropagationSubstitution.rewrite (lookup p.1) p.2)
      (encPair Es F) F := by
  let atLit := fst (encPair Es R) L
  let rename := rename_poly.comp (atLit.fst'.prod (snd (encPair Es R) L))
  let row := mapWithInput (f := fun (p : List Rule × Clause') l => SignedPropagationSubstitution.rename (lookup p.1) l)
    (snd Es R) rename
  let stream := mapWithInput (f := fun (p : List Rule × Rows) r =>
    r.map (SignedPropagationSubstitution.rename (lookup p.1)))
    (snd Es F) (row.comp ((fst (encPair Es F) R).fst'.prod (snd (encPair Es F) R)))
  exact (filter (bool_not.comp HornPair.tautology_poly)).comp stream

theorem rewrite_poly :
    ComputableInPolyTime (fun p : List Rule × Rows => rewrite p.1 p.2) (encPair Es F) F :=
  ((AutarkyProfile.dedup_poly R).comp table_rewrite_poly).comp ((table_poly.comp (fst Es F)).prod (snd Es F))

attribute [local irreducible] rewrite plan in
theorem batch_poly : ComputableInPolyTime batch F F := rewrite_poly.comp (plan_poly.prod id')

attribute [local irreducible] Contextual.solve batch narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let fallback := narrow_poly.ite (Contextual.solve_poly.comp batch_poly) (const none)
  let program := optionElimWithInput (body := fun (_ : Rows) b => some b)
    Contextual.solve_poly fallback ((optionSome B).comp (snd F B))
  exact program.of_enc_eq (fun f => by unfold solve; cases Contextual.solve f <;> rfl)

#print axioms anyCandidate_poly
#print axioms candidate_poly
#print axioms plan_poly
#print axioms address_poly
#print axioms table_poly
#print axioms table_rewrite_poly
#print axioms batch_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed
