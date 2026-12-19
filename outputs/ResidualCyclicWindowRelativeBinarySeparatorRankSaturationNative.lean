import ResidualCyclicWindowRelativeBinarySeparatorRankSaturation
import ResidualBinaryTorsoTwoCutEarlyNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open AffineFrameConsequences (hull hull_poly)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open BinaryTorsoPath.Articulation.Contraction (Entry)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev D := encPair Ns (encPair B B)
private abbrev Ds := encList D
private abbrev Q := encPair S N
private abbrev H := encPair S S
private abbrev Ch := encPair N Ds
private abbrev T := encPair B S
private abbrev U := encPair S T

theorem eligible_poly :
    ComputableInPolyTime (fun p : State × State => eligible p.1 p.2) H Ns := by
  let active := candidates_poly.comp (fst H N).snd'
  exact filterWithInput (test := fun (p : State × State) v => (candidates p.2).contains v)
    (candidates_poly.comp (fst S S)) (contains active (snd H N))

attribute [local irreducible] selected in
private theorem offer_poly (cap : Nat) : ComputableInPolyTime (offer cap) Q (encOption Ch) := by
  let ps := selected_poly cap
  let blank := (listIsEmpty' D).comp ps
  exact blank.ite (const none) ((optionSome Ch).comp ((snd S N).prod ps))

attribute [local irreducible] offer eligible in
theorem pick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × State => pick cap p.1 p.2) H (encOption Ch) := by
  let f := (offer_poly cap).comp ((fst H N).snd'.prod (snd H N))
  let find := findWithInput (test := fun (p : State × State) v => (offer cap (p.2,v)).isSome)
    eligible_poly (optionIsSome f)
  have search := optionElimWithInput (body := fun (p : State × State) v => offer cap (p.2,v))
    find (const none) f
  apply search.of_enc_eq
  intro p
  rw [pick,← CanonicalResidual.BinaryTorsoPath.TwoCut.Early.find_bind]
  cases ((eligible p.1 p.2).find? (fun v => (offer cap (p.2,v)).isSome)) <;> rfl

attribute [local irreducible] pick replace in
private theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Snapshot => tick cap p.1 p.2) U T := by
  let start := fst S T
  let status := snd S T
  let next := (pick_poly cap).comp (start.prod status.snd')
  let chosen := snd U Ch
  let stored := (fst U Ch).snd'.snd'
  let rewrite := replace_poly.comp ((stored.prod chosen.fst').prod chosen.snd')
  let changed := (const false (encOut := B)).prod rewrite
  let unchanged := (const true (encOut := B)).prod status.snd'
  have active := optionElimWithInput
    (body := fun (p : State × Snapshot) (c : Choice) => (false,replace ((p.2.2,c.1),c.2)))
    next unchanged changed
  exact status.fst'.ite status active

private theorem tick_growth (cap : Nat) (start : State) (status : Snapshot) :
    (T (tick cap start status)).length ≤ (T status).length + (F (budgetRows start)).length := by
  rcases status with ⟨done,cur⟩
  cases done with
  | true => exact Nat.le_add_right _ _
  | false =>
    cases h : pick cap start cur with
    | none =>
      have turned : tick cap start (false,cur) = (true,cur) := by simp [tick,h]
      rw [turned]
      simp [T,encBool_apply]
    | some p =>
      obtain ⟨used,eq,_⟩ := pick_spec h
      have turned : tick cap start (false,cur) = (false,replace ((cur,p.1),p.2)) := by
        simp [tick,h]
      rw [turned,eq]
      change (T (false,contract cap (cur,p.1))).length ≤
        (T (false,cur)).length + (F (budgetRows start)).length
      simp only [T,length_encPair,encBool_apply,List.length_singleton]
      have growth : (S (contract cap (cur,p.1))).length ≤
          (S cur).length + (F (budgetRows start)).length :=
        contract_growth (cur := cur) (mem_eligible.mp used).1 cap
      simp only [S,length_encPair] at growth
      omega

attribute [local irreducible] tick candidates in
theorem run_poly (cap : Nat) : ComputableInPolyTime (run cap) S S := by
  let state := (const false (encOut := B)).prod (id' (encIn := S))
  let advance := (tick_poly cap).comp (fst U N)
  have loop := foldlWith_of_bounded_growth (step := fun start status (_ : Nat) => tick cap start status)
    (id' (encIn := S)) candidates_poly state advance budgetRows_poly.polyBounded_length
    (fun start status _ _ => tick_growth cap start status)
  exact loop.snd'

def decideReduced (cap : Nat) (s : State) : Option Bool :=
  let t := run cap s
  ComponentRank.solveParts cap t (hull t.2)

theorem decideReduced_exact {cap : Nat} {s : State} {b : Bool}
    (small : Small s.2) (out : decideReduced cap s = some b) :
    b = true ↔ Satisfiable s := by
  let t := run cap s
  change ComponentRank.solveParts cap t (hull t.2) = some b at out
  have width : Small t.2 := run_width (cap := cap) small
  have yes : b = true ↔ Satisfiable t :=
    ComponentRank.solveParts_exact (fun _ => AffineFrameConsequences.hull_holds width) out
  exact yes.trans (run_sat cap s)

attribute [local irreducible] run ComponentRank.solveParts hull in
theorem decideReduced_poly (cap : Nat) : ComputableInPolyTime (decideReduced cap) S O :=
  ((ComponentRank.solveParts_poly cap).comp (id'.prod (hull_poly.comp (snd G F)))).comp (run_poly cap)

def readClosed (cap : Nat) (s : State) : Option Bool :=
  let facts := hull s.2
  (SeparatorRank.decideGiven cap s facts).orElse
    (fun _ => decideReduced cap (ComponentRank.enriched s facts))

private theorem readClosed_exact {cap : Nat} {s : State} {b : Bool}
    (small : Small s.2) (scope : ∀ e ∈ s.1,e.vars ⊆ s.2.vars)
    (out : readClosed cap s = some b) : b = true ↔ Satisfiable s := by
  let facts := hull s.2
  let t := ComponentRank.enriched s facts
  change (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideReduced cap t) = some b at out
  have enrich : Satisfiable t ↔ Satisfiable s :=
    ComponentRank.enriched_sat (fun _ => AffineFrameConsequences.hull_holds small)
  exact orElse_sound (fun _ => SeparatorRank.decideGiven_exact small scope)
    (fun _ h => (decideReduced_exact (s := t) small h).trans enrich) out

attribute [local irreducible] SeparatorRank.decideGiven decideReduced hull in
private theorem readClosed_poly (cap : Nat) : ComputableInPolyTime (readClosed cap) S O := by
  let state := fst S G
  let facts := snd S G
  have enriched : ComputableInPolyTime (fun p : State × XORSAT.System => ComponentRank.enriched p.1 p.2)
      (encPair S G) S := by
    change ComputableInPolyTime (fun p : State × XORSAT.System => (p.1.1 ++ p.2,p.1.2)) (encPair S G) S
    exact (listAppend' state.fst' facts).prod state.snd'
  exact (orElse_poly (SeparatorRank.decideGiven_poly cap) ((decideReduced_poly cap).comp enriched)).comp
    (id'.prod (hull_poly.comp (snd G F)))

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then readClosed cap (FrameClosure.closedState s) else none

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at out
  split at out
  · rename_i on
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp on r hr)
    exact (readClosed_exact (FrameClosure.closedState_width width)
      (FrameClosure.closedState_scope s) out).trans (FrameClosure.closedState_sat width)
  · contradiction

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : SeparatorRank.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold SeparatorRank.solveMixed at old
  split at old
  · rename_i enabled
    unfold solveMixed
    rw [ite_eq_left enabled]
    let closed := FrameClosure.closedState s
    let facts := hull closed.2
    change SeparatorRank.decideGiven cap closed facts = some b at old
    change (SeparatorRank.decideGiven cap closed facts).orElse
      (fun _ => decideReduced cap (ComponentRank.enriched closed facts)) = some b
    rw [old]
    rfl
  · contradiction

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms run_poly
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.Saturation
