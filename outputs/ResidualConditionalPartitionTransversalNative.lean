import ResidualConditionalPartitionTransversalFree
import ResidualTwoTerminalNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)

set_option maxRecDepth 9000
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Lit := encPair N B
private abbrev RowE := encList Lit
private abbrev Cells := encList (encPair N (encPair N B))
private abbrev S := encPair N (encPair Cells Cells)
private abbrev K := encList N
private abbrev SK := encPair S K
private abbrev V := encPair SK N
private abbrev W := encPair SK C
private abbrev TagE := encPair B N
private abbrev Q := encQuery
private abbrev P := encPair Q N
private abbrev R := encPair C C

theorem names_poly : ComputableInPolyTime names S K := by
  let s := id' (encIn := S)
  let all := listAppend' s.snd'.fst' s.snd'.snd'
  let nms := (map (fst N (encPair N B))).comp all
  exact filterWithInput nms (bne (snd S N) (fst S N).fst')

theorem tag_poly (b : Bool) :
    ComputableInPolyTime (fun p : Switch × Nat => tagAt p.1 b p.2) (encPair S N) TagE :=
  class_on_phase_poly.comp ((fst S N).prod ((const b).prod (snd S N)))

private theorem tie_poly (b : Bool) :
    ComputableInPolyTime (fun p : ((Switch × Keys) × Nat) × Nat => tagAt p.1.1.1 b p.2 ==
      tagAt p.1.1.1 b p.1.2) (encPair V N) B := by
  let input := fst V N
  let s := input.fst'.fst'
  exact beq ((tag_poly b).comp (s.prod (snd V N))) ((tag_poly b).comp (s.prod input.snd'))

theorem coverage_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Switch × Keys) × Nat => coverage p.1.1 p.1.2 b p.2) V B :=
  anyWithInput (fst SK N).snd' (tie_poly b)

private theorem separated_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Switch × Keys) × Nat => separated p.1.1 p.1.2 b p.2) V B :=
  allWithInput (fst SK N).snd'
    (bool_or' (beq (fst V N).snd' (snd V N)) (bool_not.comp (tie_poly b)))

theorem check_poly : ComputableInPolyTime (fun p : Switch × Keys => check p.1 p.2) SK B := by
  let appears := contains (names_poly.comp (fst SK N).fst') (snd SK N)
  let listed := allWithInput (test := fun (p : Switch × Keys) v => (names p.1).contains v) (snd S K) appears
  let cover := allWithInput (test := fun (p : Switch × Keys) u => coverage p.1 p.2 false u && coverage p.1 p.2 true u)
    (names_poly.comp (fst S K)) (bool_and' (coverage_poly false) (coverage_poly true))
  let split := allWithInput (test := fun (p : Switch × Keys) u => separated p.1 p.2 false u && separated p.1 p.2 true u)
    (snd S K) (bool_and' (separated_poly false) (separated_poly true))
  exact bool_and' (bool_and' listed cover) split

theorem chosen_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Switch × Keys) × Nat => chosen p.1.1 p.1.2 b p.2) V N := by
  let u := snd SK N
  let guard := (fst SK N).fst'.fst'
  let found := findWithInput (test := fun (p : (Switch × Keys) × Nat) v =>
    tagAt p.1.1 b v == tagAt p.1.1 b p.2) (fst SK N).snd' (tie_poly b)
  exact (beq u guard).ite u (optionGetDWithInput found u)

private theorem subst_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Switch × Keys) × Nat => substAt p.1.1 p.1.2 b p.2) V Lit := by
  let u := snd SK N
  let s := (fst SK N).fst'
  let rep := chosen_poly b
  let atName := base_on_phase_poly.comp (s.prod ((const b).prod u))
  let atRep := base_on_phase_poly.comp (s.prod ((const b).prod rep))
  exact rep.prod (bool_xor.comp (atName.prod atRep))

private theorem rename_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Switch × Keys) × Literal Nat =>
      SignedPropagationSubstitution.rename (substAt p.1.1 p.1.2 b) p.2) (encPair SK Lit) Lit := by
  let l := snd SK Lit
  let sub := (subst_poly b).comp ((fst SK Lit).prod l.fst')
  exact (sub.fst'.prod (sub.snd'.ite (bool_not.comp l.snd') l.snd')).of_enc_eq
    (fun _ => rfl)

private theorem taut_poly :
    ComputableInPolyTime (SignedPropagationSubstitution.tautology : Clause Nat → Bool) RowE B := by
  let l := snd RowE Lit
  exact anyWithInput (test := fun (r : Clause Nat) x => r.contains (PropagationRepair.opposite x))
    id' (contains (fst RowE Lit) (l.fst'.prod (bool_not.comp l.snd')))

theorem image_poly (b : Bool) :
    ComputableInPolyTime (fun p : (Switch × Keys) × CNF Nat => image p.1.1 p.1.2 b p.2) W C := by
  let ctx := fst SK C
  let f := snd SK C
  let restrict := CanonicalResidual.TwoTerminal.restrict_poly.comp (f.prod (ctx.fst'.fst'.prod (const b)))
  let r := encPair SK RowE
  let row := mapWithInput (f := fun (p : (Switch × Keys) × Clause Nat) l =>
    SignedPropagationSubstitution.rename (substAt p.1.1 p.1.2 b) l) (snd SK RowE)
    ((rename_poly b).comp ((fst r Lit).fst'.prod (snd r Lit)))
  let all := mapWith row (fst SK C) (snd SK C)
  exact (filter (bool_not.comp taut_poly)).comp (all.comp (ctx.prod restrict))

theorem images_poly :
    ComputableInPolyTime (fun p : (Switch × Keys) × CNF Nat => images p.1.1 p.1.2 p.2) W R :=
  (image_poly false).prod (image_poly true)

def projectUsing (p : (Query × Nat) × Keys) : Option Residual :=
  (Recovery.recoverAt p.1).bind fun s =>
    if check s p.2 then some (images s p.2 p.1.1.2) else none

theorem projectUsing_exact {p : (Query × Nat) × Keys} {out : Residual}
    (hit : projectUsing p = some out) :
    Satisfiable out ↔ ∃ a : Assignment,CanonicalResidual.PhaseJoin.AffineUnitPropagation.Holds p.1.1 a := by
  unfold projectUsing at hit
  obtain ⟨s,known,h⟩ := Option.bind_eq_some_iff.mp hit
  split at h
  · rename_i checked
    obtain rfl := Option.some.inj h
    exact snapshot_image_exact known ((check_exact ..).mp checked)
  · cases h

private abbrev I := encPair P K

theorem projectUsing_poly : ComputableInPolyTime projectUsing I (encOption R) := by
  let frame := Recovery.recoverAt_poly.comp (fst P K)
  let payload := fst I S
  let chart := snd I S
  let chosen := chart.prod payload.snd'
  let ok := check_poly.comp chosen
  let made := images_poly.comp (chosen.prod payload.fst'.fst'.snd')
  let branch := ok.ite ((optionSome R).comp made) (const none)
  let done := optionElimWithInput (body := fun (p : (Query × Nat) × Keys) (s : Switch) =>
    if check s p.2 then some (images s p.2 p.1.1.2) else none) frame (const none) branch
  exact done.of_enc_eq (fun p => by cases h : Recovery.recoverAt p.1 <;> simp [projectUsing,h])

set_option maxHeartbeats 16000000 in
theorem raw_crossed_projects_to_empty :
    projectUsing ((CanonicalResidual.AlternatingCycleParity.input 2,0),[1,3]) = some ([],[]) := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal
