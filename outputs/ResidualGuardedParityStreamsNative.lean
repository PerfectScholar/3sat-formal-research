import ResidualGuardedParityStreams
import ResidualUniqueAutarky

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encInstruction := encPair encNat (encPair encBool (encPair encBool encBool))
private abbrev encProgram := encList encInstruction
private abbrev encState := encPair encBool encBool
private abbrev encJoint := encPair encState encState
private abbrev encLayer := encPair encInstruction encInstruction
private abbrev encSeen := encList encJoint
private abbrev encLayers := encList encLayer

theorem takeBit_poly :
    ComputableInPolyTime (fun p : (Instruction × State) × Bool => takeBit p.1.1 p.1.2 p.2)
      (encPair (encPair encInstruction encState) encBool) encState := by
  let h := fst (encPair encInstruction encState) encBool
  let b := snd (encPair encInstruction encState) encBool
  let cmd := h.fst'.snd'
  let ok := h.snd'.fst'
  let memory := h.snd'.snd'
  let matchMem := bool_not.comp (bool_xor.comp (memory.prod b))
  let matchLit := bool_not.comp (bool_xor.comp (cmd.snd'.snd'.prod b))
  let seen := bool_or' memory matchLit
  let compare := cmd.snd'.fst'.ite ((bool_and' ok matchMem).prod memory) (ok.prod b)
  let disjoin := cmd.snd'.fst'.ite ((bool_and' ok seen).prod (const false)) (ok.prod seen)
  exact (cmd.fst'.ite compare disjoin).of_enc_eq (fun p => by
    rcases p with ⟨⟨⟨v,tag,last,sgn⟩,⟨ok,mem⟩⟩,b⟩
    cases tag <;> cases last <;> cases sgn <;> cases ok <;> cases mem <;> cases b <;> rfl)

private theorem pairStep_poly :
    ComputableInPolyTime (fun p : (Layer × Joint) × Bool => pairStep p.1.1 p.1.2 p.2)
      (encPair (encPair encLayer encJoint) encBool) encJoint := by
  let h := fst (encPair encLayer encJoint) encBool
  let b := snd (encPair encLayer encJoint) encBool
  exact (takeBit_poly.comp ((h.fst'.fst'.prod h.snd'.fst').prod b)).prod
    (takeBit_poly.comp ((h.fst'.snd'.prod h.snd'.snd').prod b))

private theorem successors_poly :
    ComputableInPolyTime (fun p : List Joint × Layer => successors p.2 p.1)
      (encPair encSeen encLayer) encSeen := by
  let layer := (fst (encPair encSeen encLayer) encJoint).snd'
  let state := snd (encPair encSeen encLayer) encJoint
  have emit (b : Bool) := pairStep_poly.comp ((layer.prod state).prod (const b))
  have all := flatMapWithInput (f := fun (p : List Joint × Layer) s =>
    [pairStep p.2 s false,pairStep p.2 s true]) (fst encSeen encLayer)
    (cons' (emit false) (cons' (emit true) (const ([] : List Joint))))
  exact (AutarkyProfile.dedup_poly encJoint).comp all

private theorem seen_bits (xs : List Joint) : (encSeen xs).length ≤ 64*xs.length := by
  have each (s : Joint) : (encJoint s).length ≤ 30 := by
    rcases s with ⟨⟨a,b⟩,⟨c,d⟩⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  induction xs with
  | nil => decide
  | cons s rest ih =>
    have size := each s
    simp only [encSeen,encList_cons,List.length_append,length_frame,List.length_cons] at ih ⊢
    omega

theorem reached_poly : ComputableInPolyTime (fun ps : List Layer => reached ps) encLayers encSeen := by
  let inv (_ : List Layer) (_ : List Layer) (state : List Joint) := state.length ≤ 16
  have machine := foldl_spec (step := fun cur p => successors p cur) (id' (encIn := encLayers))
    (const ([(start,start)] : List Joint)) successors_poly inv
    (fun _ => by decide) (fun _ _ cur p _ _ => successors_count p cur)
    (PolyBounded.const 1024) (fun _ _ cur _ h => (seen_bits cur).trans (Nat.mul_le_mul_left 64 h))
  exact machine.1

theorem common_poly : ComputableInPolyTime (fun p : Program × Program => commonSolve p.1 p.2)
    (encPair encProgram encProgram) encBool := by
  let j := snd encSeen encJoint
  have judge : ComputableInPolyTime (fun p : List Joint × Joint => accepts p.2)
      (encPair encSeen encJoint) encBool := bool_and' j.fst'.fst' j.snd'.fst'
  have check := anyWithInput (test := fun (_ : List Joint) s => accepts s) id' judge
  exact check.comp (reached_poly.comp (zip encInstruction encInstruction))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.common_poly
