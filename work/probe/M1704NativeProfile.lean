import ResidualTwoWideBinaryClosure
import ResidualImplicationSyndromeScaffoldModNineSignedTriplesNative

namespace CanonicalResidual.TwoWideBinaryClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base falsifiable falsifiable_poly)
open TwoClauseConsequences (learns)

namespace Prior
export CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples
  (decideCNF_poly)
end Prior

set_option maxHeartbeats 1850000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev OB := encOption B
private abbrev P := encPair C (encPair C C)
private abbrev W := encPair B C
private abbrev O := GuardImplicationTable.encOracle
private abbrev S := encPair P C
private abbrev Pass := encPair (encPair O C) (encPair C C)
private abbrev End := encPair P (encPair C C)

#eval IO.println "Starting prepare_poly"
theorem prepare_poly : ComputableInPolyTime prepare C P := by
  have small : ComputableInPolyTime base C C := filter (unary_le' (length_list L) (const 2))
  have wide : ComputableInPolyTime TwoClauseConsequences.wideRows C C :=
    filter (unary_lt' (const 2) (length_list L))
  have words : ComputableInPolyTime TwoClauseConsequences.candidates C C :=
    (ConsequenceClosure.shortWords_poly L 2).comp GuardImplicationTable.vertices_poly
  exact small.prod (wide.prod words)

#eval IO.println "Starting frame_poly"
private theorem frame_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => frame p.1 p.2) S C :=
  listAppend' (fst P C).fst' (snd P C)

#eval IO.println "Starting step_poly"
theorem step_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => step p.1 p.2) S C := by
  let input := fst P C
  let prior := snd P C
  let oracle := GuardImplicationTable.build_poly.comp frame_poly
  let data := (oracle.prod input.snd'.fst').prod (prior.prod input.snd'.snd')
  let outer := fst Pass R
  let row := snd Pass R
  let hit := TwoClauseConsequences.learns_poly.comp (outer.fst'.prod row)
  let keep := contains outer.snd'.fst' row
  let choose := filterWithInput
    (test := fun (p : (GuardImplicationTable.Oracle × CNF Nat) × (CNF Nat × CNF Nat)) r =>
      p.2.1.contains r || learns p.1.1 p.1.2 r)
    (snd (encPair O C) (encPair C C)).snd' (bool_or' keep hit)
  exact choose.comp data

#eval IO.println "Starting tick_poly"
theorem tick_poly : ComputableInPolyTime (fun p : Problem × Work => tick p.1 p.2) (encPair P W) W := by
  let state := snd P W
  let finish := step_poly.comp ((fst P W).prod state.snd')
  have compare : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => (p.1 == p.2,p.1))
      (encPair C C) W := (beq (fst C C) (snd C C)).prod (fst C C)
  have emit := compare.comp (finish.prod state.snd')
  refine (state.fst'.ite' state emit).of_enc_eq ?_
  rintro ⟨p,b,rows⟩
  cases b <;> rfl

#eval IO.println "Starting close_poly"
theorem close_poly : ComputableInPolyTime close P C := by
  let fuel := (length_list R).comp (snd C (encPair C C)).snd'
  let init := const (encIn := P) (encOut := W) (false,[])
  have initial (p : Problem) : Valid p (false,[]) := ⟨List.nil_sublist _,by simp⟩
  have bounded (p : Problem) (w : Work) (good : Valid p w) : (W w).length ≤ (P p).length+3 := by
    have facts := length_encList_sublist R good.1
    change (C w.2).length ≤ (C p.2.2).length at facts
    have flag : (B w.1).length = 1 := by cases w.1 <;> rfl
    change (encPair B C w).length ≤ (encPair C (encPair C C) p).length+3
    rw [length_encPair,flag,length_encPair,length_encPair]
    omega
  have loop := (iterateWith_spec (step := tick) (id' (encIn := P)) fuel init tick_poly
    (fun p _ w => Valid p w) initial
    (fun _ _ _ _ prior => (tick_spec prior).1)
    (size := fun p => (P p).length+3) (.self.add (.const 3))
    (fun p _ w _ h => bounded p w h)).1
  exact (snd B C).comp loop

#eval IO.println "Starting closedFormula_poly"
theorem closedFormula_poly : ComputableInPolyTime closedFormula C C :=
  listAppend' id' (close_poly.comp prepare_poly)

#eval IO.println "Starting certify_poly"
theorem certify_poly : ComputableInPolyTime (fun p : Problem × CNF Nat => certify p.1 p.2) S OB := by
  let ctx := encPair O C
  let handle := fst O C
  let oracle := GuardImplicationTable.build_poly.comp frame_poly
  let data := oracle.prod (fst P C).snd'.fst'
  let test := falsifiable_poly.comp ((fst ctx R).fst'.prod (snd ctx R))
  let all := allWithInput (test := fun (p : GuardImplicationTable.Oracle × CNF Nat) r => !falsifiable p.1 r)
    (snd O C) (bool_not.comp test)
  let ok := all.ite' (const (some true)) (const (encOut := OB) none)
  exact (handle.fst'.ite' (const (some false)) ok).comp data

#eval IO.println "Starting finish_poly"
theorem finish_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : Problem × CNF Nat × CNF Nat => finish k cap p.1 p.2.1 p.2.2) End OB := by
  let data := snd P (encPair C C)
  let verdict := certify_poly.comp ((fst P (encPair C C)).prod data.snd')
  let solve := (Prior.decideCNF_poly k cap).comp (listAppend' data.fst' data.snd')
  refine (optionElimWithInput (body := fun (_ : Problem × CNF Nat × CNF Nat) b => some b)
    verdict solve ((optionSome B).comp (snd End B))).of_enc_eq ?_
  rintro ⟨p,f,rows⟩
  unfold finish
  cases certify p rows <;> rfl

#eval IO.println "Starting tryClosed_poly"
theorem tryClosed_poly (k cap : Nat) : ComputableInPolyTime (tryClosed k cap) C OB := by
  have ready : ComputableInPolyTime (fun f : CNF Nat => (prepare f,f)) C (encPair P C) :=
    prepare_poly.prod id'
  let p := fst P C
  let f := snd P C
  have work : ComputableInPolyTime (fun t : Problem × CNF Nat => (t.1,t.2,close t.1)) (encPair P C) End :=
    p.prod (f.prod (close_poly.comp p))
  exact ((finish_poly k cap).comp work).comp ready

#eval IO.println "Starting decideCNF_poly"
theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (tryClosed_poly k cap) (Prior.decideCNF_poly k cap)
    ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases tryClosed k cap f <;> rfl

end CanonicalResidual.TwoWideBinaryClosure

