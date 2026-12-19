import ResidualCyclicWindowDegreeThreeGroup
import ResidualCyclicWindowDegreeTwoSaturationNative
import ResidualPhaseRelativeBorderNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeThreeGroup

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open DegreeTwoBatch (extend settle settle_sat settle_poly settledBinary settledBinary_exact settledBinary_poly
  settledFirst settledFirst_exact settledFirst_poly)
open ProjectionWidth.RelativeBorder (Border Phase phases patch hull hull_poly evalTable evalTable_poly)
open PairProjection.ThreeBoundary (assignment)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 7500000
set_option maxRecDepth 10000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair N (encPair N N)
private abbrev S := encPair B (encPair B B)
private abbrev P := encList S
private abbrev I := encPair F Ns
private abbrev O := encOption B
private abbrev OF := encOption F

theorem keys_poly : ComputableInPolyTime degreeThreeKeys F (encList Ns) := by
  let degree := (length_list N).comp neighbor_names_poly
  have exactThree : ComputableInPolyTime
      (fun p : Formula × Nat => decide ((neighborNames p.1 p.2).length = 3)) (encPair F N) B :=
    (beq degree (const 3)).of_enc_eq (fun q => by
      apply congrArg encBool
      change decide ((neighborNames q.1 q.2).length = 3) = ((neighborNames q.1 q.2).length == 3)
      rw [Bool.eq_iff_iff]
      simp)
  let found := filterWithInput (encIn := F)
    (test := fun (f : Formula) v => decide ((neighborNames f v).length = 3))
    (CNF.computableInPolyTime_distinctVars N) exactThree
  exact DegreeTwoBatch.keys_poly.comp (id'.prod found)

theorem bucket_poly : ComputableInPolyTime (fun q : Formula × List Nat => bucket q.1 q.2) I Ns := by
  let q := fst I N
  let near := neighbor_names_poly.comp (q.fst'.prod (snd I N))
  exact filterWithInput ((CNF.computableInPolyTime_distinctVars N).comp (fst F Ns)) (beq near q.snd')

private theorem border_poly : ComputableInPolyTime border Ns E := by
  let nth (i : Nat) := listGetD_binary (encA := N) 0 (id' (encIn := Ns)) (const i)
  exact (nth 0).prod ((nth 1).prod (nth 2))

theorem evalAssignment_poly :
    ComputableInPolyTime (fun q : Formula × Border × Phase => q.1.eval (assignment q.2.1 q.2.2))
      (encPair F (encPair E S)) B := by
  let info := encPair E S
  let base := encPair F info
  let row := encPair base R
  let input := (fst row L).fst'.snd'
  let l := snd row L
  let e := input.fst'
  let s := input.snd'
  let bit := (beq l.fst' e.fst').ite s.fst' ((beq l.fst' e.snd'.fst').ite s.snd'.fst'
    ((beq l.fst' e.snd'.snd').ite s.snd'.snd' (const false)))
  have lit : ComputableInPolyTime (fun q : ((Formula × Border × Phase) × Clause Nat) × Literal Nat =>
      q.2.eval (assignment q.1.1.2.1 q.1.1.2.2)) (encPair row L) B :=
    (beq bit l.snd').of_enc_eq (fun q => by simp [Literal.eval,assignment,patch,Function.update_apply])
  let check := anyWithInput (test := fun (q : (Formula × Border × Phase) × Clause Nat) (l : Literal Nat) =>
    l.eval (assignment q.1.2.1 q.1.2.2)) (snd base R) lit
  exact allWithInput (test := fun (q : Formula × Border × Phase) (c : Clause Nat) =>
    c.eval (assignment q.2.1 q.2.2)) (fst F info) check

theorem states_poly : ComputableInPolyTime (fun q : Formula × List Nat => states q.1 q.2) I P := by
  let prep := encPair F (encPair Ns E)
  let prepared := (fst F Ns).prod (bucket_poly.prod (border_poly.comp (snd F Ns)))
  let point := encPair prep S
  let q := fst point N
  let pivot := q.fst'.fst'.prod (snd point N)
  let settings := q.fst'.snd'.snd'.prod q.snd'
  let evaluates (b : Bool) := evalAssignment_poly.comp (((BoundedPivot.phase_poly b).comp pivot).prod settings)
  let allPivots := allWithInput (test := fun (p : (Formula × List Nat × Border) × Phase) v =>
    extend p.1.1 v (assignment p.1.2.2 p.2))
    (fst prep S).snd'.fst' (bool_or' (evaluates false) (evaluates true))
  let tests := filterWithInput (test := fun (p : Formula × List Nat × Border) s =>
    p.2.1.all fun v => extend p.1 v (assignment p.2.2 s)) (const phases) allPivots
  exact tests.comp prepared

private theorem missing_poly : ComputableInPolyTime
    (fun q : (Border × List Phase) × Formula => missing q.1.1 q.1.2 q.2) (encPair (encPair E P) F) P := by
  let context := encPair (encPair E P) F
  let info := fst context S
  let state := snd context S
  let allowed := contains info.fst'.snd' state
  let keeps := evalTable_poly.comp ((info.fst'.fst'.prod state).prod info.snd')
  exact filterWithInput (test := fun (q : (Border × List Phase) × Formula) s =>
    !q.1.2.contains s && evalTable q.1.1 s q.2) (const phases) (bool_and' (bool_not.comp allowed) keeps)

theorem offer_poly : ComputableInPolyTime (fun q : Formula × List Nat => offer q.1 q.2) I OF := by
  let request := encPair E P
  let ready := (border_poly.comp (snd F Ns)).prod states_poly
  let addRows := id'.prod (hull_poly.comp (snd I request))
  let info := fst (encPair I request) F
  let rows := snd (encPair I request) F
  let ok := (listIsEmpty' S).comp (missing_poly.comp (info.snd'.prod rows))
  let outside := TwoTerminal.outsideRows_poly.comp (info.fst'.fst'.prod (bucket_poly.comp info.fst'))
  let answer := (optionSome F).comp (listAppend' outside rows)
  exact (ok.ite answer (const none)).comp (addRows.comp (id'.prod ready))

theorem next_poly : ComputableInPolyTime next F OF :=
  findSome_poly (offer := fun f ks => offer f ks) keys_poly offer_poly

def groupPass (f : Formula) : Option Bool := (next f).bind settledBinary

theorem groupPass_exact {f : Formula} {b : Bool} (out : groupPass f = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨g,found,value⟩ := Option.bind_eq_some_iff.mp out
  exact (settledBinary_exact value).trans (next_exact found)

theorem groupPass_poly : ComputableInPolyTime groupPass F O := by
  let machine := optionElimWithInput (body := fun (_ : Formula) (g : Formula) => settledBinary g)
    next_poly (const none) (settledBinary_poly.comp (snd F F))
  exact machine.of_enc_eq (fun f => by cases found : next f <;> simp [groupPass,found])

def onCore (f : Formula) : Option Bool :=
  (TwoTerminal.finishBinary f).orElse (fun _ => groupPass f)

def solve (f : Formula) : Option Bool := onCore (settle f)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable :=
  (orElse_sound (fun _ => TwoTerminal.finishBinary_sound) (fun _ => groupPass_exact) out).trans (settle_sat f)

theorem solve_poly : ComputableInPolyTime solve F O :=
  (orElse_poly TwoTerminal.finishBinary_poly groupPass_poly).comp settle_poly

def groupFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (solve (wireQuotient q)).orElse (fun _ => settledFirst d q)
  else none

theorem groupFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : groupFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold groupFirst at out
  split at out
  · rename_i distinct
    exact orElse_sound (fun _ h => (solve_exact h).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
      (fun _ => settledFirst_exact) out
  · contradiction

theorem groupFirst_poly (d : Nat) : ComputableInPolyTime (groupFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly (solve_poly.comp wireQuotient_poly) (settledFirst_poly d)) (const none)

theorem groupFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : settledFirst d q = some b) :
    groupFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : solve (wireQuotient q) with
    | none => simp [groupFirst,distinct,fast,old]
    | some c =>
      have found : groupFirst d q = some c := by simp [groupFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((groupFirst_exact found).trans (settledFirst_exact old).symm)
      exact same ▸ found
  · simp [settledFirst,distinct] at old

#print axioms offer_poly
#print axioms next_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms groupFirst_exact
#print axioms groupFirst_poly
#print axioms groupFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeThreeGroup
