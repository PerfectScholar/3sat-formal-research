import ResidualCyclicWindowSharedPairProjection
import ResidualCyclicWindowDegreeThreeGroupNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open DegreeTwoBatch (extend settle settle_sat settle_poly settledBinary settledBinary_exact settledBinary_poly)
open DegreeThreeGroup (evalAssignment_poly groupFirst groupFirst_exact groupFirst_poly)
open ProjectionWidth.RelativeBorder (Phase phases hull_poly evalTable evalTable_poly)
open PairProjection.ThreeBoundary (assignment uncovered)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev D := encPair N (encPair N N)
private abbrev S := encPair B (encPair B B)
private abbrev P := encList S
private abbrev U := encPair B B
private abbrev Us := encList U
private abbrev T := encPair N P
private abbrev K := encList T
private abbrev I := encPair F E
private abbrev J := encPair F (encPair E (encPair Ns N))
private abbrev Board := encPair E (encPair K Us)
private abbrev OF := encOption F
private abbrev O := encOption B

theorem livePairs_poly : ComputableInPolyTime livePairs K Us := by
  let context := encPair K U
  let q := fst context T
  let pos := (snd context T).snd'
  let state (bit : Bool) := q.snd'.fst'.prod (q.snd'.snd'.prod (const (encOut := B) bit))
  let live := allWithInput (test := fun (p : Bank × (Bool × Bool)) t =>
    t.2.contains (p.2.1,p.2.2,false) || t.2.contains (p.2.1,p.2.2,true))
    (fst K U) (bool_or' (contains pos (state false)) (contains pos (state true)))
  exact filterWithInput (test := fun (b : Bank) s =>
    b.all fun t => t.2.contains (s.1,s.2,false) || t.2.contains (s.1,s.2,true))
    (const TwoTerminal.bits) live

private theorem trim_poly :
    ComputableInPolyTime (fun q : List (Bool × Bool) × List Phase => trim q.1 q.2) (encPair Us P) P := by
  let pair := encPair Us P
  let s := snd pair S
  exact filterWithInput (snd Us P) (contains (fst pair S).fst' (s.fst'.prod s.snd'.fst'))

private theorem uncovered_poly :
    ComputableInPolyTime (fun q : ProjectionWidth.RelativeBorder.Border × List Phase => uncovered q.1 q.2)
      (encPair D P) P := by
  let input := encPair D P
  let expanded := encPair input F
  let q := fst expanded S
  let s := snd expanded S
  let accepts := evalTable_poly.comp ((q.fst'.fst'.prod s).prod q.snd')
  let forbidden := bool_not.comp (contains q.fst'.snd' s)
  let bad := filterWithInput (test := fun (q : (ProjectionWidth.RelativeBorder.Border × List Phase) × Formula) s =>
    !q.1.2.contains s && evalTable q.1.1 s q.2) (const phases) (bool_and' forbidden accepts)
  exact bad.comp (id'.prod hull_poly)

private theorem prepared_poly : ComputableInPolyTime (fun q : Ends × Bank => (q.1,q.2,livePairs q.2))
    (encPair E K) Board :=
  (fst E K).prod ((snd E K).prod (livePairs_poly.comp (snd E K)))

private theorem factor_poly : ComputableInPolyTime
    (fun q : (Ends × Bank × List (Bool × Bool)) × Factor => (border q.1.1 q.2.1,trim q.1.2.2 q.2.2))
      (encPair Board T) (encPair D P) := by
  let p := fst Board T
  let t := snd Board T
  let e := p.fst'.fst'.prod (p.fst'.snd'.prod t.fst')
  exact e.prod (trim_poly.comp (p.snd'.snd'.prod t.snd'))

theorem check_poly : ComputableInPolyTime (fun q : Ends × Bank => check q.1 q.2) (encPair E K) B :=
  (allWithInput (encIn := Board) (test := fun (q : Ends × Bank × List (Bool × Bool)) (t : Factor) =>
    (uncovered (border q.1 t.1) (trim q.2.2 t.2)).isEmpty)
    (snd E (encPair K Us)).fst' ((listIsEmpty' S).comp (uncovered_poly.comp factor_poly))).comp prepared_poly

theorem emit_poly : ComputableInPolyTime (fun q : Ends × Bank => emit q.1 q.2) (encPair E K) F :=
  (flatMapWithInput (encIn := Board) (encB := R) (f := fun (q : Ends × Bank × List (Bool × Bool)) (t : Factor) =>
    ProjectionWidth.RelativeBorder.hull (border q.1 t.1) (trim q.2.2 t.2))
    (snd E (encPair K Us)).fst' (hull_poly.comp factor_poly)).comp prepared_poly

theorem wingNames_poly : ComputableInPolyTime (fun q : Formula × Ends => wingNames q.1 q.2) I Ns := by
  let ks := snd I Ns
  let pair := (fst I Ns).snd'
  let both := bool_and' (contains ks pair.fst') (contains ks pair.snd')
  let hits := filterWithInput (test := fun (q : Formula × Ends) k => k.contains q.2.1 && k.contains q.2.2)
    (DegreeThreeGroup.keys_poly.comp (fst F E)) both
  let q := fst (encPair I Ns) N
  let v := snd (encPair I Ns) N
  let keep := bool_and' (bne v q.fst'.snd'.fst') (bne v q.fst'.snd'.snd')
  let rest := filterWithInput (test := fun (q : (Formula × Ends) × List Nat) v =>
    (v != q.1.2.1) && (v != q.1.2.2)) (snd I Ns) keep
  let flat := flatMapWithInput (f := fun (q : Formula × Ends) ks => ks.filter fun v =>
    (v != q.2.1) && (v != q.2.2)) hits rest
  exact (AutarkyProfile.dedup_poly N).comp flat

private theorem privateNames_poly :
    ComputableInPolyTime (fun q : Formula × Ends × List Nat × Nat => privateNames q.1 q.2.1 q.2.2.1 q.2.2.2) J Ns := by
  let search := encPair J N
  let q := fst J N
  let v := snd J N
  let near := neighbor_names_poly.comp (q.fst'.prod v)
  let p := q.snd'.fst'
  let rest := cons' p.fst' (cons' p.snd' q.snd'.snd'.fst')
  let members := cons' p.fst' (cons' p.snd' (cons' q.snd'.snd'.snd' (const (encOut := Ns) [])))
  let contained := allWithInput
    (test := fun (q : (Formula × Ends × List Nat × Nat) × Nat) u =>
      (ProjectionWidth.RelativeBorder.names (border q.1.2.1 q.1.2.2.2)).contains u)
    near (contains (members.comp (fst search N)) (snd search N))
  let degree := (length_list N).comp near
  have exactThree : ComputableInPolyTime
      (fun q : (Formula × Ends × List Nat × Nat) × Nat => decide ((neighborNames q.1.1 q.2).length = 3))
      search B :=
    (beq degree (const 3)).of_enc_eq (fun q => by
      apply congrArg encBool
      change decide ((neighborNames q.1.1 q.2).length = 3) = ((neighborNames q.1.1 q.2).length == 3)
      rw [Bool.eq_iff_iff]
      simp)
  exact filterWithInput (test := fun (q : Formula × Ends × List Nat × Nat) v =>
    !(retained q.2.1 q.2.2.1).contains v &&
      (neighborNames q.1 v).all (ProjectionWidth.RelativeBorder.names (border q.2.1 q.2.2.2)).contains &&
      decide ((neighborNames q.1 v).length = 3))
    ((CNF.computableInPolyTime_distinctVars N).comp (fst F (encPair E (encPair Ns N))))
    (bool_and' (bool_and' (bool_not.comp (contains rest v)) contained) exactThree)

private theorem profile_poly :
    ComputableInPolyTime (fun q : Formula × Ends × List Nat × Nat => profile q.1 q.2.1 q.2.2.1 q.2.2.2) J P := by
  let data := encPair J S
  let q := fst data N
  let pivot := q.fst'.fst'.prod (snd data N)
  let left := q.fst'.snd'.fst'
  let e := left.fst'.prod (left.snd'.prod q.fst'.snd'.snd'.snd')
  let params := e.prod q.snd'
  let side (bit : Bool) := evalAssignment_poly.comp (((BoundedPivot.phase_poly bit).comp pivot).prod params)
  let holds := allWithInput (test := fun (q : (Formula × Ends × List Nat × Nat) × Phase) v =>
    extend q.1.1 v (assignment (border q.1.2.1 q.1.2.2.2) q.2))
    (privateNames_poly.comp (fst J S)) (bool_or' (side false) (side true))
  exact filterWithInput (test := fun (q : Formula × Ends × List Nat × Nat) s =>
    (privateNames q.1 q.2.1 q.2.2.1 q.2.2.2).all fun v => extend q.1 v (assignment (border q.2.1 q.2.2.2) s))
    (const phases) holds

private abbrev Prepared := encPair I Ns

private theorem params_poly :
    ComputableInPolyTime (fun q : ((Formula × Ends) × List Nat) × Nat => (q.1.1.1,q.1.1.2,q.1.2,q.2))
      (encPair Prepared N) J := by
  let q := fst Prepared N
  exact q.fst'.fst'.prod (q.fst'.snd'.prod (q.snd'.prod (snd Prepared N)))

theorem sourceBank_poly : ComputableInPolyTime (fun q : Formula × Ends => sourceBank q.1 q.2) I K := by
  let run := mapWithInput (f := fun (q : (Formula × Ends) × List Nat) w =>
    (w,profile q.1.1 q.1.2 q.2 w)) (snd I Ns) ((snd Prepared N).prod (profile_poly.comp params_poly))
  exact run.comp (id'.prod wingNames_poly)

theorem victims_poly : ComputableInPolyTime (fun q : Formula × Ends => victims q.1 q.2) I Ns := by
  let run := flatMapWithInput (f := fun (q : (Formula × Ends) × List Nat) w => privateNames q.1.1 q.1.2 q.2 w)
    (snd I Ns) (privateNames_poly.comp params_poly)
  exact run.comp (id'.prod wingNames_poly)

theorem offer_poly : ComputableInPolyTime (fun q : Formula × Ends => offer q.1 q.2) I OF := by
  let lookup := (id' (encIn := I)).prod (victims_poly.prod sourceBank_poly)
  let q := fst I (encPair Ns K)
  let data := snd I (encPair Ns K)
  let table := q.snd'.prod data.snd'
  let live := bool_not.comp ((listIsEmpty' N).comp data.fst')
  let guard := bool_and' (bool_and' (bne q.snd'.fst' q.snd'.snd') live) (check_poly.comp table)
  let outside := TwoTerminal.outsideRows_poly.comp (q.fst'.prod data.fst')
  let answer := (optionSome F).comp (listAppend' outside (emit_poly.comp table))
  exact (guard.ite answer (const none)).comp lookup

theorem next_poly : ComputableInPolyTime next F OF :=
  findSome_poly (offer := fun f p => offer f p) PairProjection.OneBoundary.pairs_poly offer_poly

def jointPass (f : Formula) : Option Bool := (next f).bind settledBinary

theorem jointPass_exact {f : Formula} {b : Bool} (out : jointPass f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,found,value⟩ := Option.bind_eq_some_iff.mp out
  exact (settledBinary_exact value).trans (next_exact found)

theorem jointPass_poly : ComputableInPolyTime jointPass F O := by
  let machine := optionElimWithInput (body := fun (_ : Formula) (g : Formula) => settledBinary g)
    next_poly (const none) (settledBinary_poly.comp (snd F F))
  exact machine.of_enc_eq (fun f => by cases found : next f <;> simp [jointPass,found])

def solve (f : Formula) : Option Bool :=
  let core := settle f
  (DegreeThreeGroup.onCore core).orElse (fun _ => jointPass core)

theorem solve_exact {f : Formula} {b : Bool} (out : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases before : DegreeThreeGroup.onCore (settle f) with
  | some c =>
    have same : c = b := by simpa [solve,before] using out
    have old : DegreeThreeGroup.solve f = some b := by
      change DegreeThreeGroup.onCore (settle f) = some b
      rw [before,same]
    exact DegreeThreeGroup.solve_exact old
  | none => exact (jointPass_exact (by simpa [solve,before] using out)).trans (settle_sat f)

theorem solve_poly : ComputableInPolyTime solve F O :=
  (orElse_poly (orElse_poly TwoTerminal.finishBinary_poly DegreeThreeGroup.groupPass_poly) jointPass_poly).comp settle_poly

def sharedFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (solve (wireQuotient q)).orElse (fun _ => groupFirst d q)
  else none

theorem sharedFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : sharedFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold sharedFirst at out
  split at out
  · rename_i distinct
    exact orElse_sound (fun _ h => (solve_exact h).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
      (fun _ => groupFirst_exact) out
  · contradiction

theorem sharedFirst_poly (d : Nat) : ComputableInPolyTime (sharedFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly (solve_poly.comp wireQuotient_poly) (groupFirst_poly d)) (const none)

theorem sharedFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : groupFirst d q = some b) :
    sharedFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : solve (wireQuotient q) with
    | none => simp [sharedFirst,distinct,fast,old]
    | some c =>
      have found : sharedFirst d q = some c := by simp [sharedFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((sharedFirst_exact found).trans (groupFirst_exact old).symm)
      exact same ▸ found
  · simp [groupFirst,distinct] at old

#print axioms check_poly
#print axioms emit_poly
#print axioms next_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms sharedFirst_exact
#print axioms sharedFirst_poly
#print axioms sharedFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables
