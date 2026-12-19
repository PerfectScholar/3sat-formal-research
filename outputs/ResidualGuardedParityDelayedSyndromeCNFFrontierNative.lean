import ResidualGuardedParityDelayedSyndromeCNFFrontier
import ResidualTernaryTableNative

/-! Compile a frontier transition to the native multitape model at a fixed fresh-name cap. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open GuardedCoreProjection (interface)
open TernaryTable (Sample Table assignment samples)

abbrev encNames := encList encNat
abbrev encTable := encList encNames
abbrev encRow := BatchBinary.encRow
abbrev Stage := CNF Nat × Clause Nat × CNF Nat × Table
abbrev encStage := encPair encCNF (encPair encRow (encPair encCNF encTable))

theorem interface_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => interface p.1 p.2) (encPair encCNF encCNF) encNames := by
  let args := encPair encCNF encCNF
  let left := (CNF.computableInPolyTime_vars encNat).comp (fst encCNF encCNF)
  have right := (CNF.computableInPolyTime_vars encNat).comp (snd encCNF encCNF)
  exact filterWithInput ((AutarkyProfile.dedup_poly encNat).comp left)
    (contains (right.comp (fst args encNat)) (snd args encNat))

theorem fresh_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => fresh p.1 p.2) (encPair encCNF encRow) encNames := by
  let args := encPair encCNF encRow
  have left := (CNF.computableInPolyTime_vars encNat).comp (fst encCNF encRow)
  have row := (map (fst encNat encBool)).comp (snd encCNF encRow)
  exact (AutarkyProfile.dedup_poly encNat).comp
    (filterWithInput row (bool_not.comp (contains (left.comp (fst args encNat)) (snd args encNat))))

private abbrev Candidate := Sample × Clause Nat × Sample × Sample × Sample
private abbrev encCandidate := encPair encNames (encPair encRow (encPair encNames (encPair encNames encNames)))

private def candidateAssignment (c : Candidate) : Assignment :=
  fun v => if c.1.contains v then assignment c.2.2.2.1 v else assignment c.2.2.2.2 v

private theorem candidateAssignment_poly :
    ComputableInPolyTime (fun p : Candidate × Nat => candidateAssignment p.1 p.2)
      (encPair encCandidate encNat) encBool := by
  let c := fst encCandidate encNat
  let v := snd encCandidate encNat
  have used := contains c.fst' v
  have previous := contains c.snd'.snd'.snd'.fst' v
  have freshBits := contains c.snd'.snd'.snd'.snd' v
  exact used.ite previous freshBits

private def admit (c : Candidate) : Table :=
  if c.2.1.eval (candidateAssignment c) then [project c.2.2.1 (candidateAssignment c)] else []

private theorem admit_poly : ComputableInPolyTime admit encCandidate encTable := by
  have row := (id' (encIn := encCandidate)).snd'.fst'
  have live := (id' (encIn := encCandidate)).snd'.snd'.fst'
  have test := Clause.computableInPolyTime_eval row candidateAssignment_poly
  have entry := filterWithInput live candidateAssignment_poly
  exact test.ite (cons' entry (const [])) (const [])

private abbrev Work := Sample × Clause Nat × Sample × Table
private abbrev encWork := encPair encNames (encPair encRow (encPair encNames encTable))

private def expandOld (w : Work) (old : Sample) : Table :=
  w.2.2.2.flatMap fun extra => admit (w.1,w.2.1,w.2.2.1,old,extra)

private theorem expandOld_poly :
    ComputableInPolyTime (fun p : Work × Sample => expandOld p.1 p.2) (encPair encWork encNames) encTable := by
  let input := encPair encWork encNames
  let st := fst encWork encNames
  let ctx := (fst input encNames).fst'
  let old := (fst input encNames).snd'
  let extra := snd input encNames
  have data := ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.fst'.prod (old.prod extra)))
  exact flatMapWithInput st.snd'.snd'.snd' (admit_poly.comp data)

theorem advanceWith_poly (k : Nat) :
    ComputableInPolyTime (fun p : Stage => advanceWith k p.1 p.2.1 p.2.2.1 p.2.2.2) encStage encTable := by
  let p := id' (encIn := encStage)
  let f := p.fst'
  let row := p.snd'.fst'
  let right := p.snd'.snd'.fst'
  let states := p.snd'.snd'.snd'
  have nextLeft := listAppend' f (cons' row (const []))
  have names := interface_poly.comp (nextLeft.prod right)
  have choices := (TernaryTable.samples_poly k).comp (fresh_poly.comp (f.prod row))
  have work := ((CNF.computableInPolyTime_vars encNat).comp f).prod (row.prod (names.prod choices))
  have expanded := flatMapWithInput
    (f := fun (p : Stage) (old : Sample) => expandOld
      (p.1.vars,p.2.1,interface (p.1 ++ [p.2.1]) p.2.2.1,samples k (fresh p.1 p.2.1)) old)
    states (expandOld_poly.comp ((work.comp (fst encStage encNames)).prod (snd encStage encNames)))
  refine ((AutarkyProfile.dedup_poly encNames).comp expanded).of_enc_eq ?_
  rintro ⟨left,c,tail,ts⟩
  have values (old extra : Sample) :
      candidateAssignment (left.vars,c,interface (left ++ [c]) tail,old,extra) = read left old extra := by
    funext v
    simp [candidateAssignment,read]
  apply congrArg encTable
  simp only [Function.comp_apply,expandOld,admit,values,advanceWith]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.advanceWith_poly
