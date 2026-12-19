import ResidualWideRelativeEarlyPivotSharing

namespace CanonicalResidual.WideRelativeCompletion.SharedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open Entry.Exterior (Batch Report)
open SameScopeTrim (Names)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus
  (condition_polytime trimmed_polytime)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev C := encCNF
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev T := encPair C Reps
private abbrev S := encPair C Ns
private abbrev E := encPair Ns (encPair S S)
private abbrev M := encPair XORSAT.encoding C
private abbrev O := encOption M
private abbrev Os := encList O
private abbrev Offers := encList (encPair O O)
private abbrev OP := encOption (encPair M M)
private abbrev Pos := encPair Ns (encList (encList B))

set_option maxHeartbeats 1550000

theorem affected_names_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => affectedNames p.1 p.2) (encPair C N) Ns := by
  let Q := encPair C N
  let literal := snd (encPair Q R) L
  have touches : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => p.2.any (fun l => l.1 == p.1.2))
      (encPair Q R) B :=
    anyWithInput (test := fun (p : (CNF Nat × Nat) × Clause Nat) l => l.1 == p.1.2)
      (snd Q R) (beq literal.fst' (fst (encPair Q R) L).fst'.snd')
  have picked := filterWithInput (test := fun (p : CNF Nat × Nat) r => r.any (fun l => l.1 == p.2)) (fst C N) touches
  exact cons' (snd C N) ((CNF.computableInPolyTime_vars encNat).comp picked)

private theorem singleton_pin_poly (b : Bool) : ComputableInPolyTime (fun n : Nat => [(n,b)]) N R :=
  cons' ((id' (encIn := N)).prod (const (encOut := B) b)) (const (encOut := R) [])

theorem early_context_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => earlyContext p.1 p.2) (encPair C N) E := by
  let make (value : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => (Condition.condition p.1 [(p.2,value)],[p.2]))
      (encPair C N) S :=
    (condition_polytime.comp ((fst C N).prod ((singleton_pin_poly value).comp (snd C N)))).prod
      (cons' (snd C N) (const (encOut := Ns) []))
  exact affected_names_poly.prod ((make false).prod (make true))

theorem scope_clear_poly : ComputableInPolyTime (fun p : Names × Report => scopeClear p.1 p.2) (encPair Ns Rep) B := by
  let Q := encPair Ns Rep
  exact allWithInput (test := fun (p : Names × Report) n => !p.1.contains n)
    (snd Ns Rep).fst' (bool_not.comp (contains (fst Q N).fst' (snd Q N)))

theorem stable_positive_poly : ComputableInPolyTime stablePositive Rep Pos := by
  let pick := filterWithInput (test := fun (r : Report) p => r.2.2.contains p)
    (snd Ns (encPair Rs Rs)).fst' (contains (fst Rep R).snd'.snd' (snd Rep R))
  exact (fst Ns (encPair Rs Rs)).prod ((map Entry.word_poly).comp pick)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem early_offer_poly : ComputableInPolyTime (fun p : EarlyContext × Report => earlyOffer p.1 p.2)
    (encPair E Rep) (encPair O O) := by
  let context := fst E Rep
  let report := snd E Rep
  let clear := scope_clear_poly.comp (context.fst'.prod report)
  let saved := (optionSome M).comp (candidate_poly.comp (stable_positive_poly.comp report))
  let twice := ((id' (encIn := O)).prod (id' (encIn := O))).comp saved
  let left := Entry.compileReport_poly.comp (trimmed_polytime.comp (context.snd'.fst'.prod report))
  let right := Entry.compileReport_poly.comp (trimmed_polytime.comp (context.snd'.snd'.prod report))
  exact clear.ite twice (left.prod right)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem for_pivot_early_poly : ComputableInPolyTime (fun p : Batch × Nat => forPivotEarly p.1 p.2) (encPair T N) OP := by
  let Q := encPair T N
  let batch := fst T N
  let n := snd T N
  let make := early_context_poly.comp (batch.fst'.prod n)
  let schedule := make.prod batch.snd'
  let offers := mapWithInput (f := fun (p : EarlyContext × List Report) r => earlyOffer p.1 r) (snd E Reps)
    (early_offer_poly.comp ((fst (encPair E Reps) Rep).fst'.prod (snd (encPair E Reps) Rep)))
  let stash := (id' (encIn := Q)).prod (offers.comp schedule)
  let source := fst Q Offers
  let saved := snd Q Offers
  let side (b : Bool) : ComputableInPolyTime (fun p : (Batch × Nat) × List (Option State × Option State) =>
      p.1.1.1.restrictList [(p.1.2,b)]) (encPair Q Offers) C :=
    SemanticSupport.FloodClosure.restrictList_poly.comp (source.fst'.fst'.prod ((singleton_pin_poly b).comp source.snd'))
  let left := finish_offers_poly.comp ((side false).prod ((map (fst O O)).comp saved))
  let right := finish_offers_poly.comp ((side true).prod ((map (snd O O)).comp saved))
  exact joined_poly.comp ((left.prod right).comp stash)

theorem pick_early_poly : ComputableInPolyTime pickEarly T OP := findSome_poly names_poly for_pivot_early_poly

theorem decide_early_poly (k : Nat) : ComputableInPolyTime (decideEarly k) T (encOption B) := by
  let answer := encOption B
  have direct : ComputableInPolyTime (fun b : Batch => (Entry.assemble b).bind (solveBranch k)) T answer :=
    (optionElimWithInput (body := fun (_ : Batch) s => solveBranch k s)
      Entry.assemble_poly (const (encOut := answer) none)
      ((solve_branch_poly k).comp (snd T M))).of_enc_eq (fun b => by cases Entry.assemble b <;> rfl)
  have retry : ComputableInPolyTime (fun b : Batch => (pickEarly b).bind (fromPair k)) T answer :=
    (optionElimWithInput (body := fun (_ : Batch) p => fromPair k p)
      pick_early_poly (const (encOut := answer) none)
      ((fromPair_poly k).comp (snd T (encPair M M)))).of_enc_eq (fun b => by cases pickEarly b <;> rfl)
  exact BinaryTorsoPath.Mixed.orElse_poly direct retry

end CanonicalResidual.WideRelativeCompletion.SharedPivot
