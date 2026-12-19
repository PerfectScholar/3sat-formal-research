import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedAuxSearch
import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoTerminal (Names)
open Joint (Arm prepare table)

set_option maxRecDepth 22500
set_option maxHeartbeats 3400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E3 := encPair N (encPair N N)
private abbrev E := encPair N E3
private abbrev P := encPair B (encPair B B)
private abbrev Ps := encList P
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev J := encPair M E
private abbrev O := encOption M
private abbrev Arms := encList (encPair M K)
private abbrev W := encPair E (encPair N P)

private theorem missing_poly : ComputableInPolyTime missing Ps Ps :=
  filterWithInput (test := fun (rel : List Phase) b => !rel.contains b)
    (const (encIn := Ps) (encOut := Ps) phases) (bool_not.comp (contains (fst Ps P) (snd Ps P)))

private theorem parity_poly : ComputableInPolyTime evenPhase P B := by
  let b := id' (encIn := P)
  let a := bool_xor.comp (b.fst'.prod b.snd'.fst')
  exact bool_not.comp (bool_xor.comp (a.prod b.snd'.snd'))

private theorem pivot_poly : ComputableInPolyTime pivotFor Ps (encOption P) := by
  let input := encPair Ps P
  let ctx := fst input P
  let q := snd input P
  let same := beq (parity_poly.comp q) (parity_poly.comp ctx.snd')
  let good := bool_and' (contains ctx.fst' q) same
  let select := findWithInput
    (test := fun (d : List Phase × Phase) q => d.1.contains q && (evenPhase q == evenPhase d.2))
    (const (encIn := input) (encOut := Ps) phases) good
  let machine := optionElimWithInput
    (body := fun rel first => phases.find? (fun q => rel.contains q && (evenPhase q == evenPhase first)))
    (listHead?WithInput missing_poly) (const (encOut := encOption P) none) select
  exact machine.of_enc_eq (fun rel => by
    cases h : (missing rel).head? <;> simp [pivotFor,h])

private theorem row_poly (rear : Bool) :
    ComputableInPolyTime (fun d : (Pins × Nat × Phase) × Phase =>
      if rear then back d.1.1 d.1.2.1 (partner d.1.2.2 d.2) d.2
      else front d.1.1 d.1.2.1 (partner d.1.2.2 d.2) d.2) (encPair W P) R := by
  let args := fst W P
  let p := args.fst'
  let u := args.snd'.fst'
  let q := args.snd'.snd'
  let b := snd W P
  let second := beq q.fst' b.fst'
  let third := beq q.snd'.fst' b.snd'.fst'
  let x0 := p.fst'.prod (const (encOut := B) false)
  let x1 := p.snd'.fst'.prod b.fst'
  let x2 := p.snd'.snd'.fst'.prod b.snd'.fst'
  let x3 := p.snd'.snd'.snd'.prod b.snd'.snd'
  let endRow := cons' (u.prod (const (encOut := B) rear)) (const (encOut := R) [])
  let frontRow := second.ite (cons' x0 (cons' x1 endRow))
    (third.ite (cons' x0 (cons' x2 endRow)) (cons' x0 (cons' x3 endRow)))
  let backRow := second.ite (cons' x2 (cons' x3 endRow))
    (third.ite (cons' x1 (cons' x3 endRow)) (cons' x1 (cons' x2 endRow)))
  let machine := (const (encOut := B) rear).ite backRow frontRow
  exact machine.of_enc_eq (fun d => by
    cases rear <;> by_cases a : d.1.2.2.1 = d.2.1 <;> by_cases b : d.1.2.2.2.1 = d.2.2.1 <;>
      simp [partner,front,back,a,b])

private theorem emit_poly :
    ComputableInPolyTime (fun d : (Pins × Nat × Phase) × List Phase => emit d.1.1 d.1.2.1 d.1.2.2 d.2)
      (encPair W Ps) C := by
  let input := encPair W Ps
  let args := fst input P
  let b := snd input P
  let left := mapWithInput (f := fun (d : (Pins × Nat × Phase) × List Phase) b =>
    front d.1.1 d.1.2.1 (partner d.1.2.2 b) b) (snd W Ps) ((row_poly false).comp (args.fst'.prod b))
  let right := mapWithInput (f := fun (d : (Pins × Nat × Phase) × List Phase) b =>
    back d.1.1 d.1.2.1 (partner d.1.2.2 b) b) (snd W Ps) ((row_poly true).comp (args.fst'.prod b))
  exact listAppend' left right

theorem encode_poly :
    ComputableInPolyTime (fun d : Pins × Nat × List Phase => encode d.1 d.2.1 d.2.2)
      (encPair E (encPair N Ps)) O := by
  let input := encPair E (encPair N Ps)
  let p := fst E (encPair N Ps)
  let rest := snd E (encPair N Ps)
  let old := Mixed.encodeProfile_poly.comp (p.prod rest.snd')
  let pivot := pivot_poly.comp rest.snd'
  let args := fst input P
  let c := snd input P
  let rows := emit_poly.comp ((args.fst'.prod (args.snd'.fst'.prod c)).prod (missing_poly.comp args.snd'.snd'))
  have material : ComputableInPolyTime (fun d : (Pins × Nat × List Phase) × Phase =>
      ([],emit d.1.1 d.1.2.1 d.2 (missing d.1.2.2))) (encPair input P) M :=
    (const (encOut := G) []).prod rows
  let replacement := optionMapWithInput
    (f := fun (d : Pins × Nat × List Phase) c => ([],emit d.1 d.2.1 c (missing d.2.2))) pivot material
  let machine := optionElimWithInput (body := fun (_ : Pins × Nat × List Phase) t => some t)
    old replacement ((optionSome M).comp (snd input M))
  exact machine.of_enc_eq (fun d => by cases h : Mixed.encode d.1 d.2.2 <;> simp [encode,h])

private theorem match_poly :
    ComputableInPolyTime (fun d : (Pins × List Arm) × Nat => matchProfile d.1.1 d.2 d.1.2)
      (encPair (encPair E Arms) N) O := by
  let frame := encPair E Arms
  let low := Joint.phaseTable_poly.comp ((fst frame N).prod (const false))
  let high := Joint.phaseTable_poly.comp ((fst frame N).prod (const true))
  let lens := fst E N
  let u := snd E N
  let a := (snd (encPair E N) (encPair Ps Ps)).fst'
  let b := (snd (encPair E N) (encPair Ps Ps)).snd'
  let ctx := fst (encPair E N) (encPair Ps Ps)
  let output := (beq a b).ite
    (encode_poly.comp ((lens.comp ctx).prod ((u.comp ctx).prod a))) (const (encOut := O) none)
  let data := ((fst frame N).fst'.prod (snd frame N)).prod (low.prod high)
  exact (output.comp data).of_enc_eq (fun _ => by simp [matchProfile])

private theorem ordered_poly : ComputableInPolyTime ordered E B := by
  let more := snd N E3
  exact bool_and' (bool_and' (binary_lt' (fst N E3) more.fst') (binary_lt' more.fst' more.snd'.fst'))
    (binary_lt' more.snd'.fst' more.snd'.snd')

private theorem names_poly : ComputableInPolyTime privateNames Ks K :=
  (AutarkyProfile.dedup_poly N).comp (flatten N)

private theorem inspectWith_poly :
    ComputableInPolyTime (fun d : (Job × List Names) × Nat => inspectWith d.1.1 d.1.2 d.2)
      (encPair (encPair J Ks) N) O := by
  let frame := encPair J Ks
  let input := encPair frame N
  let ctx := fst frame N
  let u := snd frame N
  let j := ctx.fst'
  let ns := ctx.snd'
  let arms := Joint.prepareArms_poly.comp ctx
  let checked := match_poly.comp ((j.snd'.prod arms).prod u)
  let body := fst input M
  let finish := Mixed.acceptCode_poly.comp ((body.fst'.fst'.prod (names_poly.comp body.fst'.snd')).prod (snd input M))
  have machine := optionElimWithInput (body := fun (d : (Job × List Names) × Nat) code =>
    Mixed.acceptCode d.1.1 (privateNames d.1.2) code) checked (const (encOut := O) none) finish
  exact machine.of_enc_eq (fun d => by
    cases h : matchProfile d.1.1.2 d.2 (prepare d.1.1 d.1.2) <;> simp [inspectWith,h])

theorem inspect_poly : ComputableInPolyTime inspect J O := by
  let qry := (Joint.carrier_poly.comp (fst M E)).prod (snd M E)
  let ns := FourBoundary.selected_poly.comp qry
  let data := id'.prod ns
  let ready := ordered_poly.comp (fst J Ks).snd'
  let witness := listHead?WithInput (names_poly.comp (snd J Ks))
  let check := optionElimWithInput (body := fun (d : Job × List Names) u => inspectWith d.1 d.2 u)
    witness (const (encOut := O) none) inspectWith_poly
  let machine := (ready.ite check (const (encOut := O) none)).comp data
  exact machine.of_enc_eq (fun j => by
    cases sorted : ordered j.2 <;> cases h : (privateNames (selected (Joint.carrier j.1,j.2))).head? <;>
      simp [inspect,inspectChosen,Joint.qry,sorted,h])

theorem step_poly : ComputableInPolyTime step M O := by
  have code : ComputableInPolyTime scan M O :=
    findSome_poly (offer := fun s p => inspect (s,p)) (quadruples_poly.comp (snd G C)) inspect_poly
  exact code.comp Joint.normalize_poly

theorem close_poly : ComputableInPolyTime close M M :=
  (Mixed.closeWith_poly step_poly (fun h => step_bounds h)).of_enc_eq (fun s => congrArg M (run_agrees s.2.length s))

#print axioms encode_poly
#print axioms inspect_poly
#print axioms step_poly
#print axioms close_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux
