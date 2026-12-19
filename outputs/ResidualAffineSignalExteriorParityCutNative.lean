import ResidualAffineSignalExteriorParityCutAdvance
import ResidualAffineSignalExteriorMixedNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open TwoTerminal (Names outsideRows_poly)
open FreeProjection (Formula)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Phases)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites_poly prepare replies positives prepare_poly replies_poly positives_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 7100
set_option maxHeartbeats 2900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev OO := encOption M
private abbrev O := encOption B
private abbrev Ps := encList R
private abbrev NN := encPair N N
private abbrev T := encPair N NN
private abbrev I := encPair V (encPair R Ps)
private abbrev K := encPair I N
private abbrev A := encPair R (encPair R N)
private abbrev Diff := encPair V (encPair R R)
private abbrev J := encPair V (encPair Ps Ps)
private abbrev Input := encPair N J
private abbrev PhaseEnc := encPair N (encPair M (encPair V Ps))
private abbrev InspectEnc := encPair C (encPair N (encPair M V))
private abbrev Site := encPair M V
private abbrev PacketEnc := encPair V M

private theorem agrees_poly : ComputableInPolyTime agrees A B :=
  let tail := snd R (encPair R N)
  beq (AffineHull.bit_poly.comp ((fst R (encPair R N)).prod tail.snd'))
    (AffineHull.bit_poly.comp (tail.fst'.prod tail.snd'))

private theorem matching_poly : ComputableInPolyTime matching K Ps := by
  let q := fst I N
  let ctx := fst K R
  let t := snd K R
  exact filterWithInput (test := fun (work : Request × Nat) r => agrees (r,work.1.2.1,work.2))
    q.snd'.snd' (agrees_poly.comp (t.prod (ctx.fst'.snd'.fst'.prod ctx.snd')))

private theorem pivot_poly : ComputableInPolyTime pivot I (encOption N) :=
  findWithInput (test := fun (q : Request) v => (matching (q,v)).length == 2)
    (fst V (encPair R Ps)) (beq (length_list_binary' matching_poly) (const 2))

private theorem difference_poly : ComputableInPolyTime difference Diff (encOption N) := by
  let context := (fst Diff N).snd'
  exact findWithInput (test := fun (x : Names × Pins × Pins) v => !agrees (x.2.1,x.2.2,v))
    (fst V (encPair R R)) (bool_not.comp (agrees_poly.comp (context.fst'.prod (context.snd'.prod (snd Diff N)))))

private theorem arms_poly : ComputableInPolyTime arms K (encOption T) := by
  let left := fst I N
  let first := ComputableInPolyTime.headD (encA := R) (encL := Ps) []
  let request := fun (read : Phases → Pins) (reads : ComputableInPolyTime read Ps R) =>
    difference_poly.comp (left.fst'.prod ((reads.comp matching_poly).prod left.snd'.fst'))
  let firstDiff := request (fun t => t.headD []) first
  let secondDiff := request (fun t => t.tail.headD []) (first.comp (listTail R))
  let q := fst K N
  let captured := fst (encPair K N) N
  let save := captured.fst'.snd'.prod (captured.snd'.prod (snd (encPair K N) N))
  let next := optionMapWithInput (f := fun (q : (Request × Nat) × Nat) z => (q.1.2,q.2,z))
    (secondDiff.comp q) save
  exact (optionElimWithInput
    (body := fun (q : Request × Nat) w => (difference (q.1.1,(matching q).tail.headD [],q.1.2.1)).map
      fun z => (q.2,w,z)) firstDiff (const none) next).of_enc_eq (fun q => by
        cases found : difference (q.1.1,(matching q).headD [],q.1.2.1) <;>
          simp only [arms,Function.comp_apply,found,Option.elim_some,Option.elim_none,Option.bind_none,Option.bind_some])

private theorem parity_poly : ComputableInPolyTime parity (encPair R NN) B := by
  let r := fst R NN
  let names := snd R NN
  exact bool_xor.comp ((AffineHull.bit_poly.comp (r.prod names.fst')).prod (AffineHull.bit_poly.comp (r.prod names.snd')))

private theorem separates_poly : ComputableInPolyTime separates (encPair R (encPair T R)) B := by
  let p := fst R (encPair T R)
  let rest := snd R (encPair T R)
  let v := rest.fst'.fst'
  let pair := rest.fst'.snd'
  let different := bool_not.comp (agrees_poly.comp (rest.snd'.prod (p.prod v)))
  let signal := bool_not.comp (beq (parity_poly.comp (rest.snd'.prod pair)) (parity_poly.comp (p.prod pair)))
  exact bool_or' different signal

theorem cut_poly : ComputableInPolyTime cut I (encOption T) := by
  let q := fst K T
  let c := snd K T
  let scan := fst (encPair K T) R
  let all := allWithInput (test := fun (work : (Request × Nat) × Cut) t => separates (work.1.1.2.1,work.2,t))
    q.fst'.snd'.snd' (separates_poly.comp (scan.fst'.fst'.snd'.fst'.prod (scan.snd'.prod (snd (encPair K T) R))))
  let checked := optionElimWithInput
    (body := fun (work : Request × Nat) c => if work.1.2.2.all (fun t => separates (work.1.2.1,c,t)) then some c else none)
    arms_poly (const none) (all.ite ((optionSome T).comp c) (const none))
  have filtered : ComputableInPolyTime (fun work : Request × Nat =>
      (arms work).filter fun c => work.1.2.2.all fun t => separates (work.1.2.1,c,t)) K (encOption T) :=
    checked.of_enc_eq (fun work => by cases arms work <;> simp [Option.filter])
  exact (optionElimWithInput
    (body := fun (request : Request) v => (arms (request,v)).filter fun c => request.2.2.all fun t => separates (request.2.1,c,t))
    pivot_poly (const none) filtered).of_enc_eq (fun q => by
        cases h : pivot q <;> simp [cut,h])

theorem packet_poly : ComputableInPolyTime packet (encPair N (encPair R T)) M := by
  let h := fst N (encPair R T)
  let tail := snd N (encPair R T)
  let c := tail.snd'
  let disjunction := c.fst'.prod (bool_not.comp (AffineHull.bit_poly.comp (tail.fst'.prod c.fst')))
  let dependent := h.prod (bool_not.comp (parity_poly.comp (tail.fst'.prod c.snd')))
  let row := cons' disjunction (cons' dependent (const (encOut := R) []))
  let vars := cons' h (cons' c.snd'.fst' (cons' c.snd'.snd' (const (encOut := V) [])))
  let eq := encAffineEquation_mk_polyTime N vars (const false)
  exact (cons' eq (const (encOut := G) [])).prod (cons' row (const (encOut := C) []))

private theorem single_poly : ComputableInPolyTime single Ps (encOption R) :=
  (beq (length_list_binary' (id' (encIn := Ps))) (const (encOut := N) 1)).ite
    (ComputableInPolyTime.head? R) (const none)

private theorem rejected_poly : ComputableInPolyTime rejected (encPair Ps Ps) Ps := by
  let ctx := fst (encPair Ps Ps) R
  exact filterWithInput (test := fun (q : Phases × Phases) p => !q.2.contains p)
    (fst Ps Ps) (bool_not.comp (contains ctx.snd' (snd (encPair Ps Ps) R)))

private theorem addParity_poly : ComputableInPolyTime addParity Input OO := by
  let rejectedOne := single_poly.comp (rejected_poly.comp (snd N J).snd')
  let q := fst Input R
  let p := snd Input R
  let choose := cut_poly.comp (q.snd'.fst'.prod (p.prod q.snd'.snd'.snd'))
  let pair := fst (encPair Input R) T
  let pack := packet_poly.comp (pair.fst'.fst'.prod (pair.snd'.prod (snd (encPair Input R) T)))
  let next := optionMapWithInput (f := fun (q : (Nat × SummaryInput) × Pins) c => packet (q.1.1,q.2,c)) choose pack
  exact (optionElimWithInput (body := fun (q : Nat × SummaryInput) p =>
    (cut (q.2.1,p,q.2.2.2)).map fun c => packet (q.1,p,c)) rejectedOne (const none) next).of_enc_eq (fun q => by
      cases h : single (rejected q.2.2) <;> simp [addParity,Function.comp_apply,h])

theorem summarizeWithParity_poly : ComputableInPolyTime summarizeWithParity Input OO :=
  (optionElimWithInput (body := fun (_ : Nat × SummaryInput) g => some g)
    (summarize_poly.comp (snd N J)) addParity_poly ((optionSome M).comp (snd Input M))).of_enc_eq
      (fun q => by cases h : summarize q.2 <;> simp [summarizeWithParity,Function.comp_apply,h])

theorem summarizeAnswered_poly (k : Nat) : ComputableInPolyTime (summarizeAnswered k) PhaseEnc OO := by
  let tail := snd N (encPair M (encPair V Ps))
  let answers := (replies_poly k).comp ((prepare_poly.comp (tail.fst'.prod tail.snd'.fst')).prod tail.snd'.snd')
  let all := allWithInput (test := fun (_ : PhaseInput) point => point.2.isSome)
    answers (optionIsSome (snd PhaseEnc (encPair R O)).snd')
  let arg := (fst N (encPair M (encPair V Ps))).prod (tail.snd'.fst'.prod (tail.snd'.snd'.prod (positives_poly.comp answers)))
  exact (all.ite (summarizeWithParity_poly.comp arg) (const none)).of_enc_eq (fun _ => rfl)

theorem inspect_poly (k : Nat) : ComputableInPolyTime (inspect k) InspectEnc OO := by
  let tail := snd C (encPair N (encPair M V))
  let phases := ProjectedPins.run_poly.comp
    (((fst C (encPair N (encPair M V))).prod (const (encOut := encUnary) 5)).prod tail.snd'.snd')
  let ctx := (fst InspectEnc Ps).snd'
  let next := (summarizeAnswered_poly k).comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.prod (snd InspectEnc Ps))))
  exact (optionElimWithInput (body := fun (q : InspectInput) ps => summarizeAnswered k (q.2.1,q.2.2.1,q.2.2.2,ps))
    phases (const none) next).of_enc_eq (fun q => by
      cases h : ProjectedPins.run (q.1,5) q.2.2.2 <;> simp [inspect,Function.comp_apply,h])

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × Names => offer k q.1 q.2) Site (encOption PacketEnc) := by
  let b := snd M V
  let old := outsideRows_poly.comp ((fst M V).snd'.prod b)
  let head := (ComputableInPolyTime.headD (encA := N) (encL := V) 0).comp b
  let query := old.prod (head.prod (ExteriorPeel.local_poly.prod ExteriorPeel.ports_poly))
  let tested := (inspect_poly k).comp query
  let result := optionMapWithInput (f := fun (q : State × Names) g => (q.2,g))
    tested ((fst Site M).snd'.prod (snd Site M))
  let long := binary_le' (const (encOut := N) 2) (length_list_binary' b)
  exact (long.ite result (const none)).of_enc_eq
    (fun q => by by_cases h : 2 ≤ q.2.length <;> simp [offer,Function.comp_apply,h])

theorem select_poly (k : Nat) : ComputableInPolyTime (select k) M (encOption PacketEnc) :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite
    (findSome_poly (offer := offer k) (sites_poly.comp (fst G C)) (offer_poly k)) (const none)

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) M OO :=
  optionMapWithInput (f := replaceMixed) (select_poly k) MixedSummary.replaceMixed_poly

theorem solveClosed_poly (k rank : Nat) : ComputableInPolyTime (solveClosed k rank) M O := by
  let next := (MixedSummary.finishMixed_poly k rank).comp (snd M M)
  let fallback := optionElimWithInput (body := fun (_ : State) t => finishMixed k rank t)
    (advance_poly k) (const none) next
  exact BinaryTorsoPath.Mixed.orElse_poly (MixedSummary.solveClosed_poly k rank)
    (fallback.of_enc_eq (fun s => by cases advance k s <;> rfl))

theorem solve_poly (k rank : Nat) : ComputableInPolyTime (solve k rank) M O :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite ((solveClosed_poly k rank).comp (Relative.close_poly k)) (const none)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solve_poly k rank).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.ParityCut
