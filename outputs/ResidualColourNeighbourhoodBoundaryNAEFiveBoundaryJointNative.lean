import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryJointSearch
import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryAuxNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoTerminal (localRows_poly)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open ClosedComponentSqueeze (assignments_poly)
open SameScopeTrim (value_poly)
open FourBoundary (privateNames quadruples_poly)
open FourBoundary.Affine (Board)
open FourBoundary.Affine.Joint (carrier_poly localBoard_poly outsideBoard_poly evalEquation_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev W := encList B
private abbrev E := encPair N (encPair N (encPair N N))
private abbrev P := encPair B (encPair B (encPair B B))
private abbrev Ps := encList P
private abbrev F := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Q := encPair M K
private abbrev O := encOption M
private abbrev ArmCode := encPair M K
private abbrev Arms := encList ArmCode
private abbrev Frame := encPair K (encPair ArmCode (encPair B P))
private abbrev WordCode := encPair Frame W
private abbrev ResultCode := encPair K C

private theorem hidden_poly : ComputableInPolyTime hidden Q (encPair C K) := by
  let board := carrier_poly.comp (fst M K)
  let q := fst Q N
  let x := snd Q N
  let off := bool_not.comp (contains q.snd' x)
  let chosen := filterWithInput (test := fun (d : Query) v => !d.2.contains v)
    ((CNF.computableInPolyTime_distinctVars N).comp board) off
  exact board.prod chosen

theorem regions_poly : ComputableInPolyTime regions Q Ks := discover_poly.comp hidden_poly

theorem selected_poly : ComputableInPolyTime selected Q Ks := by
  have fits : ComputableInPolyTime OneBoundary.fits K B := unary_le' (length_list N) (const 8)
  exact (filter fits).comp regions_poly

private theorem wordValues_poly :
    ComputableInPolyTime (fun d : Bool × Phase => portWord d.1 d.2) (encPair B P) W := by
  let base := fst B P
  let phase := snd B P
  let a := bool_xor.comp (base.prod phase.fst')
  let b := bool_xor.comp (base.prod phase.snd'.fst')
  let c := bool_xor.comp (base.prod phase.snd'.snd'.fst')
  let d := bool_xor.comp (base.prod phase.snd'.snd'.snd')
  exact cons' base (cons' a (cons' b (cons' c (cons' d (const [])))))

private theorem word_poly :
    ComputableInPolyTime (fun d : (Names × Arm × (Bool × Phase)) × List Bool =>
      wordAccepts d.1.1 d.1.2.1 d.1.2.2.1 d.1.2.2.2 d.2) WordCode B := by
  let base := fst WordCode N
  let env := base.fst'
  let p := env.fst'
  let arm := env.snd'.fst'
  let word := wordValues_poly.comp env.snd'.snd'
  let x := snd WordCode N
  let ref := value_poly.comp ((p.prod word).prod x)
  let ordinary := value_poly.comp ((arm.snd'.prod base.snd').prod x)
  let σ (d : (Names × Arm × (Bool × Phase)) × List Bool) (x : Nat) :=
    assignment d.1.1 d.1.2.1.2 d.1.2.2.1 d.1.2.2.2 d.2 x
  have read : ComputableInPolyTime (fun d => σ d.1 d.2) (encPair WordCode N) B :=
    (contains p x).ite ref ordinary
  let board := (fst Frame W).snd'.fst'.fst'
  let eval := evalEquation_poly (enc := WordCode) (a := σ) read
  let eqs := allWithInput (test := fun d e => decide (e.Holds (σ d))) board.fst' eval
  let yes := CNF.computableInPolyTime_eval (σ := σ) board.snd' read
  let no := CNF.computableInPolyTime_eval (σ := fun d x => !(σ d x)) board.snd' (bool_not.comp read)
  exact bool_and' eqs (bool_and' yes no)

private theorem arm_poly :
    ComputableInPolyTime (fun d : Names × Arm × (Bool × Phase) =>
      armAccepts d.1 d.2.1 d.2.2.1 d.2.2.2) Frame B := by
  let ns := (snd K (encPair ArmCode (encPair B P))).fst'.snd'
  exact anyWithInput ((assignments_poly 8).comp ns) word_poly

private theorem table_poly :
    ComputableInPolyTime (fun d : (Names × List Arm) × Bool => table d.1.1 d.1.2 d.2)
      (encPair (encPair K Arms) B) Ps := by
  let input := encPair (encPair K Arms) B
  let base := fst input P
  let phase := snd input P
  let ctx := fst (encPair input P) ArmCode
  let arm := snd (encPair input P) ArmCode
  let read := arm_poly.comp (ctx.fst'.fst'.fst'.prod (arm.prod (ctx.fst'.snd'.prod ctx.snd')))
  let possible := allWithInput (test := fun (d : ((Names × List Arm) × Bool) × Phase) arm =>
    armAccepts d.1.1.1 arm d.1.2 d.2) base.fst'.snd' read
  exact filterWithInput (test := fun (d : (Names × List Arm) × Bool) phase => permits d.1.1 d.1.2 d.2 phase)
    (const (encIn := input) (encOut := Ps) phaseBank) possible

private theorem prepare_poly :
    ComputableInPolyTime (fun d : Board × List Names => prepare d.1 d.2) (encPair M Ks) Arms := by
  let ctx := fst (encPair M Ks) K
  let ns := snd (encPair M Ks) K
  let part := localBoard_poly.comp (ctx.fst'.prod ns)
  exact mapWithInput (snd M Ks) (part.prod ns)

private theorem private_poly : ComputableInPolyTime privateNames Ks K :=
  (AutarkyProfile.dedup_poly N).comp (flatten N)

private theorem worthwhile_poly :
    ComputableInPolyTime (fun d : Board × Names => worthwhile d.1 d.2) (encPair M K) B := by
  let base := fst M K
  let xs := snd M K
  let rows := localRows_poly.comp (base.snd'.prod xs)
  let reduced := unary_lt' (const 3) ((length_list R).comp rows)
  exact bool_and' reduced (unary_le' (const 2) ((length_list N).comp xs))

private theorem replace_poly :
    ComputableInPolyTime (fun d : (Board × Names) × Result => replace d.1.1 d.1.2 d.2)
      (encPair (encPair M K) ResultCode) M := by
  let base := fst (encPair M K) ResultCode
  let far := outsideBoard_poly.comp base
  let raw := (snd (encPair M K) ResultCode).snd'
  exact far.fst'.prod (listAppend' far.snd' raw)

private theorem inspectPrepared_poly :
    ComputableInPolyTime (fun d : (Query × Names) × List Arm => inspectPrepared d.1.1 d.1.2 d.2)
      (encPair (encPair Q K) Arms) O := by
  let frame := encPair Q K
  let q := (fst frame Arms).fst'
  let arms := snd frame Arms
  let reading := q.snd'.prod arms
  let low := table_poly.comp (reading.prod (const false))
  let high := table_poly.comp (reading.prod (const true))
  let input := encPair frame (encPair Ps Ps)
  let base := fst frame (encPair Ps Ps)
  let a := (snd frame (encPair Ps Ps)).fst'
  let b := (snd frame (encPair Ps Ps)).snd'
  let chosen := compile_poly.comp (base.fst'.snd'.prod (base.snd'.prod a))
  let ctx := fst input ResultCode
  let material := replace_poly.comp ((ctx.fst'.fst'.fst'.prod ctx.fst'.snd').prod (snd input ResultCode))
  let install := optionMapWithInput
    (f := fun (d : (Query × Names) × List Phase × List Phase) result => replace d.1.1.1 d.1.2 result)
    chosen material
  let code := (beq a b).ite install (const (encOut := O) none)
  exact (code.comp ((fst frame Arms).prod (low.prod high))).of_enc_eq (fun _ => by simp [inspectPrepared])

theorem inspect_poly : ComputableInPolyTime inspect Q O := by
  let ns := snd Q Ks
  let q := fst Q Ks
  let xs := private_poly.comp ns
  let quick := worthwhile_poly.comp (q.fst'.prod xs)
  let arms := prepare_poly.comp (q.fst'.prod ns)
  let read := inspectPrepared_poly.comp ((q.prod xs).prod arms)
  let code := (quick.ite read (const (encOut := O) none)).comp (id'.prod selected_poly)
  exact code.of_enc_eq (fun _ => rfl)

private theorem pins_poly : ComputableInPolyTime FourBoundary.pinNames E K := by
  let p := id' (encIn := E)
  exact cons' p.fst' (cons' p.snd'.fst' (cons' p.snd'.snd'.fst' (cons' p.snd'.snd'.snd' (const []))))

private theorem extensions_poly :
    ComputableInPolyTime (fun d : Formula × FourBoundary.Pins => extensions d.1 d.2) (encPair C E) Ks := by
  let ctx := fst (encPair C E) N
  let v := snd (encPair C E) N
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C E)
  let larger := binary_lt' ctx.snd'.snd'.snd'.snd' v
  let ends := filterWithInput (test := fun (d : Formula × FourBoundary.Pins) x => decide (d.2.2.2.2 < x))
    names larger
  let append := listAppend' (pins_poly.comp ctx.snd') (cons' v (const []))
  exact mapWithInput (f := fun (d : Formula × FourBoundary.Pins) x => FourBoundary.pinNames d.2 ++ [x])
    ends append

theorem quintuples_poly : ComputableInPolyTime quintuples C Ks :=
  flatMapWithInput (f := fun f p => extensions f p) quadruples_poly extensions_poly

theorem wideStep_poly : ComputableInPolyTime wideStep M O := by
  have scanPoly : ComputableInPolyTime scan M O :=
    findSome_poly (offer := fun s ports => inspect (s,ports)) (quintuples_poly.comp (snd G C)) inspect_poly
  exact scanPoly.comp FourBoundary.Affine.Joint.normalize_poly

theorem step_poly : ComputableInPolyTime step M O :=
  (optionElimWithInput (body := fun (_ : Board) t => some t) wideStep_poly
    FourBoundary.Affine.Joint.Mixed.Aux.step_poly ((optionSome M).comp (snd M M))).of_enc_eq
    (fun s => by cases h : wideStep s <;> simp [step,h])

theorem close_poly : ComputableInPolyTime close M M :=
  (FourBoundary.Affine.Joint.Mixed.closeWith_poly step_poly (fun h => step_bounds h)).of_enc_eq
    (fun s => congrArg M (run_agrees s.2.length s))

#print axioms quintuples_poly
#print axioms inspect_poly
#print axioms wideStep_poly
#print axioms close_poly

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
