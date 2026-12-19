import ResidualAffinePhaseMaskJointFactors

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open TwoTerminal (Names)
open SignedAffineStamps (Stamp Stamps analyze stamps stamp)
open scoped Cslib.Complexity.XORSAT.Dense

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev G := encSystem
private abbrev R := XORSAT.Dense.encRow
private abbrev S := encPair N R
private abbrev D := encList S
private abbrev A := encPair B D

theorem support_poly : ComputableInPolyTime (fun p : Names × List Bool => support p.1 p.2)
    (encPair K encBits) K := by
  let input := encPair K encBits
  let pair := encPair N B
  let framed := bitsToList.comp (snd K encBits)
  have joined := (ComputableInPolyTime.zip N B).comp ((fst K encBits).prod framed)
  have kept := filter (snd N B)
  exact ((map (fst N B)).comp kept).comp joined

theorem equation_poly : ComputableInPolyTime (fun p : Names × Stamp => equation p.1 p.2)
    (encPair K S) encEqn := by
  let s := snd K S
  have coeffs : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.coeffs) R encBits := by fun_prop
  have rhs : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.rhs) R B := by fun_prop
  have names := support_poly.comp ((fst K S).prod (coeffs.comp s.snd'))
  exact encAffineEquation_mk_polyTime N (cons' s.fst' names) (rhs.comp s.snd')

private theorem analyze_names (F : Equations) : ((analyze F).2.map Prod.fst) = XORSAT.labels F := by
  simp [analyze,stamps,stamp,List.map_map,Function.comp_def]

attribute [local irreducible] analyze in
theorem board_poly : ComputableInPolyTime board G G := by
  let data := snd B D
  let names := (map (fst N R)).comp data
  let arg := fst A S
  have row := equation_poly.comp ((names.comp arg).prod (snd A S))
  have equations := mapWithInput (encIn := A) (encA := S)
    (f := fun p r => equation (p.2.map Prod.fst) r) data row
  have choose := (fst B D).ite equations (const ([⟨[],true⟩] : Equations))
  exact (choose.comp SignedAffineStamps.analyze_poly).of_enc_eq (fun f => by
    simp only [Function.comp_apply,board,analyze_names]
    rfl)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineClauseLearning (pin_poly)
open TwoTerminal (Names)

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev O := encOption B
private abbrev P := encPair Q K

attribute [local irreducible] Readout.board Factors.observed

theorem tag_poly : ComputableInPolyTime tag K R :=
  map ((id' (encIn := N)).prod (const (encOut := B) true))

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop

theorem scaffold_poly : ComputableInPolyTime scaffold Q C :=
  listAppend' (snd G C) ((map (tag_poly.comp vars_poly)).comp (fst G C))

theorem groups_poly : ComputableInPolyTime groups Q (encList K) :=
  ClosedComponentSqueeze.components_poly.comp scaffold_poly

theorem normalized_poly : ComputableInPolyTime normalized Q Q :=
  (Readout.board_poly.comp (fst G C)).prod (snd G C)

theorem packet_poly : ComputableInPolyTime (fun p : Query × Names => packet p.1 p.2) P Q := by
  let p := fst P E
  let e := snd P E
  let b := (fst (encPair P E) N).fst'.snd'
  let v := snd (encPair P E) N
  have hit := anyWithInput (encIn := encPair P E) (encA := N)
    (test := fun p v => p.1.2.contains v) (vars_poly.comp e) (contains b v)
  have rows := filterWithInput (encIn := P) (encA := E)
    (test := fun p e => e.vars.any p.2.contains) (fst Q K).fst' hit
  have body := TwoTerminal.localRows_poly.comp ((fst Q K).snd'.prod (snd Q K))
  exact rows.prod body

theorem nullary_poly : ComputableInPolyTime nullary Q Q := by
  have rows := filter ((listIsEmpty' N).comp vars_poly)
  have clauses := filter (listIsEmpty' BatchBinary.encLit)
  exact (rows.comp (fst G C)).prod (clauses.comp (snd G C))

attribute [local irreducible] groups packet nullary in
theorem split_poly : ComputableInPolyTime split Q (encList Q) := by
  have all := mapWithInput (encIn := Q) (encA := K) (f := packet) groups_poly packet_poly
  exact cons' nullary_poly all

theorem packets_poly : ComputableInPolyTime packets Q (encList Q) :=
  split_poly.comp (normalized_poly.comp Factors.observed_poly)

theorem direct_poly : ComputableInPolyTime direct Q O :=
  CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect_poly.comp
    ((map AffineClauseVolume.BoundedOverlap.solve_poly).comp packets_poly)

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have returnBit := (optionSome B).comp (snd Q B)
  exact (optionElimWithInput (body := fun (_ : Query) bit => some bit) direct_poly
    Factors.solve_poly returnBit).of_enc_eq (fun q => by unfold solve; cases direct q <;> rfl)

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have found := beq tryMask_poly (const (some true))
  have unit := pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact found.ite ((cons' unit q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint
