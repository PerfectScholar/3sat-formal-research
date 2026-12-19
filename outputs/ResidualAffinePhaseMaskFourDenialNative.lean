import ResidualAffinePhaseMaskFourDenialSolve
import ResidualAffinePhaseMaskThreeDenialNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open SharedAffineDenialReplay (Book encBook encCut)
open ThreeDenial (Pivot ChoiceTag)
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encQuery
private abbrev K := encBook
private abbrev D := XORSAT.Dense.encRow
private abbrev P := encPair D L
private abbrev V := encList P
private abbrev M := encOption P
private abbrev T := encPair B M
private abbrev H := encPair K R
private abbrev U := encList T
private abbrev FT := encPair T B
private abbrev Entry := encPair R FT
private abbrev TB := encList Entry
private abbrev KV := encPair K C
private abbrev MR := encPair R encCut
private abbrev E := encPair R R
private abbrev EL := encList E
private abbrev EE := encPair E E
private abbrev S := encPair C C
private abbrev O := encOption B

attribute [local irreducible] MinimumClause.trim SharedAffineDenialReplay.mapPin in
theorem feature_poly : ComputableInPolyTime feature H FT := by
  let ctx := encPair H R
  let b := (fst H R).fst'
  let row := snd H R
  let lit := (headD (encA := L) (encL := R) ((0,false) : Literal Nat)).comp row
  have key := SharedAffineDenialReplay.pin_poly.comp (b.prod lit)
  have empty := (listIsEmpty' L).comp row
  let size := (length_list L).comp row
  have unit := beq size (const (encOut := encUnary) 1)
  have double := beq size (const (encOut := encUnary) 2)
  have tagged := ((const (encOut := B) false).prod ((optionSome P).comp (key.prod lit))).prod (const (encOut := B) false)
  have miss := const (encIn := ctx) (encOut := FT) ((false,none),false)
  have choose := empty.ite (const (encOut := FT) ((true,none),false))
    (unit.ite tagged (double.ite (const (encOut := FT) ((false,none),true)) miss))
  have picked : ComputableInPolyTime (fun p : (Book × Row) × Row =>
      match p.2 with
      | [] => ((true,none),false)
      | [l] => ((false,some (SharedAffineDenialReplay.mapPin p.1.1 l,l)),false)
      | [_,_] => ((false,none),true)
      | _ => ((false,none),false)) ctx FT :=
    choose.of_enc_eq (fun ⟨_,r⟩ => by
      rcases r with _ | ⟨a,as⟩
      · rfl
      rcases as with _ | ⟨b,bs⟩
      · rfl
      cases bs <;> rfl)
  have program := optionElimWithInput
    (body := fun (p : Book × Row) row =>
      match row with
      | [] => ((true,none),false)
      | [l] => ((false,some (SharedAffineDenialReplay.mapPin p.1 l,l)),false)
      | [_,_] => ((false,none),true)
      | _ => ((false,none),false))
    MinimumClause.trim_poly (const (encOut := FT) ((false,none),false)) picked
  exact program.of_enc_eq (fun p => by
    cases form : MinimumClause.trim p with
    | none => simp [feature,form]
    | some r =>
      rcases r with _ | ⟨a,as⟩
      · simp [feature,form]
      rcases as with _ | ⟨b,bs⟩
      · simp [feature,form]
      cases bs <;> simp [feature,form])

attribute [local irreducible] feature in
theorem table_poly : ComputableInPolyTime table KV TB := by
  let ctx := fst KV R
  let row := snd KV R
  exact mapWithInput (f := fun (p : Book × CNF Nat) r => (r,feature (p.1,r))) (snd K C)
    (row.prod (feature_poly.comp (ctx.fst'.prod row)))

theorem quarters_poly : ComputableInPolyTime quarters TB C := by
  have kept := filterWithInput (test := fun (_ : Table) r => r.2.2) (id' (encIn := TB)) (snd TB Entry).snd'.snd'
  exact (map (fst R FT)).comp kept

theorem tags_poly : ComputableInPolyTime tags TB U := map ((snd R FT).fst')

private theorem choices_poly : ComputableInPolyTime (fun t : List ChoiceTag => t.filterMap Prod.snd) U V := by
  have one := cons' (snd T P) (const ([] : List Pivot))
  have part := optionElimWithInput (body := fun (_ : ChoiceTag) p => [p])
    (snd B M) (const ([] : List Pivot)) one
  have toList : ComputableInPolyTime (fun p : ChoiceTag => p.2.toList) T V :=
    part.of_enc_eq (fun ⟨_,p⟩ => by cases p <;> rfl)
  exact ((flatten P).comp (map toList)).of_enc_eq (fun xs => by
    rw [List.filterMap_eq_flatMap_toList]
    rfl)

theorem halfPivots_poly : ComputableInPolyTime halfPivots TB V :=
  ThreeDenial.unique_poly.comp (choices_poly.comp tags_poly)

theorem neighbors_poly : ComputableInPolyTime neighbors (encPair KV MR) EL := by
  let input := encPair KV MR
  let ctx := fst input R
  let row := snd input R
  have separate := bool_not.comp (SharedAffineDenialReplay.survives_poly.comp
    (ctx.fst'.fst'.prod (ctx.snd'.snd'.prod row)))
  have kept := filterWithInput (test := fun (p : (Book × CNF Nat) × DenialAntichain.Marked) c =>
    !SharedAffineDenialReplay.survives p.1.1 p.2.2 c) (fst KV MR).snd' separate
  exact mapWithInput (f := fun (p : (Book × CNF Nat) × DenialAntichain.Marked) c => (p.2.1,c))
    kept (ctx.snd'.fst'.prod row)

attribute [local irreducible] neighbors DenialAntichain.mark in
theorem edges_poly : ComputableInPolyTime edges KV EL := by
  let named := fst KV R
  let row := snd KV R
  have tags := mapWithInput (f := fun (p : Book × CNF Nat) c => DenialAntichain.mark p.1 c) (snd K C)
    (DenialAntichain.mark_poly.comp (named.fst'.prod row))
  exact flatMapWithInput (f := fun (p : Book × CNF Nat) c => neighbors (p,c)) tags neighbors_poly

theorem bridges_poly : ComputableInPolyTime bridges (encPair EL EE) B := by
  let t := fst EL EE
  let l := (snd EL EE).fst'
  let r := (snd EL EE).snd'
  exact bool_and' (bool_and' (bool_and' (contains t (l.fst'.prod r.fst')) (contains t (l.fst'.prod r.snd')))
    (contains t (l.snd'.prod r.fst'))) (contains t (l.snd'.prod r.snd'))

attribute [local irreducible] bridges in
theorem hasSquare_poly : ComputableInPolyTime hasSquare EL B := by
  let args := encPair EL E
  let ctx := fst args E
  let r := snd args E
  have crosses := bridges_poly.comp (ctx.fst'.prod (ctx.snd'.prod r))
  have second := anyWithInput (test := fun (p : List Pair × Pair) b => bridges (p.1,(p.2,b))) (fst EL E) crosses
  exact anyWithInput (test := fun (t : List Pair) a => t.any fun b => bridges (t,(a,b))) id' second

theorem quarterCover_poly : ComputableInPolyTime quarterCover KV B := hasSquare_poly.comp edges_poly

theorem branch_poly : ComputableInPolyTime branch (encPair Q P) B := by
  let q := fst Q P
  let pivot := snd Q P
  exact ThreeDenial.detects_poly.comp ((cons' (AffineClauseLearning.pin_poly.comp pivot.snd') q.fst').prod q.snd')

attribute [local irreducible] tags halfPivots CollectiveDenial.readTags quarterCover branch in
theorem inspect_poly : ComputableInPolyTime inspect (encPair Q (encPair K TB)) B := by
  let input := encPair Q (encPair K TB)
  let data := snd Q (encPair K TB)
  let t := data.snd'
  let ctx := fst input P
  have short := CollectiveDenial.readTags_poly.comp ((map ThreeDenial.forget_poly).comp (tags_poly.comp t))
  have possible := halfPivots_poly.comp t
  have test := branch_poly.comp (ctx.fst'.prod (snd input P))
  have split := anyWithInput (test := fun (p : Query × (Book × Table)) r => branch (p.1,r)) possible test
  have square := quarterCover_poly.comp (data.fst'.prod (quarters_poly.comp t))
  exact short.ite (const true) (split.ite (const true) square)

attribute [local irreducible] table inspect in
theorem detects_poly : ComputableInPolyTime detects Q B := by
  let q := fst Q K
  let b := snd Q K
  have data := table_poly.comp (b.prod q.snd')
  have root := (b.snd'.fst').ite (inspect_poly.comp (q.prod (b.prod data))) (const true)
  exact root.comp (id'.prod (SharedAffineDenialReplay.build_poly.comp (fst G C)))

attribute [local irreducible] detects in
theorem remove_poly : ComputableInPolyTime (fun p : AffineRows.Equations × (Row × CNF Nat) => remove p.1 p.2.1 p.2.2)
    (encPair G (encPair R C)) B := by
  let f := fst G (encPair R C)
  let p := snd G (encPair R C)
  have cut := listAppend' (AffineClauseVolume.deny_poly.comp p.fst') f
  exact detects_poly.comp (cut.prod p.snd')

attribute [local irreducible] remove in
theorem tick_poly :
    ComputableInPolyTime (fun p : (AffineRows.Equations × ThreeDenial.SafeSweep.State) × Row => ThreeDenial.SafeSweep.tick (remove p.1.1) p.1.2 p.2)
      (encPair (encPair G S) R) S := by
  let ctx := fst (encPair G S) R
  let c := snd (encPair G S) R
  let before := ctx.snd'.fst'
  let rest := listDropWithInput ctx.snd'.snd' (const 1)
  have can := remove_poly.comp (ctx.fst'.prod (c.prod (listAppend' before rest)))
  exact (can.ite before (cons' c before)).prod rest

private theorem tick_growth (test : ThreeDenial.SafeSweep.Test) (s : ThreeDenial.SafeSweep.State) (c : Row) :
    (S (ThreeDenial.SafeSweep.tick test s c)).length ≤ (S s).length + (4*(R c).length+2) := by
  have shortened := length_encList_sublist R (List.drop_sublist (i := 1) (l := s.2))
  change (C (s.2.drop 1)).length ≤ (C s.2).length at shortened
  unfold ThreeDenial.SafeSweep.tick
  dsimp only
  split <;> simp only [S,encPair_apply,List.length_append,length_frame]
  · omega
  · change 2 * ((encList R) (c::s.1)).length + 1 + (C (s.2.drop 1)).length ≤
      2 * ((encList R) s.1).length + 1 + (C s.2).length + (4*(R c).length+2)
    simp only [encList_cons,List.length_append,length_frame]
    omega

attribute [local irreducible] ThreeDenial.SafeSweep.tick ThreeDenial.SafeSweep.run remove in
theorem sweep_poly : ComputableInPolyTime (fun p : Query => ThreeDenial.SafeSweep.run (remove p.1) [] p.2) Q C := by
  let state := encPair Q S
  let ctx := fst state R
  have update : ComputableInPolyTime (fun p : (Query × ThreeDenial.SafeSweep.State) × Row => ThreeDenial.SafeSweep.tick (remove p.1.1.1) p.1.2 p.2)
      (encPair state R) S :=
    tick_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd state R))
  have program : ComputableInPolyTime (fun p : Query => p.2.foldl (ThreeDenial.SafeSweep.tick (remove p.1)) ([],p.2)) Q S := by
    refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := S)
      (list := Prod.snd) (step := fun p : Query => ThreeDenial.SafeSweep.tick (remove p.1))
      (growth := fun p => 4 * (Q p).length + 2) ((const ([] : CNF Nat)).prod (snd G C))
      ⟨snd G C,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 2),?_⟩
    intro p kept c used
    have size : (R c).length ≤ (Q p).length :=
      (length_le_encList_of_mem R used).trans (length_le_encPair_right G C p)
    exact (tick_growth (remove p.1) kept c).trans (by omega)
  exact (((listReverse R).comp (fst C C)).comp program).of_enc_eq (fun p => by
    simp [Function.comp_apply,ThreeDenial.SafeSweep.fold_replays]
    rfl)

attribute [local irreducible] SeedBinary.extend ThreeDenial.SafeSweep.run remove in
theorem contract_poly : ComputableInPolyTime contract Q Q :=
  (fst G C).prod (sweep_poly.comp (SeedBinary.extend_poly.prod (snd G C)))

attribute [local irreducible] contract Feedback.close ThreeDenial.prepare in
theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  contract_poly.comp (Feedback.close_poly.comp (ThreeDenial.prepare_poly.comp contract_poly))

attribute [local irreducible] prepare DenialAntichain.attempt ThreeDenial.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have route : ComputableInPolyTime (fun q : Query => DenialAntichain.attempt (prepare q)) Q O :=
    DenialAntichain.attempt_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) route ThreeDenial.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : DenialAntichain.attempt (prepare q) <;> simp [solve,h])

attribute [local irreducible] solve MinimumClause.ofCNF in
theorem solveCNF_poly : ComputableInPolyTime solveCNF C O := solve_poly.comp MinimumClause.ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.FourDenial
