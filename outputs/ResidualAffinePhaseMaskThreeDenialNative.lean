import ResidualAffinePhaseMaskThreeDenialSolve
import ResidualAffinePhaseMaskCollectiveDenialNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open SharedAffineDenialReplay (Book encBook)
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 1400000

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
private abbrev Old := encPair B (encOption D)
private abbrev H := encPair K R
private abbrev U := encList T
private abbrev S := encPair C C
private abbrev O := encOption B

theorem keyEqual_poly : ComputableInPolyTime keyEqual (encPair D D) B := by
  have fields : ComputableInPolyTime (fun r : Key => r.coeffs) D encBits := by fun_prop
  have charge : ComputableInPolyTime (fun r : Key => r.rhs) D B := by fun_prop
  let left := fst D D
  let right := snd D D
  exact bool_and' (beq (fields.comp left) (fields.comp right)) (beq (charge.comp left) (charge.comp right))

attribute [local irreducible] MinimumClause.trim SharedAffineDenialReplay.mapPin in
theorem label_poly : ComputableInPolyTime label H T := by
  let ctx := encPair H R
  let book := (fst H R).fst'
  let row := snd H R
  let first := (headD (encA := L) (encL := R) ((0,false) : Literal Nat)).comp row
  have key := SharedAffineDenialReplay.pin_poly.comp (book.prod first)
  have empty := (listIsEmpty' L).comp row
  have unit := beq ((length_list L).comp row) (const (encOut := encUnary) 1)
  have tagged := (const (encOut := B) false).prod ((optionSome P).comp (key.prod first))
  have pick := empty.ite (const (encOut := T) (true,none)) (unit.ite tagged (const (false,none)))
  have branch : ComputableInPolyTime (fun p : (Book × Row) × Row =>
      match p.2 with
      | [] => (true,none)
      | [l] => (false,some (SharedAffineDenialReplay.mapPin p.1.1 l,l))
      | _ => (false,none)) ctx T :=
    pick.of_enc_eq (fun p => by
      obtain ⟨_,r⟩ := p
      cases r with
      | nil => rfl
      | cons _ ls => cases ls <;> rfl)
  have program := optionElimWithInput
    (body := fun (p : Book × Row) row =>
      match row with
      | [] => (true,none)
      | [l] => (false,some (SharedAffineDenialReplay.mapPin p.1 l,l))
      | _ => (false,none))
    MinimumClause.trim_poly (const (encOut := T) (false,none)) branch
  exact program.of_enc_eq (fun p => by
    cases form : MinimumClause.trim p with
    | none => simp [label,form]
    | some r => cases r with
      | nil => simp [label,form]
      | cons l tail => cases tail <;> simp [label,form])

theorem forget_poly : ComputableInPolyTime forget T Old := by
  have project := (optionSome D).comp (snd T P).fst'
  have result := optionElimWithInput (body := fun (_ : ChoiceTag) (p : Pivot) => some p.1)
    (snd B M) (const (encOut := encOption D) none) project
  exact (fst B M).prod (result.of_enc_eq (fun ⟨_,p⟩ => by cases p <;> rfl))

theorem unique_poly : ComputableInPolyTime unique V V := by
  let ctx := fst (encPair V P) P
  let right := snd (encPair V P) P
  have test := keyEqual_poly.comp (ctx.snd'.fst'.prod right.fst')
  exact eraseDupsByWithInput (r := fun (_ : List Pivot) (p q : Pivot) => keyEqual (p.1,q.1)) (id' (encIn := V)) test

private theorem choices_poly : ComputableInPolyTime (fun xs : List ChoiceTag => xs.filterMap Prod.snd) U V := by
  have one := cons' (snd T P) (const ([] : List Pivot))
  have part := optionElimWithInput (body := fun (_ : ChoiceTag) p => [p])
    (snd B M) (const ([] : List Pivot)) one
  have toList : ComputableInPolyTime (fun p : ChoiceTag => p.2.toList) T V :=
    part.of_enc_eq (fun ⟨_,p⟩ => by cases p <;> rfl)
  exact ((flatten P).comp (map toList)).of_enc_eq (fun xs => by
    rw [List.filterMap_eq_flatMap_toList]
    rfl)

theorem branch_poly : ComputableInPolyTime branch (encPair Q P) B := by
  let q := fst Q P
  let pivot := snd Q P
  have goal := cons' (AffineClauseLearning.pin_poly.comp pivot.snd') q.fst'
  exact CollectiveDenial.detects_poly.comp ((SharedAffineDenialReplay.build_poly.comp goal).prod q.snd')

attribute [local irreducible] keyEqual unique branch forget CollectiveDenial.readTags in
theorem inspect_poly : ComputableInPolyTime inspect (encPair Q U) B := by
  let ctx := encPair Q U
  let tags := snd Q U
  have old := CollectiveDenial.readTags_poly.comp ((map forget_poly).comp tags)
  have candidates := (unique_poly.comp choices_poly).comp tags
  have test := branch_poly.comp (((fst ctx P).fst').prod (snd ctx P))
  have branches := anyWithInput (test := fun (p : Query × List ChoiceTag) r => branch (p.1,r)) candidates test
  exact (old.ite (const true) branches).of_enc_eq (fun p => by
    cases h : CollectiveDenial.readTags (p.2.map forget) <;> simp [inspect,Function.comp_apply,h])

attribute [local irreducible] label inspect in
theorem detects_poly : ComputableInPolyTime detects Q B := by
  let source := encPair K C
  let mark := label_poly.comp (((fst source R).fst').prod (snd source R))
  have all := mapWithInput (f := fun (p : Book × CNF Nat) c => label (p.1,c)) (snd K C) mark
  let q := fst Q K
  let b := snd Q K
  have tags := all.comp (b.prod q.snd')
  have check := (b.snd'.fst').ite (inspect_poly.comp (q.prod tags)) (const true)
  exact check.comp (id'.prod (SharedAffineDenialReplay.build_poly.comp (fst G C)))

attribute [local irreducible] detects in
theorem remove_poly : ComputableInPolyTime (fun p : AffineRows.Equations × (Row × CNF Nat) => remove p.1 p.2.1 p.2.2)
    (encPair G (encPair R C)) B := by
  let f := fst G (encPair R C)
  let p := snd G (encPair R C)
  have cut := listAppend' (AffineClauseVolume.deny_poly.comp p.fst') f
  exact detects_poly.comp (cut.prod p.snd')

attribute [local irreducible] remove in
theorem tick_poly :
    ComputableInPolyTime (fun p : (AffineRows.Equations × SafeSweep.State) × Row => SafeSweep.tick (remove p.1.1) p.1.2 p.2)
      (encPair (encPair G S) R) S := by
  let ctx := fst (encPair G S) R
  let c := snd (encPair G S) R
  let before := ctx.snd'.fst'
  let rest := listDropWithInput ctx.snd'.snd' (const 1)
  have can := remove_poly.comp (ctx.fst'.prod (c.prod (listAppend' before rest)))
  exact (can.ite before (cons' c before)).prod rest

private theorem tick_growth (test : SafeSweep.Test) (s : SafeSweep.State) (c : Row) :
    (S (SafeSweep.tick test s c)).length ≤ (S s).length + (4*(R c).length+2) := by
  have shortened := length_encList_sublist R (List.drop_sublist (i := 1) (l := s.2))
  change (C (s.2.drop 1)).length ≤ (C s.2).length at shortened
  unfold SafeSweep.tick
  dsimp only
  split <;> simp only [S,encPair_apply,List.length_append,length_frame]
  · omega
  · change 2 * ((encList R) (c::s.1)).length + 1 + (C (s.2.drop 1)).length ≤
      2 * ((encList R) s.1).length + 1 + (C s.2).length + (4*(R c).length+2)
    simp only [encList_cons,List.length_append,length_frame]
    omega

attribute [local irreducible] SafeSweep.tick SafeSweep.run remove in
theorem sweep_poly : ComputableInPolyTime (fun p : Query => SafeSweep.run (remove p.1) [] p.2) Q C := by
  let state := encPair Q S
  let ctx := fst state R
  have update : ComputableInPolyTime (fun p : (Query × SafeSweep.State) × Row => SafeSweep.tick (remove p.1.1.1) p.1.2 p.2)
      (encPair state R) S :=
    tick_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd state R))
  have program : ComputableInPolyTime (fun p : Query => p.2.foldl (SafeSweep.tick (remove p.1)) ([],p.2)) Q S := by
    refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := S)
      (list := Prod.snd) (step := fun p : Query => SafeSweep.tick (remove p.1))
      (growth := fun p => 4 * (Q p).length + 2) ((const ([] : CNF Nat)).prod (snd G C))
      ⟨snd G C,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 2),?_⟩
    intro p kept c used
    have size : (R c).length ≤ (Q p).length :=
      (length_le_encList_of_mem R used).trans (length_le_encPair_right G C p)
    exact (tick_growth (remove p.1) kept c).trans (by omega)
  exact (((listReverse R).comp (fst C C)).comp program).of_enc_eq (fun p => by
    simp [Function.comp_apply,SafeSweep.fold_replays]
    rfl)

attribute [local irreducible] SeedBinary.extend SafeSweep.run remove in
theorem contract_poly : ComputableInPolyTime contract Q Q :=
  (fst G C).prod (sweep_poly.comp (SeedBinary.extend_poly.prod (snd G C)))

attribute [local irreducible] contract Feedback.close CollectiveDenial.prepare in
theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  contract_poly.comp (Feedback.close_poly.comp (CollectiveDenial.prepare_poly.comp contract_poly))

attribute [local irreducible] prepare DenialAntichain.attempt CollectiveDenial.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have route : ComputableInPolyTime (fun q : Query => DenialAntichain.attempt (prepare q)) Q O :=
    DenialAntichain.attempt_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) route CollectiveDenial.solve_poly answer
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

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial
