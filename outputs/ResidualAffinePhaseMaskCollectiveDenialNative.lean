import ResidualAffinePhaseMaskCollectiveDenialSolve
import ResidualAffinePhaseMaskDenialAntichainNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open SharedAffineDenialReplay (Book encBook)
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 1200000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encQuery
private abbrev K := encBook
private abbrev D := XORSAT.Dense.encRow
private abbrev V := encList D
private abbrev M := encOption D
private abbrev T := encPair B M
private abbrev H := encPair K R
private abbrev S := encPair C C
private abbrev O := encOption B

theorem opposed_poly : ComputableInPolyTime opposed (encPair D D) B := by
  have fields : ComputableInPolyTime (fun r : Key => r.coeffs) D encBits := by fun_prop
  have charge : ComputableInPolyTime (fun r : Key => r.rhs) D B := by fun_prop
  let one := fst D D
  let two := snd D D
  exact bool_and' (beq (fields.comp one) (fields.comp two)) (bool_not.comp (beq (charge.comp one) (charge.comp two)))

attribute [local irreducible] MinimumClause.trim SharedAffineDenialReplay.mapPin in
theorem classify_poly : ComputableInPolyTime classify H T := by
  let ctx := encPair H R
  let book := (fst H R).fst'
  let row := snd H R
  let first := (headD (encA := L) (encL := R) ((0,false) : Literal Nat)).comp row
  have key := SharedAffineDenialReplay.pin_poly.comp (book.prod first)
  have empty := (listIsEmpty' L).comp row
  have unit := beq ((length_list L).comp row) (const (encOut := encUnary) 1)
  have tag := unit.ite ((const (encOut := B) false).prod ((optionSome D).comp key)) (const (encOut := T) (false,none))
  have classifySome := empty.ite (const (encOut := T) (true,none)) tag
  have branch : ComputableInPolyTime (fun p : (Book × Row) × Row =>
      match p.2 with
      | [] => (true,none)
      | [l] => (false,some (SharedAffineDenialReplay.mapPin p.1.1 l))
      | _ => (false,none)) ctx T :=
    classifySome.of_enc_eq (fun p => by
      obtain ⟨b,r⟩ := p
      cases r with
      | nil => rfl
      | cons l ls => cases ls <;> rfl)
  have program := optionElimWithInput
    (body := fun (p : Book × Row) row =>
      match row with
      | [] => (true,none)
      | [l] => (false,some (SharedAffineDenialReplay.mapPin p.1 l))
      | _ => (false,none))
    MinimumClause.trim_poly (const (encOut := T) (false,none)) branch
  exact program.of_enc_eq (fun p => by
    cases form : MinimumClause.trim p with
    | none => simp [classify,form]
    | some r => cases r with
      | nil => simp [classify,form]
      | cons l tail => cases tail <;> simp [classify,form])

attribute [local irreducible] opposed in
theorem keyCollision_poly : ComputableInPolyTime keyCollision V B := by
  let ctx := encPair V D
  have test := opposed_poly.comp ((fst ctx D).snd'.prod (snd ctx D))
  have inner := anyWithInput (test := fun (p : List Key × Key) y => opposed (p.2,y)) (fst V D) test
  exact anyWithInput (test := fun (xs : List Key) x => xs.any fun y => opposed (x,y)) id' inner

private theorem toList_poly : ComputableInPolyTime (fun t : Tag => t.2.toList) T V := by
  have one := cons' (snd T D) (const ([] : List Key))
  have program := optionElimWithInput (body := fun (_ : Tag) d => [d]) (snd B M) (const ([] : List Key)) one
  exact program.of_enc_eq (fun ⟨_,key⟩ => by cases key <;> rfl)

attribute [local irreducible] keyCollision in
theorem readTags_poly : ComputableInPolyTime readTags (encList T) B := by
  have whole := anyWithInput (test := fun (_ : List Tag) tag => tag.1) id'
    ((fst B M).comp (snd (encList T) T))
  have keys : ComputableInPolyTime (fun xs : List Tag => xs.filterMap Prod.snd) (encList T) V :=
    ((flatten D).comp (map toList_poly)).of_enc_eq (fun xs => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  exact bool_or' whole (keyCollision_poly.comp keys)

attribute [local irreducible] classify readTags in
theorem detects_poly : ComputableInPolyTime detects (encPair K C) B := by
  let ctx := encPair K C
  let b := fst K C
  let f := snd K C
  have tags := mapWithInput (f := fun (p : Book × CNF Nat) r => classify (p.1,r)) f
    (classify_poly.comp (((fst ctx R).fst').prod (snd ctx R)))
  exact (b.snd'.fst').ite (readTags_poly.comp tags) (const true)

attribute [local irreducible] detects in
theorem remove_poly : ComputableInPolyTime (fun p : AffineRows.Equations × (Row × CNF Nat) => remove p.1 p.2.1 p.2.2)
    (encPair G (encPair R C)) B := by
  let f := fst G (encPair R C)
  let p := snd G (encPair R C)
  have cut := listAppend' (AffineClauseVolume.deny_poly.comp p.fst') f
  exact detects_poly.comp ((SharedAffineDenialReplay.build_poly.comp cut).prod p.snd')

attribute [local irreducible] remove in
theorem tick_poly : ComputableInPolyTime (fun p : (AffineRows.Equations × SweepState) × Row => tick p.1.1 p.1.2 p.2)
    (encPair (encPair G S) R) S := by
  let ctx := fst (encPair G S) R
  let c := snd (encPair G S) R
  let before := ctx.snd'.fst'
  let rest := listDropWithInput ctx.snd'.snd' (const 1)
  have can := remove_poly.comp (ctx.fst'.prod (c.prod (listAppend' before rest)))
  exact (can.ite before (cons' c before)).prod rest

attribute [local irreducible] remove in
private theorem tick_growth (F : AffineRows.Equations) (s : SweepState) (c : Row) :
    (S (tick F s c)).length ≤ (S s).length + (4*(R c).length+2) := by
  have shortened := length_encList_sublist R (List.drop_sublist (i := 1) (l := s.2))
  change (C (s.2.drop 1)).length ≤ (C s.2).length at shortened
  unfold tick
  dsimp only
  split <;> simp only [S,encPair_apply,List.length_append,length_frame]
  · omega
  · change 2 * ((encList R) (c::s.1)).length + 1 + (C (s.2.drop 1)).length ≤
      2 * ((encList R) s.1).length + 1 + (C s.2).length + (4*(R c).length+2)
    simp only [encList_cons,List.length_append,length_frame]
    omega

attribute [local irreducible] tick sweep in
theorem sweep_poly : ComputableInPolyTime (fun p : Query => sweep p.1 [] p.2) Q C := by
  let state := encPair Q S
  let ctx := fst state R
  have update : ComputableInPolyTime (fun p : (Query × SweepState) × Row => tick p.1.1.1 p.1.2 p.2)
      (encPair state R) S :=
    tick_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd state R))
  have program : ComputableInPolyTime (fun p : Query => p.2.foldl (tick p.1) ([],p.2)) Q S := by
    refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := S)
      (list := Prod.snd) (step := fun p : Query => tick p.1)
      (growth := fun p => 4 * (Q p).length + 2) ((const ([] : CNF Nat)).prod (snd G C))
      ⟨snd G C,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 2),?_⟩
    intro p kept c used
    have size : (R c).length ≤ (Q p).length :=
      (length_le_encList_of_mem R used).trans (length_le_encPair_right G C p)
    exact (tick_growth p.1 kept c).trans (by omega)
  exact (((listReverse R).comp (fst C C)).comp program).of_enc_eq
    (fun p => by simp [Function.comp_apply,fold_replays]; rfl)

attribute [local irreducible] SeedBinary.extend sweep in
theorem contract_poly : ComputableInPolyTime contract Q Q :=
  (fst G C).prod (sweep_poly.comp (SeedBinary.extend_poly.prod (snd G C)))

attribute [local irreducible] contract Feedback.close DenialAntichain.prepare in
theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  contract_poly.comp (Feedback.close_poly.comp (DenialAntichain.prepare_poly.comp contract_poly))

attribute [local irreducible] prepare DenialAntichain.attempt DenialAntichain.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have first : ComputableInPolyTime (fun q : Query => DenialAntichain.attempt (prepare q)) Q O :=
    DenialAntichain.attempt_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) first DenialAntichain.solve_poly answer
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

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial
