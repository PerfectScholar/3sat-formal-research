import ResidualAffinePhaseMaskSharedCoverSolve
import ResidualAffinePhaseMaskFourDenialNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem encEqn)

set_option maxHeartbeats 1350000

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encQuery
private abbrev P := encList C
private abbrev E := encPair C N
private abbrev W := encPair C (encList E)
private abbrev D := encPair W C
private abbrev X := encPair D C
private abbrev A := encPair U G
private abbrev S := encPair C C
private abbrev O := encOption B

theorem packets_poly (cap : Nat) : ComputableInPolyTime (packets cap) C P := by
  induction cap with
  | zero => exact Pentad.blocks_poly 0
  | succ k ih => exact listAppend' ih (Pentad.blocks_poly (k+1))

private theorem dedup_poly {α : Type} [BEq α] [LawfulBEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (List.eraseDups (α := α)) (encList enc) (encList enc) := by
  let ctx := encPair (encList enc) enc
  have test := beq (fst ctx enc).snd' (snd ctx enc)
  exact eraseDupsByWithInput (r := fun (_ : List α) (p q : α) => p == q) (id' (encIn := encList enc)) test

theorem keys_poly (cap : Nat) : ComputableInPolyTime (keys cap) C P :=
  (dedup_poly C).comp (packets_poly cap)

theorem ordered_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => ordered p.1 p.2) (encPair C C) C := by
  let p := fst (encPair C C) R
  let c := snd (encPair C C) R
  have test := contains p.snd' c
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) c => p.2.contains c) (fst C C) test

theorem budget_poly (cap : Nat) : ComputableInPolyTime (budget cap) C U := by
  have literals : ComputableInPolyTime (List.flatMap id) C (encList L) := by
    apply (flatten L).of_enc_eq
    intro f
    congr 1
    induction f with
    | nil => rfl
    | cons r rs ih => simp only [List.flatten_cons,List.flatMap_cons,id_eq,ih]
  exact unary_mul' (const cap) ((length_list L).comp literals)

theorem system_poly : ComputableInPolyTime system C G :=
  (flatten encEqn).comp ((map AffineClauseVolume.deny_poly).comp (listReverse R))

attribute [local irreducible] system in
theorem score_poly : ComputableInPolyTime score (encPair A C) N := by
  let params := fst A C
  let frame := params.snd'
  let denials := system_poly.comp (snd A C)
  have live := XORSAT.computableInPolyTime_solve.comp (listAppend' denials frame)
  have rank := (length_list encEqn).comp (AffineRelativeBasis.select_poly.comp (frame.prod denials))
  have value := binary_pow' (const 2) (unary_sub' params.fst' rank)
  exact live.ite value (const 0)

attribute [local irreducible] score in
theorem weigh_poly : ComputableInPolyTime weigh (encPair A P) (encList E) := by
  let args := fst (encPair A P) C
  let key := snd (encPair A P) C
  have price := score_poly.comp (args.fst'.prod key)
  exact mapWithInput (f := fun (p : (Nat × AffineRows.Equations) × List (CNF Nat)) g => (g,score (p.1,g)))
    (snd A P) (key.prod price)

attribute [local irreducible] keys budget weigh in
theorem buildCore_poly (cap : Nat) : ComputableInPolyTime (buildCore cap) Q W := by
  let q := fst Q C
  let pool := snd Q C
  have input := (((budget_poly cap).comp pool).prod q.fst').prod ((keys_poly cap).comp pool)
  have table := pool.prod (weigh_poly.comp input)
  exact table.comp (id'.prod ((dedup_poly R).comp (snd G C)))

theorem entry_poly : ComputableInPolyTime entry (encPair (encList E) C) N := by
  let inp := encPair (encList E) C
  let args := fst inp E
  let found := snd inp E
  have result := findWithInput (test := fun (p : List Entry × CNF Nat) r => r.1 == p.2)
    (fst (encList E) C) (beq found.fst' args.snd')
  exact (snd C N).comp (optionGetDWithInput result (const (([] : CNF Nat),0)))

attribute [local irreducible] entry ordered in
theorem lookup_poly : ComputableInPolyTime lookup (encPair W C) N := by
  let w := fst W C
  let packet := snd W C
  exact entry_poly.comp (w.snd'.prod (ordered_poly.comp (w.fst'.prod packet)))

attribute [local irreducible] lookup in
theorem residual_poly (fuel : Nat) : ComputableInPolyTime (residual fuel) X N := by
  induction fuel with
  | zero => exact lookup_poly.comp ((fst D C).fst'.prod ((listReverse R).comp (fst D C).snd'))
  | succ fuel ih =>
    let p := fst D C
    let f := snd D C
    let head := (headD (encA := R) (encL := encList R) ([] : Row)).comp f
    let tail := listDropWithInput f (const 1)
    have current := lookup_poly.comp (p.fst'.prod ((listReverse R).comp p.snd'))
    have left := ih.comp (p.prod tail)
    have right := ih.comp ((p.fst'.prod (cons' head p.snd')).prod tail)
    have diff := binary_sub' left right
    have result := ((listIsEmpty' R).comp f).ite current ((beq current (const 0)).ite (const 0) diff)
    exact result.of_enc_eq (fun ⟨_,todo⟩ => by cases todo <;> rfl)

attribute [local irreducible] keys residual in
theorem accepts_poly (cap : Nat) : ComputableInPolyTime (accepts cap) (encPair W (encPair R C)) B := by
  let ctx := encPair W (encPair R C)
  let p := fst W (encPair R C)
  let rows := snd W (encPair R C)
  let item := fst ctx C
  let packet := snd ctx C
  have named := contains p.fst' rows.fst'
  have candidates := (keys_poly cap).comp rows.snd'
  have initial := cons' item.snd'.fst' (const ([] : CNF Nat))
  have run := (residual_poly cap).comp ((item.fst'.prod initial).prod packet)
  have check := anyWithInput (test := fun (p : Store × (Row × CNF Nat)) g =>
    residual cap ((p.1,[p.2.1]),g) == 0) candidates (beq run (const 0))
  exact bool_and' named check

attribute [local irreducible] accepts in
theorem tick_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Store × ThreeDenial.SafeSweep.State) × Row =>
      ThreeDenial.SafeSweep.tick (guard cap p.1.1) p.1.2 p.2) (encPair (encPair W S) R) S := by
  let ctx := fst (encPair W S) R
  let c := snd (encPair W S) R
  let before := ctx.snd'.fst'
  let rest := listDropWithInput ctx.snd'.snd' (const 1)
  have can := (accepts_poly cap).comp (ctx.fst'.prod (c.prod (listAppend' before rest)))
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

attribute [local irreducible] ThreeDenial.SafeSweep.tick ThreeDenial.SafeSweep.run guard in
theorem sweep_poly (cap : Nat) : ComputableInPolyTime (fun p : Store × CNF Nat =>
    ThreeDenial.SafeSweep.run (guard cap p.1) [] p.2) (encPair W C) C := by
  let input := encPair W C
  let state := encPair input S
  let ctx := fst state R
  have update : ComputableInPolyTime (fun p : ((Store × CNF Nat) × ThreeDenial.SafeSweep.State) × Row =>
      ThreeDenial.SafeSweep.tick (guard cap p.1.1.1) p.1.2 p.2) (encPair state R) S :=
    (tick_poly cap).comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd state R))
  have program : ComputableInPolyTime (fun p : Store × CNF Nat =>
      p.2.foldl (ThreeDenial.SafeSweep.tick (guard cap p.1)) ([],p.2)) input S := by
    refine foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := S)
      (list := Prod.snd) (step := fun p : Store × CNF Nat => ThreeDenial.SafeSweep.tick (guard cap p.1))
      (growth := fun p => 4 * (input p).length + 2) ((const ([] : CNF Nat)).prod (snd W C))
      ⟨snd W C,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 4).mul PolyBounded.self).add (.const 2),?_⟩
    intro p kept c used
    have size : (R c).length ≤ (input p).length :=
      (length_le_encList_of_mem R used).trans (length_le_encPair_right W C p)
    exact (tick_growth (guard cap p.1) kept c).trans (by omega)
  exact (((listReverse R).comp (fst C C)).comp program).of_enc_eq (fun p => by
    simp [Function.comp_apply,ThreeDenial.SafeSweep.fold_replays]
    rfl)

attribute [local irreducible] buildCore ThreeDenial.SafeSweep.run guard in
theorem contract_poly (cap : Nat) : ComputableInPolyTime (contract cap) Q Q :=
  (fst G C).prod ((sweep_poly cap).comp ((buildCore_poly (cap+1)).prod (snd G C)))

attribute [local irreducible] contract Feedback.close FourDenial.prepare in
theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  (contract_poly 5).comp (Feedback.close_poly.comp FourDenial.prepare_poly)

attribute [local irreducible] prepare DenialAntichain.attempt FourDenial.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have route : ComputableInPolyTime (fun q : Query => DenialAntichain.attempt (prepare q)) Q O :=
    DenialAntichain.attempt_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) route FourDenial.solve_poly answer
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

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass
