import ModThreePairMasksContract
import ModThreePairMasksNative
import ResidualColourPaletteBoundaryGateBackboneNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Contract

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Signatures
open CoordinateMasks (activeSupport_poly coordinates coordinateTable_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

private abbrev E := encElem
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev A := GuardImplicationTable.encOracle
private abbrev D := encPair (encOption B) (encPair N B)
private abbrev T := encList (encPair N D)
private abbrev R := encPair E D
private abbrev Rs := encList R
private abbrev J := encPair U T
private abbrev Q := encPair U encSystem

set_option maxHeartbeats 1900000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private theorem range_unary : ComputableInPolyTime List.range U (encList U) :=
  (unary_range' (id' (encIn := U))).of_enc_eq (fun _ => by simp)

private theorem range_binary : ComputableInPolyTime List.range U (encList N) :=
  ((map unary_to_binary).comp range_unary).of_enc_eq (fun _ => by simp)

theorem sum_poly : ComputableInPolyTime (List.sum : List F → F) encWord E := by
  let src := fst (encPair encWord E) E
  let item := snd (encPair encWord E) E
  have add : ComputableInPolyTime (fun p : F × F => p.1 + p.2) (encPair E E) E := .of_finite _
  have loop : ComputableInPolyTime (fun xs : List F => xs.foldl (· + ·) 0) encWord E := by
    refine foldlWithInput_of_bounded_growth (encA := E) (encL := encWord) (encB := E)
      (list := id) (step := fun (_ : List F) a x => a+x) (const 0)
      ⟨id',add.comp (src.snd'.prod item),inferInstance,inferInstance⟩
      (growth := fun _ => 0) ⟨.const 0,?_⟩
    intro xs acc x used
    rfl
  exact loop.of_enc_eq fun xs => by rw [List.sum_eq_foldl]

theorem core_poly : ComputableInPolyTime core encSystem C :=
  flatMapWithInput (f := fun (_ : System) r => rowsFor r) id'
    (rowsFor_poly.comp (snd encSystem encRow))

private theorem terms_poly :
    ComputableInPolyTime (fun p : Backbone.Table × Row => terms p.1 p.2) (encPair T encRow) Rs := by
  let P := encPair E U
  let src := fst (encPair T encRow) P
  let reading := snd (encPair T encRow) P
  let lookup := Backbone.lookup_poly.comp (src.fst'.prod (unary_to_binary.comp reading.snd'))
  exact mapWithInput (f := fun (q : Backbone.Table × Row) p => (p.1,Backbone.lookup (q.1,p.2)))
    (activeSupport_poly.comp (snd T encRow)) (reading.fst'.prod lookup)

private theorem offset_poly : ComputableInPolyTime offset R E := by
  have calculate : ComputableInPolyTime (fun p : F × Option Bool × Bool =>
      p.1 * bit (p.2.1.getD (!p.2.2))) (encPair E (encPair (encOption B) B)) E := .of_finite _
  let d := snd E D
  exact calculate.comp ((fst E D).prod (d.fst'.prod d.snd'.snd'))

private theorem coefficient_poly :
    ComputableInPolyTime (fun q : Nat × Term => coefficient q.1 q.2) (encPair U R) E := by
  let d := snd U R
  let entry := d.snd'
  let index := unary_to_binary.comp (fst U R)
  let sameName := beq entry.snd'.fst' index
  let free := bool_not.comp (optionIsSome entry.fst')
  have signed : ComputableInPolyTime (fun q : F × Bool => if q.2 then q.1 else -q.1)
      (encPair E B) E := .of_finite _
  let run := (bool_and' free sameName).ite (signed.comp (d.fst'.prod entry.snd'.snd')) (const 0)
  refine run.of_enc_eq ?_
  rintro ⟨j,c,b,k,s⟩
  cases b <;> rfl

private theorem columns_poly :
    ComputableInPolyTime (fun p : Nat × List Term =>
      (List.range p.1).map fun j => (p.2.map (coefficient j)).sum) (encPair U Rs) encWord := by
  let input := encPair U Rs
  let job := fst input U
  let index := snd input U
  let one := mapWithInput (f := fun (p : (Nat × List Term) × Nat) z => coefficient p.2 z)
    job.snd' (coefficient_poly.comp ((fst (encPair input U) R).snd'.prod (snd (encPair input U) R)))
  exact mapWithInput (f := fun (p : Nat × List Term) j => (p.2.map (coefficient j)).sum)
    (range_unary.comp (fst U Rs)) ((sum_poly.comp one).of_enc_eq (fun _ => rfl))

theorem collapse_poly :
    ComputableInPolyTime (fun p : (Nat × Backbone.Table) × Row => collapse p.1.1 p.1.2 p.2)
      (encPair J encRow) encRow := by
  let job := fst J encRow
  let row := snd J encRow
  let ps := terms_poly.comp (job.snd'.prod row)
  let cols := columns_poly.comp (job.fst'.prod ps)
  let shift := sum_poly.comp ((map offset_poly).comp ps)
  have sub : ComputableInPolyTime (fun p : F × F => p.1 - p.2) (encPair E E) E := .of_finite _
  exact rowMk_poly.comp (cols.prod (sub.comp ((rowRhs_poly.comp row).prod shift)))

theorem reduce_poly :
    ComputableInPolyTime (fun p : (Nat × System) × GuardImplicationTable.Oracle => reduce p.1.1 p.1.2 p.2)
      (encPair Q A) encSystem := by
  let api := fst Q A
  let names := range_binary.comp api.fst'
  let table := Backbone.entries_poly.comp ((snd Q A).prod names)
  let job := (api.fst'.prod table).prod api.snd'
  let head := fst (encPair J encSystem) encRow
  let row := snd (encPair J encSystem) encRow
  let run := mapWithInput (f := fun (p : (Nat × Backbone.Table) × System) r => collapse p.1.1 p.1.2 r)
    (snd J encSystem) (collapse_poly.comp (head.fst'.prod row))
  exact run.comp job

theorem fallback_poly :
    ComputableInPolyTime (fun p : Nat × System => fallback p.1 p.2) Q O := by
  let api := id'.prod (GuardImplicationTable.build_poly.comp (core_poly.comp (snd U encSystem)))
  let rejected := (snd Q A).fst'
  let residual := PairMasks.verdict_poly.comp reduce_poly
  exact (rejected.ite (const (some false)) residual).comp api

theorem verdict_poly :
    ComputableInPolyTime (fun p : Nat × System => verdict p.1 p.2) Q O := by
  have run := optionElimWithInput (body := fun (p : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U encSystem)) fallback_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [verdict,h])

theorem solve_poly : ComputableInPolyTime solve encInput O := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput encSystem := by fun_prop
  let head := fst encInput encTrace
  let ps := snd encInput encTrace
  let n := width.comp head
  let forms := coordinateTable_poly.comp (n.prod ps)
  let inner := optionElimWithInput (body := fun (q : Input) ps => verdict q.width (coordinates q.width ps))
    prepare_poly (const (some false)) (verdict_poly.comp (n.prod forms))
  have check : ComputableInPolyTime (fun p : Input × Row => p.2.coeffs.length == p.1.width)
      (encPair encInput encRow) B :=
    beq ((length_list E).comp (rowCoeffs_poly.comp (snd encInput encRow))) (width.comp (fst encInput encRow))
  have okay : ComputableInPolyTime checks encInput B :=
    allWithInput (test := fun (q : Input) (r : Row) => r.coeffs.length == q.width) rows check
  exact okay.ite inner (const none)

end CanonicalResidual.ModThreeDense.PairMasks.Contract
