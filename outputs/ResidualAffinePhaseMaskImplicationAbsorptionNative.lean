import ResidualAffinePhaseMaskImplicationCriterion
import ResidualAffinePhaseMaskPairClosureNative
import ResidualScopeGuardImplicationTableNative
import ResidualPhaseBinaryAffineNative
import ResidualAffineWidthTwoNative
import ResidualAffineHornRecovered

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open CanonicalResidual.PinSummary.ExteriorScope
open SharedXORFactors

set_option maxHeartbeats 550000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := encPair L L
private abbrev M := encOption E
private abbrev W := encPair R M
private abbrev A := encPair O D
private abbrev P := encPair O R
private abbrev S := encPair O C
private abbrev Z := encOption B

theorem frame_poly : ComputableInPolyTime frame Q C := by
  have original := CanonicalResidual.ProjectionWidth.BinaryAffine.binaryCore_poly.comp (snd G C)
  have implied := Cofactor.AffineHorn.asCNF_poly.comp (AffineWidthTwo.consequences_poly.comp (fst G C))
  exact listAppend' original implied

private theorem negate_poly : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem link_poly : ComputableInPolyTime
    (fun p : Literal Nat × Literal Nat => AffineUnion.link (p.1.negate,p.2)) D E := by
  let l := fst L L
  let r := snd L L
  have names := cons' l.fst' (cons' r.fst' (const ([] : List Nat)))
  have sign := beq l.snd' r.snd'
  exact (encAffineEquation_mk_polyTime N names sign).of_enc_eq (fun ⟨⟨_,b⟩,⟨_,d⟩⟩ => by
    cases b <;> cases d <;> rfl)

attribute [local irreducible] GuardImplicationTable.precedes in
theorem markTwo_poly : ComputableInPolyTime (fun p : Oracle × (Literal Nat × Literal Nat) =>
    markTwo p.1 p.2.1 p.2.2) A M := by
  let o := fst O D
  let l := (snd O D).fst'
  let r := (snd O D).snd'
  have forceL := GuardImplicationTable.precedes_poly.comp (o.prod ((negate_poly.comp l).prod l))
  have forceR := GuardImplicationTable.precedes_poly.comp (o.prod ((negate_poly.comp r).prod r))
  have excludes := GuardImplicationTable.precedes_poly.comp (o.prod (r.prod (negate_poly.comp l)))
  have pin := (optionSome E).comp AffineClauseLearning.pin_poly
  have linked := (optionSome E).comp (link_poly.comp (snd O D))
  exact forceL.ite (pin.comp l) (forceR.ite (pin.comp r) (excludes.ite linked (const none)))

attribute [local irreducible] markTwo in
theorem mark_poly : ComputableInPolyTime (fun p : Oracle × Row => mark p.1 p.2) P M := by
  let o := fst O R
  let row := snd O R
  let len := (length_list L).comp row
  let head := headD (encA := L) (encL := R) (0,false)
  have l := head.comp row
  have r := head.comp ((listTail L).comp row)
  have single := (optionSome E).comp (AffineClauseLearning.pin_poly.comp l)
  have pair : ComputableInPolyTime
      (fun (p : Oracle × Row) => markTwo p.1 (p.2.headD (0,false)) (p.2.tail.headD (0,false))) P M :=
    markTwo_poly.comp (o.prod (l.prod r))
  have test (n : Nat) := unary_lt' len (const n)
  have program := (test 1).ite (const (some (⟨[],true⟩ : Eqn)))
    ((test 2).ite single ((test 3).ite pair (const none)))
  exact program.of_enc_eq (fun ⟨o,rs⟩ => by rcases rs with _ | ⟨l,_ | ⟨r,_ | ⟨s,tail⟩⟩⟩ <;> rfl)

attribute [local irreducible] mark in
theorem tag_poly : ComputableInPolyTime tag S (encList W) := by
  let input := encPair S R
  let r := snd S R
  have markInput : ComputableInPolyTime (fun (p : (Oracle × CNF Nat) × Row) => (p.1.1,p.2)) input P :=
    ((fst S R).fst').prod r
  have tagged : ComputableInPolyTime (fun (p : (Oracle × CNF Nat) × Row) => (p.2,mark p.1.1 p.2)) input W :=
    r.prod (mark_poly.comp markInput)
  exact mapWithInput (f := fun (p : Oracle × CNF Nat) r => (r,mark p.1 r)) (snd O C) tagged

theorem convert_poly : ComputableInPolyTime convert S Q :=
  (RankOneClosure.extracted_poly.prod RankOneClosure.pending_poly).comp tag_poly

/-- Membership in the class of affine formulas presented as 2-CNF. -/
def recognizesAffine2CNF (f : CNF Nat) : Bool :=
  (convert (GuardImplicationTable.build f,f)).2.isEmpty

theorem recognizesAffine2CNF_exact (f : CNF Nat) : recognizesAffine2CNF f = true ↔
    (∀ r ∈ f, r.length ≤ 2) ∧ AffineModels f := by
  rw [recognizesAffine2CNF,List.isEmpty_iff]
  constructor
  · intro empty
    have width : ∀ r ∈ f, r.length ≤ 2 := by
      intro r hr
      rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨j,rest⟩⟩⟩
      · exact Nat.zero_le _
      · exact Nat.le_succ 1
      · exact le_rfl
      · have retained := (convert_clause (o := GuardImplicationTable.build f) (f := f)).mpr ⟨hr,rfl⟩
        rw [empty] at retained
        exact (List.not_mem_nil retained).elim
    exact ⟨width,(affine_iff_absorbed width).mpr empty⟩
  · exact fun ⟨width,affine⟩ => all_absorbed_of_affine width affine

attribute [local irreducible] GuardImplicationTable.build convert in
theorem recognizesAffine2CNF_poly : ComputableInPolyTime recognizesAffine2CNF C B := by
  have packed : ComputableInPolyTime (fun f : CNF Nat => (GuardImplicationTable.build f,f)) C S :=
    GuardImplicationTable.build_poly.prod id'
  exact ((listIsEmpty' R).comp (snd G C)).comp (convert_poly.comp packed)

attribute [local irreducible] convert frame GuardImplicationTable.build in
theorem compress_poly : ComputableInPolyTime compress Q Q := by
  have table : ComputableInPolyTime (fun q : Query => GuardImplicationTable.build (frame q)) Q O :=
    GuardImplicationTable.build_poly.comp frame_poly
  have body : ComputableInPolyTime (fun q : Query => convert (GuardImplicationTable.build (frame q),q.2)) Q Q :=
    convert_poly.comp (table.prod (snd G C))
  let right := snd G Q
  have pack := (listAppend' right.fst' (fst G Q)).prod right.snd'
  exact pack.comp ((fst G C).prod body)

attribute [local irreducible] compress PairHalf.Saturation.solve in
theorem solve_poly : ComputableInPolyTime solve Q Z := by
  have attempt : ComputableInPolyTime (fun q : Query => PairHalf.Saturation.solve (compress q)) Q Z :=
    PairHalf.Saturation.solve_poly.comp compress_poly
  have decided : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) Z :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b)
    attempt PairHalf.Saturation.solve_poly decided
  exact program.of_enc_eq (fun q => by cases h : PairHalf.Saturation.solve (compress q) <;> simp [solve,h])

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe Z := by
  have program : ComputableInPolyTime (fun p : Probe => solve (compileMixed p)) encProbe Z :=
    solve_poly.comp compileMixed_poly
  exact program.of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption
