import ResidualLinearPacketSyndromeWedgeContraction

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Contraction (Entry Table)
open PairBatch.SignSplit.Graph (Hit MenuModel menuModel_exact)

set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Pn := encPair E B
private abbrev O := encOption B
private abbrev Ns := encList N
private abbrev W := encPair N E
private abbrev Ws := encList W
private abbrev Q := encPair encBoard Ws
private abbrev I := encPair N B
private abbrev T := encList (encPair N I)
private abbrev R := encPair I (encPair I I)
private abbrev Rs := encList R
private abbrev M := encPair Pn Pn

theorem names_poly : ComputableInPolyTime names Q Ns := by
  let e := (fst E B)
  let edge := cons' e.fst' (cons' e.snd' (const ([] : List Nat)))
  let w := snd N E
  let wedge : ComputableInPolyTime wedgeNames W Ns :=
    cons' (fst N E) (cons' w.fst' (cons' w.snd' (const [])))
  let pins := (CanonicalResidual.NAE.listFlatMap_poly edge).comp (fst encBoard Ws)
  let rows := (CanonicalResidual.NAE.listFlatMap_poly wedge).comp (snd encBoard Ws)
  exact listAppend' pins rows

theorem signature_poly :
    ComputableInPolyTime (fun p : Table × Wedge => signature p.1 p.2) (encPair T W) R := by
  let t := fst T W
  let w := snd T W
  let a := Contraction.lookup_poly.comp (t.prod w.fst')
  let b := Contraction.lookup_poly.comp (t.prod w.snd'.fst')
  let c := Contraction.lookup_poly.comp (t.prod w.snd'.snd')
  exact a.prod (b.prod c)

theorem signatures_poly : ComputableInPolyTime signatures Q Rs := by
  let env := encPair T Ws
  have reuse : ComputableInPolyTime (fun p : Table × List Wedge => p.2.map (signature p.1))
      env Rs :=
    mapWithInput (f := fun (p : Table × List Wedge) w => signature p.1 w)
      (snd T Ws) (signature_poly.comp ((fst env W).fst'.prod (snd env W)))
  let tableFor := Contraction.table_poly.comp (names_poly.prod (fst encBoard Ws))
  exact reuse.comp (tableFor.prod (snd encBoard Ws))

private theorem need_poly : ComputableInPolyTime (fun p : Entry × Entry => need p.1 p.2)
    (encPair I I) encBoard := by
  let a := fst I I
  let b := snd I I
  let x := bool_xor.comp ((const (encOut := B) true).prod a.snd')
  let sign := bool_xor.comp (x.prod b.snd')
  exact cons' ((a.fst'.prod b.fst').prod sign) (const [])

theorem collapse_poly : ComputableInPolyTime collapse R (encOption encBoard) := by
  let x := fst I (encPair I I)
  let y := (snd I (encPair I I)).fst'
  let z := (snd I (encPair I I)).snd'
  let left := beq x.fst' y.fst'
  let right := beq x.fst' z.fst'
  let tails := beq y.fst' z.fst'
  let unequalLeft := bool_xor.comp (x.snd'.prod y.snd')
  let unequalRight := bool_xor.comp (x.snd'.prod z.snd')
  let unequalTails := bool_xor.comp (y.snd'.prod z.snd')
  let first := need_poly.comp (x.prod y)
  let last := need_poly.comp (x.prod z)
  let trivial := const (encIn := R) (encOut := encBoard) []
  let emit := optionSome encBoard
  exact left.ite (emit.comp (unequalLeft.ite trivial last))
    (right.ite (emit.comp (unequalRight.ite trivial first))
      (tails.ite (emit.comp (unequalTails.ite trivial first)) (const none)))

theorem forced_poly : ComputableInPolyTime forced Rs encBoard :=
  CanonicalResidual.NAE.listFlatMap_poly (optionGetDWithInput collapse_poly (const []))

theorem openRows_poly : ComputableInPolyTime openRows Rs Rs := by
  let x := fst I (encPair I I)
  let y := (snd I (encPair I I)).fst'
  let z := (snd I (encPair I I)).snd'
  have collides : ComputableInPolyTime collision R B :=
    bool_or' (bool_or' (beq x.fst' y.fst') (beq x.fst' z.fst')) (beq y.fst' z.fst')
  have test : ComputableInPolyTime (fun r : Row => (collapse r).isNone) R B :=
    (bool_not.comp collides).of_enc_eq (fun r => by
      simp only [Function.comp_apply,← collapse_detects,Option.not_isSome])
  exact filterWithInput (test := fun (_ : List Row) r => (collapse r).isNone)
    id' (test.comp (snd Rs R))

theorem finish_poly : ComputableInPolyTime finish Rs O := by
  let affirmed := check_poly.comp forced_poly
  have empty : ComputableInPolyTime (fun rs => (openRows rs).isEmpty) Rs B :=
    (beq ((length_list R).comp openRows_poly) (const (encOut := encUnary) 0)).of_enc_eq
      (fun rs => by
        have same : (((openRows rs).length == 0)) = (openRows rs).isEmpty :=
          Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,List.isEmpty_iff_length_eq_zero])
        exact congrArg B same.symm)
  exact affirmed.ite (empty.ite (const (some true)) (const none)) (const (some false))

theorem attempt_poly : ComputableInPolyTime attempt Q O :=
  (check_poly.comp (fst encBoard Ws)).ite (finish_poly.comp signatures_poly) (const (some false))

def fromMenu (m : Menu) : Wedge := (m.1.1.1,m.1.1.2,m.2.1.2)

theorem fromMenu_poly : ComputableInPolyTime fromMenu M W := by
  let a := fst Pn Pn
  let b := snd Pn Pn
  exact a.fst'.fst'.prod (a.fst'.snd'.prod b.fst'.snd')

def attemptCNF (arg : CNF Nat × Board) : Option Bool :=
  attempt (arg.2,(menusFor arg.1).map fromMenu)

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF (encPair encCNF encBoard) O := by
  unfold attemptCNF
  let rows := (map fromMenu_poly).comp (menusFor_poly.comp (fst encCNF encBoard))
  exact attempt_poly.comp ((snd encCNF encBoard).prod rows)

theorem cnf_models (f : CNF Nat) (p : Potential) :
    (∀ w ∈ (menusFor f).map fromMenu, wedgeHolds w p) ↔ MenuModel (menusFor f) p := by
  simp only [List.forall_mem_map,MenuModel]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro used
  obtain ⟨i,j,k,_,_,rfl⟩ := menusFor_positive_wedges f m used
  rfl

attribute [local irreducible] attempt menusFor in
theorem attemptCNF_exact {f : CNF Nat} {pins : Board} {b : Bool} (hit : attemptCNF (f,pins) = some b) :
    b = true ↔ ∃ p : Potential, (∀ e ∈ pins,edgeBit p e.1 = e.2) ∧ MenuModel (menusFor f) p := by
  unfold attemptCNF at hit
  have meaning := attempt_exact (q := (pins,(menusFor f).map fromMenu)) hit
  dsimp only [Models] at meaning
  exact meaning.trans (exists_congr (fun p => and_congr Iff.rfl (cnf_models f p)))

theorem attemptCNF_unconditioned {f : CNF Nat} {b : Bool} (hit : attemptCNF (f,[]) = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  rw [attemptCNF_exact hit]
  simp only [List.not_mem_nil,false_implies,implies_true,true_and,menuModel_exact]
  rw [exists_comm]
  exact ((exists_congr fun bits => (learn_none nd bits).symm).trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction
