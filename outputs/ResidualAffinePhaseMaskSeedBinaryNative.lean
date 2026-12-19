import ResidualAffinePhaseMaskSeedBinary
import ResidualAffinePhaseMaskSeparatorNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open TwoTerminal (Names)
open SameScopeTrim (value value_poly)
open SignedAffineStamps (Stamp Stamps analyze)
open scoped Cslib.Complexity.XORSAT.Dense

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev Q := encQuery
private abbrev O := encOption B
private abbrev F := encOption C
private abbrev S := encPair N XORSAT.Dense.encRow
private abbrev SS := encList S
private abbrev D := encPair K SS
private abbrev U := encPair K W
private abbrev J := encPair G U

private theorem vars_poly : ComputableInPolyTime (fun e : Eqn => e.vars) E K := by fun_prop

private theorem rhs_poly : ComputableInPolyTime (fun e : Eqn => e.rhs) E B := by fun_prop

theorem check_poly : ComputableInPolyTime (fun (p : Equations × (Names × List Bool)) =>
    check p.1 (value p.2.1 p.2.2)) J B := by
  let row := snd J E
  let p := fst J E
  let i := encPair J E
  let v := snd i N
  have get := value_poly.comp ((fst i N).fst'.snd'.prod v)
  have values := mapToBitsWithInput (f := fun (p : (Equations × (Names × List Bool)) × Eqn) v =>
    value p.1.2.1 p.1.2.2 v) (vars_poly.comp row) get
  have parity := XORSAT.computableInPolyTime_sum.comp values
  exact allWithInput (test := fun p e => (e.vars.map (value p.2.1 p.2.2)).sum == e.rhs)
    (fst G U) (beq parity (rhs_poly.comp row))

theorem forbid_poly : ComputableInPolyTime (fun p : Names × List Bool => forbid p.1 p.2) U R := by
  let v := snd U N
  have bit : ComputableInPolyTime (fun p : (Names × List Bool) × Nat => !(value p.1.1 p.1.2 p.2))
      (encPair U N) B := bool_not.comp value_poly
  exact mapWithInput (encIn := U) (encA := N)
    (f := fun (p : Names × List Bool) v => (v,!(value p.1 p.2 v))) (fst K W) (v.prod bit)

theorem patterns_poly : ComputableInPolyTime
    (fun p : Equations × Names => patterns p.1 p.2) (encPair G K) Ws := by
  let p := fst (encPair G K) W
  let w := snd (encPair G K) W
  have check := check_poly.comp (p.fst'.prod (p.snd'.prod w))
  exact filterWithInput (encIn := encPair G K) (encA := W)
    (test := fun (p : Equations × Names) w => SeedBinary.check p.1 (value p.2 w))
    ((ClosedComponentSqueeze.assignments_poly 2).comp (snd G K)) check

attribute [local irreducible] XORSAT.solve patterns forbid in
theorem encode_poly : ComputableInPolyTime encode G F := by
  let ns := AffineRows.labels_poly
  let width := unary_le' ((length_list N).comp ns) (const 2)
  have words := patterns_poly.comp ((id' (encIn := G)).prod ns)
  have cnf := mapWithInput (f := fun g w => forbid (XORSAT.labels g) w) words
    (forbid_poly.comp ((ns.comp (fst G W)).prod (snd G W)))
  have limited := width.ite ((optionSome C).comp cnf) (const none)
  exact ((bool_not.comp XORSAT.computableInPolyTime_solve).ite (const (some [])) limited).of_enc_eq
    (fun g => by unfold encode; simp only [Function.comp_apply,decide_eq_true_eq])

theorem extend_poly : ComputableInPolyTime extend Q G := by
  let v := id' (encIn := N)
  have row : ComputableInPolyTime visible N E :=
    encAffineEquation_mk_polyTime N (cons' v (cons' v (const []))) (const false)
  have vars := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact listAppend' (fst G C) ((map row).comp vars)

theorem read_poly : ComputableInPolyTime (fun p : Catalog × Literal Nat => read p.1 p.2) (encPair D L) E := by
  let input := encPair D L
  let d := fst D L
  let l := snd D L
  let names := (fst input S).fst'.fst'
  let literal := (fst input S).snd'
  let hit := snd input S
  have found := findWithInput (test := fun p e => e.1 == p.2.1) d.snd'
    (beq hit.fst' literal.fst')
  have coeffs : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.coeffs) XORSAT.Dense.encRow encBits := by
    fun_prop
  have constant : ComputableInPolyTime (fun r : XORSAT.Dense.Row => r.rhs) XORSAT.Dense.encRow B := by
    fun_prop
  have support := Readout.support_poly.comp (names.prod (coeffs.comp hit.snd'))
  have no := encAffineEquation_mk_polyTime N (cons' l.fst' (const [])) (bool_not.comp l.snd')
  have yes := encAffineEquation_mk_polyTime N support
    (bool_xor.comp ((constant.comp hit.snd').prod (bool_not.comp literal.snd')))
  exact (optionElimWithInput (body := fun p e =>
      ⟨Readout.support p.1.1 e.2.coeffs,e.2.rhs + !p.2.2⟩) found no yes).of_enc_eq
    (fun p => by unfold read; cases p.1.2.find? (fun e => e.1 == p.2.1) <;> rfl)

theorem gather_poly : ComputableInPolyTime gather (encList F) F := by
  let entry := snd (encList F) F
  have all := allWithInput (test := fun (_ : List (Option (CNF Nat))) f => f.isSome) id' (optionIsSome entry)
  have output := (flatten R).comp (map (optionGetDWithInput (id' (encIn := F)) (const [])))
  exact all.ite ((optionSome C).comp output) (const none)

attribute [local irreducible] read encode gather in
theorem translate_poly : ComputableInPolyTime (fun p : CNF Nat × Catalog => translate p.1 p.2) (encPair C D) F := by
  let query := encPair C D
  let c := encPair D R
  have denial := mapWithInput (encIn := c) (encA := L)
    (f := fun (p : Catalog × Row) l => read p.1 l) (snd D R)
    (read_poly.comp ((fst c L).fst'.prod (snd c L)))
  have blocks := mapWithInput (encIn := query) (encA := R)
    (f := fun (p : CNF Nat × Catalog) r => encode (r.map (read p.2))) (fst C D)
    (encode_poly.comp (denial.comp ((fst query R).snd'.prod (snd query R))))
  exact gather_poly.comp blocks

attribute [local irreducible] analyze extend translate in
theorem compile_poly : ComputableInPolyTime compile Q F := by
  let A := encPair B SS
  let T := encPair C (encPair K A)
  have evidence := SignedAffineStamps.analyze_poly.comp extend_poly
  have prepare := (snd G C).prod ((AffineRows.labels_poly.comp extend_poly).prod evidence)
  have status := (snd C (encPair K A)).snd'.fst'
  have args := (fst C (encPair K A)).prod
    ((snd C (encPair K A)).fst'.prod (snd C (encPair K A)).snd'.snd')
  have step : ComputableInPolyTime
      (fun (p : CNF Nat × (Names × (Bool × Stamps))) =>
        if p.2.2.1 then translate p.1 (p.2.1,p.2.2.2) else some [[]]) T F :=
    status.ite (translate_poly.comp args) (const (some [[]]))
  exact step.comp prepare

theorem solve_poly : ComputableInPolyTime solve Q O := by
  have answer := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp (snd Q C))
  exact (optionElimWithInput (body := fun (_ : Query) f => some (TwoSAT.solve f))
    compile_poly (Separator.solve_poly 2) answer).of_enc_eq
    (fun q => by unfold solve; cases compile q <;> rfl)

theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have found := beq tryMask_poly (const (some true))
  have unit := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact found.ite ((cons' unit q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SeedBinary
