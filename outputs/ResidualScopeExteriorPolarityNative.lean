import ResidualScopeExteriorPolarity
import ResidualPureSweepNative
import ResidualScopeExteriorBranchNative

/-! Signed occurrence recognition, trimming and every completed fiber are charged. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.Polarity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] bipolar trim fiber TwoSAT.solve findBad interior

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C K
private abbrev P := encPair Q K
private abbrev O := encOption K

private theorem occurs_poly : ComputableInPolyTime
    (fun p : CNF Nat × Literal Nat => PureSweep.occurs p.1 p.2) (encPair C L) B := by
  let input := encPair C L
  have read := (snd input R).prod (fst input R).snd'
  exact anyWithInput (fst C L) (PureSweep.contains_poly.comp read)

theorem bipolar_poly : ComputableInPolyTime (fun q : Query => bipolar q.1 q.2) Q K := by
  let ctx := fst Q N
  let name := snd Q N
  let inside := contains ctx.snd' name
  let pos := occurs_poly.comp (ctx.fst'.prod (name.prod (const (encOut := B) true)))
  let neg := occurs_poly.comp (ctx.fst'.prod (name.prod (const (encOut := B) false)))
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C K)
  have machine := filterWithInput (test := fun (q : Query) v =>
    !q.2.contains v && (PureSweep.occurs q.1 (v,false) && PureSweep.occurs q.1 (v,true)))
    names (bool_and' (bool_not.comp inside) (bool_and' neg pos))
  exact machine.of_enc_eq (fun q => by simp only [bipolar,Function.comp_apply])

private theorem trimRow_poly : ComputableInPolyTime
    (fun p : Prepared × Clause Nat => p.2.filter (fun l => p.1.1.2.contains l.1 || p.1.2.contains l.1))
    (encPair P R) R := by
  let ctx := (fst (encPair P R) L).fst'
  let v := (snd (encPair P R) L).fst'
  exact filterWithInput (snd P R) (bool_or' (contains ctx.fst'.snd' v) (contains ctx.snd' v))

theorem trim_poly : ComputableInPolyTime (fun p : Prepared => trim p.1.1 p.1.2 p.2) P C := by
  have machine := mapWithInput (f := fun (p : Prepared) (r : Clause Nat) =>
    r.filter (fun l => p.1.2.contains l.1 || p.2.contains l.1)) (fst Q K).fst' trimRow_poly
  exact machine.of_enc_eq (fun p => by simp only [trim]; rfl)

set_option maxHeartbeats 650000 in
theorem prepare_poly : ComputableInPolyTime prepare Q P := by
  have prep : ComputableInPolyTime (fun q : Query => (q,bipolar q.1 q.2)) Q P := id'.prod bipolar_poly
  have result : ComputableInPolyTime
      (fun p : Prepared => ((trim p.1.1 p.1.2 p.2,p.1.2),p.2)) P P :=
    (trim_poly.prod (fst Q K).snd').prod (snd Q K)
  exact (result.comp prep).of_enc_eq (fun q => by simp only [Function.comp_apply,prepare])

private abbrev KR := encPair K R

private theorem inner_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => inner p.1 p.2) KR R :=
  filterWithInput (snd K R) (contains (fst KR L).fst' (snd KR L).fst')

private theorem outer_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => outer p.1 p.2) KR R :=
  filterWithInput (snd K R) (bool_not.comp (contains (fst KR L).fst' (snd KR L).fst'))

private theorem outerEval_poly : ComputableInPolyTime
    (fun p : Prepared × Clause Nat => (outer p.1.1.2 p.2).eval p.1.2.contains) (encPair P R) B := by
  let ctx := fst P R
  let input := encPair P R
  let row := outer_poly.comp (ctx.fst'.snd'.prod (snd P R))
  let assign := contains (fst input N).fst'.snd' (snd input N)
  exact Clause.computableInPolyTime_eval (encV := N)
    (σ := fun (p : Prepared × Clause Nat) => p.1.2.contains) row assign

theorem fiber_poly : ComputableInPolyTime
    (fun p : Prepared => fiber p.1.1 p.1.2 p.2.contains) P C := by
  have retained : ComputableInPolyTime
      (fun p : Prepared => p.1.1.filter (fun r => !((outer p.1.2 r).eval p.2.contains))) P C :=
    filterWithInput (fst Q K).fst' (bool_not.comp outerEval_poly)
  let ctx := encPair K C
  have narrow : ComputableInPolyTime
      (fun p : List Nat × CNF Nat => p.2.map (inner p.1)) ctx C :=
    mapWithInput (snd K C) (inner_poly.comp ((fst ctx R).fst'.prod (snd ctx R)))
  exact (narrow.comp ((fst Q K).snd'.prod retained)).of_enc_eq
    (fun p => by simp only [Function.comp_apply,fiber])

theorem binaryInside_poly : ComputableInPolyTime (fun q : Query => binaryInside q.1 q.2) Q B := by
  let row := inner_poly.comp ((fst Q R).snd'.prod (snd Q R))
  exact allWithInput (fst C K) (unary_le' ((length_list L).comp row) (const 2))

private abbrev UP := encPair U P

theorem findBad_poly : ComputableInPolyTime (fun q : Nat × Prepared => findBad q.1 q.2) UP O := by
  let options := interior_poly.comp ((fst U P).prod (snd U P).snd')
  let inputs := (fst UP K).snd'.fst'.prod (snd UP K)
  have test : ComputableInPolyTime
      (fun q : (Nat × Prepared) × List Nat => !TwoSAT.solve (fiber q.1.2.1.1 q.1.2.1.2 q.2.contains))
      (encPair UP K) B := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (fiber_poly.comp inputs))
  have machine := findWithInput (test := fun (q : Nat × Prepared) a =>
    !TwoSAT.solve (fiber q.2.1.1 q.2.1.2 a.contains)) options test
  exact machine.of_enc_eq (fun q => by simp only [findBad,Function.comp_apply])

theorem enough_poly : ComputableInPolyTime (fun p : Nat × List Nat => enough p.1 p.2) (encPair U K) B := by
  let size := (length_list N).comp (snd U K)
  exact binary_le' (binary_two_pow.comp size) (unary_to_binary.comp (fst U K))

theorem checkPrepared_poly :
    ComputableInPolyTime (fun p : Nat × Prepared => checkPrepared p.1 p.2) UP (encOption B) := by
  let cap := enough_poly.comp ((fst U P).prod (snd U P).snd')
  let shape := binaryInside_poly.comp (snd U P).fst'
  have result : ComputableInPolyTime (fun p : Nat × Prepared => some (findBad p.1 p.2).isNone)
      UP (encOption B) := by
    have machine := optionElimWithInput (body := fun (_ : Nat × Prepared) (_ : List Nat) => some false)
      findBad_poly (const (encOut := encOption B) (some true)) (const (some false))
    exact machine.of_enc_eq (fun p => by cases findBad p.1 p.2 <;> rfl)
  exact (bool_and' cap shape).ite result (const none)

set_option maxHeartbeats 650000 in
theorem check_poly : ComputableInPolyTime (fun p : Nat × Query => check p.1 p.2)
    (encPair U Q) (encOption B) := by
  have input : ComputableInPolyTime (fun p : Nat × Query => (p.1,prepare p.2)) (encPair U Q) UP :=
    (fst U Q).prod (prepare_poly.comp (snd U Q))
  exact (checkPrepared_poly.comp input).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 650000 in
theorem check_fixed_poly (c : Nat) : ComputableInPolyTime (check (2^c)) Q (encOption B) := by
  have pair : ComputableInPolyTime (fun q : Query => (2^c,q)) Q (encPair U Q) :=
    (const (encOut := U) (2^c)).prod id'
  exact (check_poly.comp pair).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PinSummary.ExteriorScope.Polarity
