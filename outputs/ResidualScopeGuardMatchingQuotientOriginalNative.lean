import ResidualScopeGuardMatchingQuotientOriginal

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev W := encList V
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encList (encPair N N)
private abbrev AS := encList (encPair N L)
private abbrev K := encPair P W
private abbrev O := encOption B
private abbrev U := encPair AS R
private abbrev T := encPair (encPair C C) AS
private abbrev S := encPair (encPair C C) U

private theorem short_poly : ComputableInPolyTime GuardFactor.short R B :=
  unary_le' (length_list L) (const 2)

private theorem modelBit_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => modelBit p.1 p.2)
    (encPair R N) B := by
  simp only [modelBit,List.contains_eq_mem]
  fun_prop

private theorem expandBit_poly : ComputableInPolyTime
    (fun p : (Aliases × Clause Nat) × Nat => expand p.1.1 (modelBit p.1.2) p.2) (encPair U N) B := by
  let p := fst U N
  have found := lookup_poly.comp (p.fst'.prod (snd U N))
  let input := encPair U N
  let literal := snd input L
  have bit := modelBit_poly.comp ((fst input L).fst'.snd'.prod literal.fst')
  have eval := optionElimWithInput (body := fun (p : (Aliases × Clause Nat) × Nat) (l : Lit) => l.eval (modelBit p.1.2))
    found (const true) (beq bit literal.snd')
  exact eval.of_enc_eq (fun p => by cases h : lookup p.1.1 p.2 <;> simp [expand,h])

private theorem useModel_poly : ComputableInPolyTime
    (fun p : (CNF Nat × CNF Nat) × (Aliases × Clause Nat) => useModel p.1.1 p.1.2 p.2.1 p.2.2) S O := by
  let src := fst (encPair C C) U
  let values := snd (encPair C C) U
  let ctx := fst S N
  let v := snd S N
  have getValue : ComputableInPolyTime
      (fun p : ((CNF Nat × CNF Nat) × (Aliases × Clause Nat)) × Nat => modelBit p.1.2.2 p.2)
      (encPair S N) B := modelBit_poly.comp ((values.snd'.comp ctx).prod v)
  have validates := CNF.computableInPolyTime_eval
    (σ := fun (p : (CNF Nat × CNF Nat) × (Aliases × Clause Nat)) v => modelBit p.2.2 v) src.snd' getValue
  have names := (CNF.computableInPolyTime_distinctVars N).comp src.fst'
  have keep := expandBit_poly.comp ((values.comp ctx).prod v)
  have picked := filterWithInput (test := fun (p : (CNF Nat × CNF Nat) × (Aliases × Clause Nat)) v =>
    expand p.2.1 (modelBit p.2.2) v) names keep
  exact validates.ite (GuardAnchorPolarity.solve_poly.comp (src.fst'.prod picked)) (const none)

private theorem runQuotient_poly : ComputableInPolyTime
    (fun p : (CNF Nat × CNF Nat) × Aliases => runQuotient p.1.1 p.1.2 p.2) T O := by
  let source := fst (encPair C C) AS
  have binary := (allWithInput (test := fun (_ : CNF Nat) r => GuardFactor.short r)
    (id' (encIn := C)) (short_poly.comp (snd C R))).comp source.snd'
  have model := TwoSAT.computableInPolyTime_chosenLiterals.comp source.snd'
  exact binary.ite (useModel_poly.comp (source.prod ((snd (encPair C C) AS).prod model))) (const none)

theorem planFormula_poly : ComputableInPolyTime planFormula C (encOption K) := by
  have prep := GuardAnchorSelector.prepare_poly.comp ((filter short_poly).prod (CNF.computableInPolyTime_distinctVars N))
  have demands := (map (map (fst N B))).comp (filter (bool_not.comp short_poly))
  exact plan_poly.comp (prep.prod demands)

theorem finishOriginal_poly : ComputableInPolyTime (fun p : CNF Nat × Board => finishOriginal p.1 p.2)
    (encPair C K) O := by
  let board := snd C K
  exact runQuotient_poly.comp (((fst C K).prod (compile_poly.comp board)).prod (aliases_poly.comp board.fst'))

theorem decideOriginal_poly : ComputableInPolyTime decideOriginal C O := by
  have run := optionElimWithInput (body := finishOriginal) planFormula_poly (const (encOut := O) none) finishOriginal_poly
  exact run.of_enc_eq (fun f => by cases h : planFormula f <;> simp [decideOriginal,h])

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient
