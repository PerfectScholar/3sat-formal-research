import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredPhase

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev O := encOption B
private abbrev P := encPair C N

theorem narrow_poly : ComputableInPolyTime narrow C B := computableInPolyTime_all_length_le 2

private theorem restricted_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.restrict p.2 b) P C :=
  TwoTerminal.restrict_poly.comp ((fst C N).prod ((snd C N).prod (const (encOut := B) b)))

theorem bothNarrow_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => bothNarrow p.1 p.2) P B :=
  bool_and' (narrow_poly.comp (restricted_poly false)) (narrow_poly.comp (restricted_poly true))

theorem options_poly : ComputableInPolyTime options C R := by
  let row := snd C R
  have len := (length_list L).comp row
  have test : ComputableInPolyTime (fun p : CNF Nat × Row => Decidable.decide (2 < p.2.length))
      (encPair C R) B := (bool_not.comp (unary_le' len (const 2))).of_enc_eq (fun p => by
        by_cases h : p.2.length ≤ 2
        · simp [h,Nat.not_lt_of_ge h]
        · simp [h,Nat.lt_of_not_ge h])
  exact optionGetDWithInput (findWithInput id' test) (const [])

theorem pivot_poly : ComputableInPolyTime pivot C (encOption L) :=
  findWithInput options_poly (bothNarrow_poly.comp ((fst C L).prod (snd C L).fst'))

theorem branch_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => branch p.1 p.2) P B :=
  bool_or' (TwoSAT.computableInPolyTime_solve.comp (restricted_poly false))
    (TwoSAT.computableInPolyTime_solve.comp (restricted_poly true))

attribute [local irreducible] pivot branch TwoTerminal.finishBinary in
theorem leaf_poly : ComputableInPolyTime leaf C O := by
  have split : ComputableInPolyTime (fun f : CNF Nat => (pivot f).map (fun l => branch f l.1)) C O :=
    optionMapWithInput (f := fun (f : CNF Nat) (l : Lit) => branch f l.1)
    pivot_poly (branch_poly.comp ((fst C L).prod (snd C L).fst'))
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) TwoTerminal.finishBinary_poly
    split ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by
      cases h : TwoTerminal.finishBinary f <;> simp [leaf,h])

private abbrev D := encPair C C

theorem scopes_poly : ComputableInPolyTime scopes C (encList D) :=
  Component.discover_poly.comp (id'.prod (const (encOut := C) ([] : CNF Nat)))

theorem scan_poly : ComputableInPolyTime scan C (encList O) :=
  (map (leaf_poly.comp (fst C C))).comp scopes_poly

theorem combine_poly : ComputableInPolyTime combine (encList O) O := by
  let W := encList O
  have no := contains (id' (encIn := W)) (const (encOut := O) (some false))
  have yes := allWithInput (test := fun (_ : List (Option Bool)) t => t == some true)
    (id' (encIn := W)) (beq (snd W O) (const (encOut := O) (some true)))
  exact (no.ite (const (some false)) (yes.ite (const (some true)) (const none))).of_enc_eq (fun _ => rfl)

theorem evalPhase_poly : ComputableInPolyTime evalPhase C O :=
  (contains (id' (encIn := C)) (const (encOut := R) ([] : Row))).ite
    (const (some false)) (combine_poly.comp scan_poly)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase
