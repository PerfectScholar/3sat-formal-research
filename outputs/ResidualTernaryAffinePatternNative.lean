import ResidualTernaryAffinePatternClosure

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open PhaseJoin.AffineRows (encEqn encSystem)
open PhaseJoin.AffineWidthTwo (supports_poly alternatives_poly)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (choices_poly)

private abbrev N := encNat
private abbrev V := encList N
private abbrev C := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev F := encCNF
private abbrev E := encSystem
private abbrev B := encBool
private abbrev W := encList B
private abbrev T := encPair C C
private abbrev J := encPair E T
private abbrev Q := encPair E F
private abbrev P := encPair Q E
private abbrev O := encOption B

theorem pins_poly : ComputableInPolyTime (fun p : Names × Word => pins p.1 p.2) (encPair V W) E :=
  (map PhaseJoin.AffineClauseLearning.pin_poly).comp (ComputableInPolyTime.zip N B)

theorem pairTest_poly : ComputableInPolyTime (fun p : Equations × (Clause Nat × Clause Nat) => pairTest p.1 p.2.1 p.2.2) J B := by
  let pin := PhaseJoin.AffineClauseLearning.pin
  let pin_poly := PhaseJoin.AffineClauseLearning.pin_poly
  let first := fst J L
  let ctx := fst (encPair J L) L
  let last := snd (encPair J L) L
  let exam := bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (cons' (pin_poly.comp ctx.snd') (cons' (pin_poly.comp last) ctx.fst'.fst')))
  let inner := allWithInput (test := fun (p : (Equations × (Clause Nat × Clause Nat)) × Literal Nat) m =>
    !XORSAT.solve (pin p.2 :: pin m :: p.1.1)) first.snd'.snd' exam
  exact allWithInput (test := fun (p : Equations × (Clause Nat × Clause Nat)) l =>
    p.2.2.all (fun m => !XORSAT.solve (pin l :: pin m :: p.1))) (snd E T).fst' inner

theorem pairs_poly : ComputableInPolyTime pairs F (encList T) := by
  let ctx := fst (encPair F C) C
  let ren := ctx.snd'.prod (snd (encPair F C) C)
  let mapRight := mapWithInput (f := fun (p : Form × Clause Nat) s => (p.2,s)) (fst F C) ren
  exact flatMapWithInput (f := fun (f : Form) r => f.map (r,·)) id' mapRight

theorem covered_poly : ComputableInPolyTime (fun p : Form × Equations => covered p.1 p.2) (encPair F E) B := by
  let table := pairs_poly.comp (fst F E)
  let shaped := (fst (encPair F E) T).snd'.prod (snd (encPair F E) T)
  let checks := anyWithInput (test := fun (p : Form × Equations) (r : Clause Nat × Clause Nat) => pairTest p.2 r.1 r.2)
    table (pairTest_poly.comp shaped)
  exact bool_or' (bool_not.comp (XORSAT.computableInPolyTime_solve.comp (snd F E))) checks

private theorem wordParity_poly : ComputableInPolyTime wordParity W B := by
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  apply foldl_of_bounded_growth (encA := B) (encL := W) (encB := B) (id' (encIn := W)) (const false)
    (show ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2) (encPair B B) B from by fun_prop) (growth := 0)
  intro state word
  cases state <;> cases word <;> decide

theorem inspect_poly : ComputableInPolyTime (fun p : Context × Eqn => inspect p.1 p.2) (encPair Q encEqn) B := by
  let input := encPair Q encEqn
  let names := encAffineEquation_vars_polyTime encNat (snd Q encEqn)
  let bits := choices_poly.comp ((length_list N).comp names)
  let ctx := fst input W
  let w := snd input W
  let rhs := encAffineEquation_rhs_polyTime encNat ctx.snd'
  let g := listAppend' (pins_poly.comp ((names.comp ctx).prod w)) ctx.fst'.fst'
  let hit := covered_poly.comp (ctx.fst'.snd'.prod g)
  exact allWithInput (test := fun (p : Context × Eqn) w =>
    wordParity w == p.2.rhs || covered p.1.2 (pins p.2.vars w ++ p.1.1))
    bits (bool_or' (beq (wordParity_poly.comp w) rhs) hit)

theorem triples_poly : ComputableInPolyTime triples V (encList V) := by
  let left := encPair V N
  let middle := encPair left N
  let data := fst middle N
  let row := cons' data.fst'.snd' (cons' data.snd' (cons' (snd middle N) (const ([] : Names))))
  let last := mapWithInput (f := fun (p : (Names × Nat) × Nat) z => [p.1.2,p.2,z])
    (fst left N).fst' row
  let rest := flatMapWithInput (f := fun (p : Names × Nat) y => p.1.map fun z => [p.2,y,z]) (fst V N) last
  exact flatMapWithInput (f := fun (ns : Names) x => ns.flatMap fun y => ns.map fun z => [x,y,z]) id' rest

theorem catalog_poly : ComputableInPolyTime catalog V E :=
  flatMapWithInput (listAppend' supports_poly triples_poly) (alternatives_poly.comp (snd V V))

theorem seed_poly : ComputableInPolyTime seed F E := by
  let recovered := QuotientParity.recovered_poly.comp (id'.prod (const (encOut := F) ([] : Form)))
  have small : ComputableInPolyTime SignedSaturation.smallRows F F :=
    filter (unary_le' (length_list L) (const 2))
  exact listAppend' (listAppend' ParityCatalog.extract_poly recovered)
    (fromBinary_poly.comp ((CNF.computableInPolyTime_distinctVars N).prod small))

theorem plan_poly : ComputableInPolyTime plan F P :=
  (seed_poly.prod id').prod (catalog_poly.comp (CNF.computableInPolyTime_distinctVars N))

theorem teach_poly : ComputableInPolyTime (fun p : Plan × Equations => teach p.1 p.2) (encPair P E) E := by
  let input := encPair P E
  let context := fst input encEqn
  let previous := context.snd'
  let candidate := snd input encEqn
  let full := listAppend' context.fst'.fst'.fst' previous
  let trial := inspect_poly.comp ((full.prod context.fst'.fst'.snd').prod candidate)
  exact filterWithInput (test := fun (p : Plan × Equations) e =>
      p.2.contains e || inspect (p.1.1.1 ++ p.2,p.1.1.2) e)
    (fst P E).snd' (bool_or' (contains previous candidate) trial)

theorem close_poly : ComputableInPolyTime close F E :=
  iterateWith plan_poly ((length_list encEqn).comp plan_poly.snd') (const (encOut := E) ([] : Equations))
    teach_poly plan_poly.snd'.polyBounded_length
    (fun f i _ => length_encList_sublist encEqn (rounds_bound f i))

theorem system_poly : ComputableInPolyTime system F E := listAppend' seed_poly close_poly

set_option maxHeartbeats 1400000 in
theorem finish_poly : ComputableInPolyTime (fun p : Form × Equations => finish p.1 p.2) (encPair F E) O := by
  let arg := encPair F E
  let query := affineImplies_poly.comp' (encMid := encPair E C) ((fst arg C).snd'.prod (snd arg C))
  let good := allWithInput (test := fun (p : Form × Equations) (r : Clause Nat) => affineImplies p.2 r)
    (fst F E) query
  have run := (XORSAT.computableInPolyTime_solve.comp (snd F E)).ite
    (good.ite (const (encOut := O) (some true)) (const none)) (const (some false))
  apply run.of_enc_eq
  rintro ⟨f,s⟩
  cases h : XORSAT.solve s <;> simp [finish,h]

set_option maxHeartbeats 1200000 in
theorem checked_poly : ComputableInPolyTime checked F O :=
  (finish_poly.comp' (encMid := encPair F E) (id'.prod system_poly)).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt F O :=
  (checked_poly.comp' (encMid := F) BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_poly).of_enc_eq
    (fun _ => rfl)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) F O := by
  have code := optionElimWithInput (body := fun (_ : Form) b => some b) attempt_poly
    (QuotientParity.decideCNF_poly k cap) ((optionSome B).comp (snd F B))
  exact code.of_enc_eq fun f => by cases h : attempt f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover
