import ResidualAffineTwoDirections
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open PhaseJoin.AffineRows (Eqn Equations encEqn)
open PhaseJoin.AffineClauseVolume (deny_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev Gs := encList G
private abbrev M := encPair G C
private abbrev P := encPair V V
private abbrev U := encPair B B
private abbrev W := encPair N N
private abbrev D := encPair G G
private abbrev Ds := encList D

set_option maxHeartbeats 1350000
attribute [local irreducible] XORSAT.solve

theorem signature_poly :
    ComputableInPolyTime (fun x : Move × Nat => signature x.1 x.2) (encPair P N) U := by
  let p := fst P N
  let v := snd P N
  exact (contains p.fst' v).prod (contains p.snd' v)

private theorem nonzero_poly : ComputableInPolyTime nonzero U B :=
  bool_or' (fst B B) (snd B B)

private theorem independent_poly :
    ComputableInPolyTime (fun p : Bits × Bits => independent p.1 p.2) (encPair U U) B := by
  let a := fst U U
  let b := snd U U
  exact bool_and' (bool_and' (nonzero_poly.comp a) (nonzero_poly.comp b)) (bool_not.comp (beq a b))

theorem pivot_poly :
    ComputableInPolyTime (fun p : Move × List Nat => pivot p.1 p.2) (encPair P V) (encOption W) := by
  let A := encPair P V
  let H := encPair A N
  let env := fst A N
  let names := snd P V
  let first := signature_poly.comp (env.fst'.prod (snd A N))
  let found := findWithInput (test := fun (p : Move × List Nat) v => nonzero (signature p.1 v))
    names (nonzero_poly.comp first)
  let lookup := fst H N
  let result := signature_poly.comp (lookup.fst'.fst'.prod (snd H N))
  let compare := independent_poly.comp ((first.comp lookup).prod result)
  let second := findWithInput (test := fun (p : (Move × List Nat) × Nat) w =>
    independent (signature p.1.1 p.2) (signature p.1.1 w)) env.snd' compare
  let mapped := optionMapWithInput (f := fun (p : (Move × List Nat) × Nat) w => (p.2,w))
    second ((fst H N).snd'.prod (snd H N))
  exact (optionElimWithInput (body := fun (p : Move × List Nat) v => TwoDirections.second p.1 p.2 v)
    found (const (encOut := encOption W) none) mapped).of_enc_eq (fun p => by
      unfold pivot
      cases h : p.2.find? (fun v => nonzero (signature p.1 v)) <;> rfl)

private theorem toggle_poly :
    ComputableInPolyTime (fun p : Move × Clause Nat => toggle p.1 p.2) (encPair P R) B := by
  let X := encPair P R
  let ns := fst X L
  let v := (snd X L).fst'
  let check := bool_or' (contains ns.fst'.fst' v) (contains ns.fst'.snd' v)
  have run := anyWithInput (test := fun (p : Move × Clause Nat) (l : Literal Nat) =>
    p.1.1.contains l.1 || p.1.2.contains l.1) (snd P R) check
  exact run.of_enc_eq (fun p => by
    apply congrArg B
    apply Bool.eq_iff_iff.mpr
    simp only [toggle,BlockRepair.touched,List.any_eq_true,Bool.or_eq_true]
    constructor
    · rintro (⟨l,used,h⟩ | ⟨l,used,h⟩)
      · exact ⟨l,used,Or.inl h⟩
      · exact ⟨l,used,Or.inr h⟩
    · rintro ⟨l,used,h⟩
      rcases h with h | h
      · exact Or.inl ⟨l,used,h⟩
      · exact Or.inr ⟨l,used,h⟩)

private theorem inside_poly : ComputableInPolyTime (fun p : Move × CNF Nat => inside p.1 p.2) (encPair P C) C :=
  filterWithInput (test := fun (p : Move × CNF Nat) r => toggle p.1 r) (snd P C)
    (toggle_poly.comp ((fst (encPair P C) R).fst'.prod (snd (encPair P C) R)))

private theorem outside_poly : ComputableInPolyTime (fun p : Move × CNF Nat => outside p.1 p.2) (encPair P C) C :=
  filterWithInput (test := fun (p : Move × CNF Nat) r => !(toggle p.1 r)) (snd P C)
    (bool_not.comp (toggle_poly.comp ((fst (encPair P C) R).fst'.prod (snd (encPair P C) R))))

private theorem anchor_poly :
    ComputableInPolyTime (fun p : Pivots × Equations => anchor p.1 p.2) (encPair W G) G := by
  let pin := encAffineEquation_mk_polyTime N (cons' (id' (encIn := N)) (const [])) (const false)
  let vw := fst W G
  exact cons' (pin.comp vw.fst') (cons' (pin.comp vw.snd') (snd W G))

theorem turn_system_poly :
    ComputableInPolyTime (fun p : Support × Equations => turnSystem p.1 p.2) (encPair V G) G := by
  let A := encPair V G
  let row := snd A E
  let env := fst (encPair A E) N
  let names := encAffineEquation_vars_polyTime N row
  let selected := contains env.fst'.fst' (snd (encPair A E) N)
  let bits := mapWithInput (f := fun (p : (Support × Equations) × Eqn) v => p.1.1.contains v) names selected
  let sum := ColourApexFold.SignedPairs.sum_bool_poly.comp bits
  let sign := encAffineEquation_rhs_polyTime N row
  let changed := encAffineEquation_mk_polyTime N names (bool_xor.comp (sign.prod sum))
  exact mapWithInput (f := fun (p : Support × Equations) e => turnEquation p.1 e) (snd V G) changed

private theorem entries_poly :
    ComputableInPolyTime (fun p : Support × CNF Nat => p.2.map (BlockRepair.entry p.1)) (encPair V C) Ds := by
  let r := snd (encPair V C) R
  let bits := (fst (encPair V C) R).fst'
  let direct := deny_poly.comp r
  let reverse := deny_poly.comp (turn_row_poly.comp (bits.prod r))
  exact mapWithInput (f := fun (p : Support × CNF Nat) r => BlockRepair.entry p.1 r) (snd V C) (direct.prod reverse)

private theorem pairs_for_poly :
    ComputableInPolyTime (fun p : List Denials × Denials => pairsFor p.1 p.2) (encPair Ds D) Gs := by
  let env := fst (encPair Ds D) D
  let row := snd (encPair Ds D) D
  exact mapWithInput (f := fun (p : List Denials × Denials) r => p.2.1 ++ r.2)
    (fst Ds D) (listAppend' env.snd'.fst' row.snd')

theorem failures_poly :
    ComputableInPolyTime (fun p : Support × CNF Nat => failures p.1 p.2) (encPair V C) Gs := by
  let scan := flatMapWithInput (f := pairsFor) (id' (encIn := Ds)) pairs_for_poly
  exact scan.comp entries_poly

private theorem feasible_poly :
    ComputableInPolyTime (fun p : Equations × List Equations => feasible p.1 p.2) (encPair G Gs) Gs := by
  let test := XORSAT.computableInPolyTime_solve.comp (listAppend' (fst (encPair G Gs) G).fst' (snd (encPair G Gs) G))
  exact filterWithInput (test := fun (p : Equations × List Equations) a => XORSAT.solve (p.1 ++ a)) (snd G Gs) test

private theorem crosses_poly :
    ComputableInPolyTime (fun p : Equations × List Equations × List Equations => crosses p.1 p.2.1 p.2.2)
      (encPair G (encPair Gs Gs)) B := by
  let T := encPair G (encPair Gs Gs)
  let w := fst (encPair T G) G
  let r := snd (encPair T G) G
  let system := listAppend' (listAppend' w.fst'.fst' w.snd') r
  let notFit := bool_not.comp (XORSAT.computableInPolyTime_solve.comp system)
  let inner := allWithInput (test := fun (p : (Equations × List Equations × List Equations) × Equations)
      (b : Equations) => !XORSAT.solve (p.1.1 ++ p.2 ++ b)) (fst T G).snd'.snd' notFit
  exact allWithInput (test := fun (p : Equations × List Equations × List Equations) (a : Equations) =>
    p.2.2.all fun b => !XORSAT.solve (p.1 ++ a ++ b)) (snd G (encPair Gs Gs)).fst' inner

theorem no_cross_poly :
    ComputableInPolyTime (fun p : (Equations × Support) × List Equations => noCross p.1.1 p.1.2 p.2)
      (encPair (encPair G V) Gs) B := by
  let A := encPair (encPair G V) Gs
  let g := (fst (encPair G V) Gs).fst'
  let ns := (fst (encPair G V) Gs).snd'
  let rows := snd (encPair G V) Gs
  let env := fst A G
  let sign := turn_system_poly.comp (env.fst'.snd'.prod (snd A G))
  let shifted := mapWithInput (f := fun (p : (Equations × Support) × List Equations) e => turnSystem p.1.2 e)
    rows sign
  let good₁ := feasible_poly.comp (g.prod rows)
  let good₂ := feasible_poly.comp (g.prod shifted)
  exact crosses_poly.comp (g.prod (good₁.prod good₂))

theorem covers_poly : ComputableInPolyTime (fun p : (Equations × Move) × CNF Nat => covers p.1.1 p.1.2 p.2)
    (encPair (encPair G P) C) B := by
  let x := fst (encPair G P) C
  let f := snd (encPair G P) C
  let failures := failures_poly.comp (x.snd'.fst'.prod f)
  exact no_cross_poly.comp ((x.fst'.prod x.snd'.snd').prod failures)

private theorem confirmed_poly :
    ComputableInPolyTime (fun p : (State × Move) × Pivots => confirmed p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair M P) W) B := by
  let A := encPair M P
  let args := fst A W
  let graph := args.fst'.fst'
  let directions := args.snd'
  let pin := anchor_poly.comp ((snd A W).prod graph)
  let base := (graph.prod directions).prod pin
  let inside := inside_poly.comp (directions.prod args.fst'.snd')
  let all := fst (encPair (encPair G P) G) C
  let r := snd (encPair (encPair G P) G) C
  let used := bool_not.comp ((listIsEmpty' R).comp r)
  let h1 := homogeneous_poly.comp (all.fst'.fst'.prod all.fst'.snd'.fst')
  let h2 := homogeneous_poly.comp (all.fst'.fst'.prod all.fst'.snd'.snd')
  let cover := covers_poly.comp ((all.snd'.prod all.fst'.snd').prod r)
  have run := bool_and' (bool_and' (bool_and' used h1) h2) cover
  exact (run.comp (base.prod inside)).of_enc_eq (fun _ => rfl)

theorem ready_poly : ComputableInPolyTime (fun p : State × Move => ready p.1.1 p.1.2 p.2) (encPair M P) B := by
  let f := (fst M P).snd'
  let p := snd M P
  let names := (CNF.computableInPolyTime_distinctVars N).comp f
  let found := pivot_poly.comp (p.prod names)
  let compiled := optionElimWithInput (body := fun (p : State × Move) vw => confirmed p.1.1 p.1.2 p.2 vw)
    found (const false) confirmed_poly
  exact compiled

attribute [local irreducible] ready

private theorem probe_poly :
    ComputableInPolyTime (fun p : (State × List Support) × Support => probe p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair M Vs) V) (encOption P) := by
  let T := encPair (encPair M Vs) V
  let target := fst T V
  let test : ComputableInPolyTime (fun p : ((State × List Support) × Support) × Support =>
      ready p.1.1.1.1 p.1.1.1.2 (p.1.2,p.2)) (encPair T V) B :=
    ready_poly.comp (target.fst'.fst'.prod (target.snd'.prod (snd T V)))
  let found := findWithInput (test := fun (p : (State × List Support) × Support) ms =>
    ready p.1.1.1 p.1.1.2 (p.2,ms)) (fst (encPair M Vs) V).snd' test
  exact optionMapWithInput (f := fun (p : (State × List Support) × Support) ms => (p.2,ms))
    found ((fst T V).snd'.prod (snd T V))

theorem select_poly :
    ComputableInPolyTime (fun s : State => select s.1 s.2) M (encOption P) := by
  let bank := BlockRepair.candidates_poly.comp (snd G C)
  let scan := findSome_poly (encA := V) (encC := encPair M Vs) (encO := P)
    (offer := fun (s : State × List Support) ns => probe s.1.1 s.1.2 s.2 ns)
    (snd M Vs) probe_poly
  exact (scan.comp ((id' (encIn := M)).prod bank)).of_enc_eq (fun s => by rw [select]; rfl)

theorem step_poly : ComputableInPolyTime (fun s : State => step s.1 s.2) M C := by
  let state := fst M P
  let kept := outside_poly.comp ((snd M P).prod state.snd')
  let peel := Peel.close_poly.comp (state.fst'.prod kept)
  exact optionElimWithInput (body := fun (s : State) p => eraseUsing s.1 s.2 p) select_poly (snd G C) peel

theorem close_poly : ComputableInPolyTime close M C := by
  let f := snd G C
  let budget := (length_list R).comp f
  exact (iterateWith_spec (step := step) (fst G C) budget f step_poly
    (fun s _ out => out.Sublist s.2)
    (fun _ => List.Sublist.refl _)
    (fun s _ out _ included => (step_sublist s.1 out).trans included)
    f.polyBounded_length (fun _ _ _ _ sub => length_encList_sublist R sub)).1

theorem direct_poly : ComputableInPolyTime direct M O :=
  JointHull.decide_prepared_poly.comp ((fst G C).prod close_poly)

theorem after_singles_poly : ComputableInPolyTime afterSingles M M :=
  ((fst G C).prod close_poly).comp BlockRepair.after_pairs_poly

theorem after_projection_poly : ComputableInPolyTime afterProjection M O := by
  let width := (computableInPolyTime_all_length_le 2).comp (snd G C)
  exact (width.ite (JointHull.decide_prepared_poly.comp after_singles_poly) (const none)).of_enc_eq (fun _ => rfl)

private theorem or_poly {u v : State → Option Bool} (a : ComputableInPolyTime u M O) (b : ComputableInPolyTime v M O) :
    ComputableInPolyTime (fun s => (u s).orElse fun _ => v s) M O := by
  let someResult := (optionSome B).comp (snd M B)
  exact (optionElimWithInput (body := fun (_ : State) b => some b) a b someResult).of_enc_eq
    (fun s => by cases u s <;> simp)

theorem attempt_poly : ComputableInPolyTime attempt M O :=
  or_poly BlockRepair.direct_poly (or_poly direct_poly after_projection_poly)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections
