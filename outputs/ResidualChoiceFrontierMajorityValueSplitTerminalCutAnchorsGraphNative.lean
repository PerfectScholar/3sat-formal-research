import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchors

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges connected connected_poly)

set_option maxHeartbeats 2100000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev Q := encPair encForm E
private abbrev T := encTriple
private abbrev A := encPair G E
private abbrev D := encPair A E
private abbrev V := encPair Q G

private theorem edge_native : ComputableInPolyTime (fun p : Nat × Nat => edge p.1 p.2) E E := by
  let x := fst N N
  let y := snd N N
  refine ((binary_lt' y x).ite (y.prod x) (x.prod y)).of_enc_eq ?_
  rintro ⟨a,b⟩
  by_cases h : b < a
  · simp [edge,h,min_eq_right h.le,max_eq_left h.le]
  · have side := Nat.le_of_not_gt h
    simp [edge,h,min_eq_left side,max_eq_right side]

theorem opposite_poly : ComputableInPolyTime (fun v : (Edges × (Nat × Nat)) × (Nat × Nat) =>
    opposite v.1.1 v.1.2 v.2.1 v.2.2) D B := by
  let side := fst A E
  let x := (snd A E).fst'
  let y := (snd A E).snd'
  have l := side.snd'.fst'
  have r := side.snd'.snd'
  have lx := connected_poly.comp (side.fst'.prod (l.prod x))
  have ry := connected_poly.comp (side.fst'.prod (r.prod y))
  have rx := connected_poly.comp (side.fst'.prod (r.prod x))
  have ly := connected_poly.comp (side.fst'.prod (l.prod y))
  exact (bool_or' (bool_and' lx ry) (bool_and' rx ly)).of_enc_eq (fun _ => rfl)

theorem discharges_poly : ComputableInPolyTime
    (fun v : ((Edges × (Nat × Nat)) × (Nat × Nat)) × Triple => discharges v.1.1.1 v.1.1.2 v.1.2 v.2)
    (encPair D T) B := by
  let tip := fst D T
  let p := tip.fst'
  let e := tip.snd'
  let row := snd D T
  let x := row.fst'
  let y := row.snd'.fst'
  let z := row.snd'.snd'
  have side := connected_poly.comp (p.fst'.prod (y.prod z))
  have apartLeft := opposite_poly.comp (p.prod (x.prod y))
  have apartRight := opposite_poly.comp (p.prod (x.prod z))
  have left := beq e (edge_native.comp (x.prod y))
  have right := beq e (edge_native.comp (x.prod z))
  have test := bool_or' (bool_and' left (bool_or' side apartRight)) (bool_and' right (bool_or' side apartLeft))
  exact test.of_enc_eq (fun _ => rfl)

theorem advance_poly : ComputableInPolyTime (fun p : Query × Edges => advance p.1 p.2) V G := by
  let loop := encPair V E
  let pre := fst loop T
  let bits := pre.fst'
  let e := pre.snd'
  let row := snd loop T
  have core := discharges_poly.comp (((bits.snd'.prod bits.fst'.snd').prod e).prod row)
  have pred : ComputableInPolyTime (fun p : ((Query × Edges) × (Nat × Nat)) × Triple =>
      discharges p.1.1.2 p.1.1.1.2 p.1.2 p.2) (encPair loop T) B :=
    core.of_enc_eq (fun _ => rfl)
  have anyRow := anyWithInput (test := fun (p : (Query × Edges) × (Nat × Nat)) t =>
    discharges p.1.2 p.1.1.2 p.2 t) (fst V E).fst'.fst' pred
  have old := contains (fst V E).snd' (snd V E)
  have pool := support_poly.comp (fst encForm E)
  have step := filterWithInput (test := fun (p : Query × Edges) e => p.2.contains e || p.1.1.any (discharges p.2 p.1.2 e))
    (pool.comp (fst Q G)) (bool_or' old anyRow)
  exact step.of_enc_eq (fun _ => rfl)

theorem saturated_poly : ComputableInPolyTime saturated Q G := by
  have pool := support_poly.comp (fst encForm E)
  have count := (length_list E).comp pool
  have run := iterateWith_of_bounded_growth (step := advance)
    (id' (encIn := Q)) count (const ([] : Edges)) advance_poly pool.polyBounded_length
    (fun (q : Query) (g : Edges) =>
      (length_encList_sublist E (advance_sublist q g)).trans (Nat.le_add_left _ _))
  exact run.of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Anchors
