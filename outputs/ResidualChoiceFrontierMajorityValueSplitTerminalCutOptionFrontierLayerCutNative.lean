import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCut

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut

open Merge (Edges)
open SignedSharing (Triple encForm encTriple)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1800000

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev V := encList N
private abbrev Q := encPair encForm E
private abbrev F := encPair Q (encPair V G)
private abbrev S := encPair V B
private abbrev X := encPair U Q

theorem frame_poly : ComputableInPolyTime frame Q F :=
  id'.prod (Ports.Closure.keys_poly.prod (support_poly.comp (fst encForm E)))

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Link => adjacent p.1.1 p.1.2 p.2)
      (encPair (encPair V N) E) B := by
  let p := fst (encPair V N) E
  let e := snd (encPair V N) E
  exact bool_or' (bool_and' (beq e.fst' p.snd') (contains p.fst' e.snd'))
    (bool_and' (beq e.snd' p.snd') (contains p.fst' e.fst'))

theorem grow_poly :
    ComputableInPolyTime (fun p : Frame × List Nat => grow p.1 p.2) (encPair F V) V := by
  let ctx := encPair F V
  let p := fst ctx N
  let v := snd ctx N
  let edgeCtx := fst (encPair ctx N) E
  have reaches := anyWithInput
    (test := fun (p : (Frame × List Nat) × Nat) e => adjacent p.1.2 p.2 e)
    p.fst'.snd'.snd'
    (adjacent_poly.comp ((edgeCtx.fst'.snd'.prod edgeCtx.snd').prod (snd (encPair ctx N) E)))
  exact filterWithInput
    (test := fun (p : Frame × List Nat) v => p.2.contains v || p.1.2.2.any (adjacent p.2 v))
    (fst F V).snd'.fst' (bool_or' (contains p.snd' v) reaches)

private theorem rowCheck_poly :
    ComputableInPolyTime (fun p : List Nat × Triple => rowCheck p.1 p.2) (encPair V encTriple) B := by
  let seen := fst V encTriple
  let r := snd V encTriple
  let x := contains seen r.fst'
  exact bool_or' (beq x (contains seen r.snd'.fst')) (beq x (contains seen r.snd'.snd'))

theorem passes_poly :
    ComputableInPolyTime (fun p : Query × List Nat => passes p.1 p.2) (encPair Q V) B := by
  let ctx := encPair Q V
  let q := fst Q V
  let seen := snd Q V
  have allRows := allWithInput (test := fun (p : Query × List Nat) r => rowCheck p.2 r)
    q.fst' (rowCheck_poly.comp ((fst ctx encTriple).snd'.prod (snd ctx encTriple)))
  exact bool_and' (contains seen q.snd'.fst')
    (bool_and' (bool_not.comp (contains seen q.snd'.snd')) allRows)

private theorem tick_poly :
    ComputableInPolyTime (fun p : Frame × State => tick p.1 p.2) (encPair F S) S := by
  let f := fst F S
  let s := snd F S
  exact (grow_poly.comp (f.prod s.fst')).prod
    (bool_or' s.snd' (passes_poly.comp (f.fst'.prod s.fst')))

private theorem tick_size (f : Frame) (s : State) :
    (S (tick f s)).length ≤ (S s).length + (2 * (V f.2.1).length + 2) := by
  have h := length_encList_sublist N (grow_sublist f s.1)
  change (V (grow f s.1)).length ≤ (V f.2.1).length at h
  simp only [S,length_encPair,tick,encBool_apply,List.length_cons,List.length_nil]
  omega

theorem finds_poly : ComputableInPolyTime finds Q B := by
  let vertices := Ports.Closure.keys_poly
  have count := unary_add' ((length_list N).comp vertices) (const 1)
  have start : ComputableInPolyTime (fun q : Query => initial (frame q)) Q S :=
    (cons' (snd encForm E).fst' (const [])).prod (const false)
  have size := (PolyBounded.const 2).mul vertices.polyBounded_length |>.add (PolyBounded.const 2)
  have loop := iterateWith_of_bounded_growth (step := tick) frame_poly count start tick_poly size
    (fun q ss => tick_size (frame q) ss)
  exact ((snd V B).comp loop).of_enc_eq (fun _ => by unfold finds run; rfl)

theorem solve_poly :
    ComputableInPolyTime (fun p : Nat × Query => solve p.1 p.2) X (encOption B) :=
  (finds_poly.comp (snd U Q)).ite (const (some true)) Dominance.solve_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut
