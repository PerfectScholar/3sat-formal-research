import ResidualColourEdgeCutFactorRun
import ResidualColourCutFactorNative

namespace CanonicalResidual.ColourApexFold.EdgeCutFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoPortProjection.Discovery (component component_poly)
open CutFactor (Pieces prepare prepare_poly solvePieces solve_pieces_poly solve_pieces_exact)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev P := encList V
private abbrev C := encPair E V
private abbrev O := encOption C
private abbrev D := encOption B
private abbrev K := encPair H E
private abbrev F := encPair H V
private abbrev G := encPair H C
private abbrev W := encPair K H

set_option maxHeartbeats 1200000

private theorem outside_component_poly :
    ComputableInPolyTime (fun p : Graph × List Nat => p.1.1.any (fun v => !p.2.contains v)) F B := by
  let names := (fst H V).fst'
  let failed := bool_not.comp (contains (fst F N).snd' (snd F N))
  exact anyWithInput (test := fun (p : Graph × List Nat) v => !p.2.contains v) names failed

private theorem component_offer_poly :
    ComputableInPolyTime (fun q : ((Graph × Edge) × Graph) × Nat =>
      let r := component (q.1.2,q.2)
      if q.1.2.1.any (fun v => !r.contains v) then some (q.1.1.2,r) else none)
    (encPair W N) O := by
  let view := fst W V
  let region := snd W V
  let enough := outside_component_poly.comp (view.snd'.prod region)
  let checked := enough.ite ((optionSome C).comp (view.fst'.snd'.prod region)) (const (encOut := O) none)
  let built := component_poly.comp ((fst W N).snd'.prod (snd W N))
  exact checked.comp ((fst W N).prod built)

attribute [local irreducible] component in
theorem from_frame_poly : ComputableInPolyTime fromFrame W O := by
  let head := listHead?WithInput ((snd K H).fst')
  let lookup := optionElimWithInput (body := fun (p : (Graph × Edge) × Graph) seed =>
    let r := component (p.2,seed)
    if p.2.1.any (fun v => !r.contains v) then some (p.1.2,r) else none)
    head (const (encOut := O) none) component_offer_poly
  exact lookup.of_enc_eq (fun p => by
    cases hp : p.2.1.head? <;> simp [fromFrame,hp])

attribute [local irreducible] fromFrame TwoPortProjection.Discovery.frame in
theorem at_pair_poly : ComputableInPolyTime (fun p : Graph × Edge => atPair p.1 p.2) K O :=
  adjacent_poly.ite (from_frame_poly.comp ((id' (encIn := K)).prod TileScan.frame_polytime))
    (const (encOut := O) none)

attribute [local irreducible] atPair in
theorem locate_poly : ComputableInPolyTime locate H O :=
  findSome_poly (offer := atPair) TileScan.orderedCuts_polytime at_pair_poly

theorem left_poly : ComputableInPolyTime (fun p : Graph × Cut => left p.1 p.2) G V := by
  let q := fst G N
  let x := snd G N
  let first := beq x q.snd'.fst'.fst'
  let last := beq x q.snd'.fst'.snd'
  let test := bool_or' (bool_or' first last) (contains q.snd'.snd' x)
  exact filterWithInput (test := fun (p : Graph × Cut) v =>
    (v == p.2.1.1 || v == p.2.1.2) || p.2.2.contains v) (fst H C).fst' test

theorem right_poly : ComputableInPolyTime (fun p : Graph × Cut => right p.1 p.2) G V := by
  let p := id' (encIn := G)
  exact CutFactor.right_poly.comp (p.fst'.prod (p.snd'.fst'.fst'.prod p.snd'.snd'))


attribute [local irreducible] left right locate in
theorem expand_poly : ComputableInPolyTime (fun p : Graph × List Nat => expand p.1 p.2) F P := by
  let inp := fst F C
  let pair := (induce_poly.comp inp).prod (snd F C)
  let both := cons' (left_poly.comp pair)
    (cons' (right_poly.comp pair) (const (encOut := P) []))
  let same := cons' (snd H V) (const (encOut := P) [])
  let found := locate_poly.comp induce_poly
  exact (optionElimWithInput (body := fun (p : Graph × List Nat) cut =>
    [left (induce p.1 p.2) cut,right (induce p.1 p.2) cut]) found same both).of_enc_eq
    (fun p => by cases ans : locate (induce p.1 p.2) <;> simp [expand,ans])

theorem sweep_poly :
    ComputableInPolyTime (fun p : Graph × Pieces => sweep p.1 p.2) (encPair H P) P := by
  exact flatMapWithInput (f := fun (p : Graph × Pieces) r => expand p.1 r)
    (snd H P) (expand_poly.comp ((fst (encPair H P) V).fst'.prod (snd (encPair H P) V)))

private theorem piece_bits (parts : Pieces) (n : Nat)
    (within : ∀ xs ∈ parts,(V xs).length ≤ n) :
    (P parts).length ≤ parts.length*(2*n+1) := by
  induction parts with
  | nil => simp
  | cons a as ih =>
    have one := within a List.mem_cons_self
    have tail := ih (fun x mem => within x (List.mem_cons_of_mem _ mem))
    change (encList V (a::as)).length ≤ (a::as).length*(2*n+1)
    change (encList V as).length ≤ as.length*(2*n+1) at tail
    simp only [encList_cons,List.length_append,length_frame,List.length_cons,Nat.succ_mul,Nat.zero_mul,Nat.zero_add] at tail ⊢
    omega

private theorem weight_bits (xs : List Nat) : weight xs ≤ (V xs).length+1 := by
  have h := length_le_length_encList N xs
  change xs.length ≤ (V xs).length at h
  unfold weight
  omega

theorem factor_poly : ComputableInPolyTime factor H P := by
  let labels := prepare_poly.fst'
  let n := unary_add' ((length_list N).comp labels) (const (encOut := encUnary) 1)
  let init := cons' labels (const (encOut := P) [])
  let labelBits := labels.polyBounded_length
  have sizing : PolyBounded (fun g : Graph => (H g).length)
      (fun g => ((V (prepare g).1).length+1)*(2*(V (prepare g).1).length+1)) :=
    (labelBits.add (.const 1)).mul (((PolyBounded.const 2).mul labelBits).add (.const 1))
  let state := fun (g : Graph) (i : Nat) (ps : Pieces) => ps = (sweep (prepare g))^[i] [(prepare g).1]
  have ticks : ∀ g i ps, i < (prepare g).1.length+1 → state g i ps →
      state g (i+1) (sweep (prepare g) ps) := by
    intro g i ps _ h
    unfold state at h ⊢
    rw [h,Function.iterate_succ_apply']
  have sizes : ∀ g i ps, i ≤ (prepare g).1.length+1 → state g i ps →
      (P ps).length ≤ ((V (prepare g).1).length+1)*(2*(V (prepare g).1).length+1) := by
    intro g i ps _ h
    subst ps
    have nodup : (prepare g).1.Nodup := List.nodup_dedup _
    exact (piece_bits _ _ (fun _ used =>
      length_encList_sublist N (iterate_sublist (prepare g) i used))).trans
      (Nat.mul_le_mul_right _ ((iterate_piece_count nodup i).trans (weight_bits (prepare g).1)))
  exact (iterateWith_spec (step := sweep) prepare_poly n init sweep_poly state
    (fun _ => rfl) ticks sizing sizes).1


def solveGraph (g : Graph) : Option Bool := solvePieces (prepare g) (factor g)

theorem solve_graph_exact {g : Graph} {b : Bool} (answer : solveGraph g = some b) : b = true ↔ Colourable g 3 :=
  (solve_pieces_exact answer).trans (factor_exact g)

attribute [local irreducible] solvePieces prepare factor in
theorem solve_graph_poly : ComputableInPolyTime solveGraph H D :=
  solve_pieces_poly.comp (prepare_poly.prod factor_poly)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (solveGraph (OrientationFeedback.compile f)).orElse fun _ => CutFactor.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => exact CutFactor.solve_cnf_exact (by simpa [solveCNF,test] using hit)
  | some found =>
    have eq : found = b := by simpa [solveCNF,test] using hit
    subst found
    exact (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : CutFactor.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,test] using previous
  | some found =>
    have proper := (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)
    have agrees : found = b := Bool.eq_iff_iff.mpr (proper.trans (CutFactor.solve_cnf_exact previous).symm)
    simp [solveCNF,test,agrees]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := solve_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) value => some value)
    primary (CutFactor.solve_cnf_poly cap) ((optionSome B).comp (snd encCNF B))).of_enc_eq
    (fun f => by cases h : solveGraph (OrientationFeedback.compile f) <;> simp [solveCNF,h])

end CanonicalResidual.ColourApexFold.EdgeCutFactor
