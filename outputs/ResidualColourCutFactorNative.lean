import ResidualColourCutFactorRun
import ResidualColourHallNative

namespace CanonicalResidual.ColourApexFold.CutFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open TwoPortProjection.Discovery (component component_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev P := encList V
private abbrev C := encPair N V
private abbrev O := encOption C
private abbrev D := encOption B
private abbrev K := encPair H N
private abbrev F := encPair H V
private abbrev G := encPair H C

set_option maxHeartbeats 1200000

private theorem port_frame_poly :
    ComputableInPolyTime (fun p : Graph × Nat => OnePortPeel.frame p.1 (some p.2)) K H := by
  let input := fst H N
  let names := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp input.fst'
  let neighbour := snd K N
  let port := (fst K N).snd'
  let keep := filterWithInput (test := fun (p : Graph × Nat) v => some p.2 != some v)
    names (bool_not.comp (beq ((optionSome N).comp port) ((optionSome N).comp neighbour)))
  exact induce_poly.comp (input.prod keep)

private theorem outside_component_poly :
    ComputableInPolyTime (fun p : Graph × List Nat => p.1.1.any (fun v => !p.2.contains v)) F B := by
  let names := (fst H V).fst'
  let failed := bool_not.comp (contains (fst F N).snd' (snd F N))
  exact anyWithInput (test := fun (p : Graph × List Nat) v => !p.2.contains v) names failed

private theorem component_offer_poly :
    ComputableInPolyTime (fun q : (Graph × Nat) × Nat =>
      let r := component (q.1.1,q.2)
      if q.1.1.1.any (fun v => !r.contains v) then some (q.1.2,r) else none)
    (encPair K N) O := by
  let view := fst K V
  let region := snd K V
  let enough := outside_component_poly.comp (view.fst'.prod region)
  let checked := enough.ite ((optionSome C).comp (view.snd'.prod region)) (const (encOut := O) none)
  let built := component_poly.comp ((fst K N).fst'.prod (snd K N))
  exact checked.comp ((fst K N).prod built)

attribute [local irreducible] OnePortPeel.frame component in
theorem at_port_poly : ComputableInPolyTime (fun p : Graph × Nat => atPort p.1 p.2) K O := by
  let head := listHead?WithInput ((fst H N).fst')
  let lookup := optionElimWithInput (body := fun (p : Graph × Nat) seed =>
    let r := component (p.1,seed)
    if p.1.1.any (fun v => !r.contains v) then some (p.2,r) else none)
    head (const (encOut := O) none) component_offer_poly
  exact (lookup.comp (port_frame_poly.prod (snd H N))).of_enc_eq (fun p => by
    cases hp : (OnePortPeel.frame p.1 (some p.2)).1.head? <;>
      simp [atPort,hp])

attribute [local irreducible] atPort in
theorem locate_poly : ComputableInPolyTime locate H O :=
  findSome_poly (offer := atPort) (fst V (encList E)) at_port_poly

theorem left_poly : ComputableInPolyTime (fun p : Graph × Cut => left p.1 p.2) G V := by
  let q := fst G N
  let x := snd G N
  let test := bool_or' (beq x q.snd'.fst') (contains q.snd'.snd' x)
  exact filterWithInput (test := fun (p : Graph × Cut) v => v == p.2.1 || p.2.2.contains v)
    (fst H C).fst' test

theorem right_poly : ComputableInPolyTime (fun p : Graph × Cut => right p.1 p.2) G V := by
  let test := bool_not.comp (contains (fst G N).snd'.snd' (snd G N))
  exact filterWithInput (test := fun (p : Graph × Cut) v => !p.2.2.contains v) (fst H C).fst' test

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

theorem prepare_poly : ComputableInPolyTime prepare H H :=
  induce_poly.comp ((id' (encIn := H)).prod
    ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V (encList E))))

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

def report (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some false) then some false
  else if answers.all (· == some true) then some true else none

theorem report_true {answers : List (Option Bool)} (hit : report answers = some true) :
    ∀ a ∈ answers,a = some true := by
  unfold report at hit
  split at hit
  · contradiction
  · split at hit
    · rename_i h
      exact fun a used => beq_iff_eq.mp (List.all_eq_true.mp h a used)
    · contradiction

theorem report_false {answers : List (Option Bool)} (hit : report answers = some false) :
    some false ∈ answers := by
  unfold report at hit
  split at hit
  · exact List.contains_iff_mem.mp (by assumption)
  · split at hit <;> contradiction

theorem report_all_true {answers : List (Option Bool)} (all : ∀ a ∈ answers,a = some true) :
    report answers = some true := by
  have bad : answers.contains (some false) = false := Bool.eq_false_iff.mpr
    (fun h => by have absurd := all _ (List.contains_iff_mem.mp h); contradiction)
  have good : answers.all (· == some true) = true :=
    List.all_eq_true.mpr (fun r used => beq_iff_eq.mpr (all r used))
  simp only [report,bad,good,Bool.false_eq_true,ite_false,ite_true]

def solvePieces (g : Graph) (pieces : Pieces) : Option Bool :=
  report (pieces.map fun xs => ColourDomain.HallPeel.solveGraph (induce g xs))

theorem solve_pieces_exact {g : Graph} {parts : Pieces} {b : Bool}
    (answer : solvePieces g parts = some b) : (b = true ↔ Fits g parts) := by
  cases b
  · simp only [Bool.false_eq_true,false_iff]
    intro yes
    obtain ⟨xs,used,hit⟩ := List.mem_map.mp (report_false answer)
    exact Bool.false_ne_true ((ColourDomain.HallPeel.solve_graph_exact hit).mpr (yes xs used))
  · simp only [iff_true_left]
    intro xs used
    have accepted := report_true answer _ (List.mem_map_of_mem (f := fun xs => ColourDomain.HallPeel.solveGraph (induce g xs)) used)
    exact (ColourDomain.HallPeel.solve_graph_exact accepted).mp rfl

theorem solve_pieces_accepts {g : Graph} {parts : Pieces}
    (all : ∀ xs ∈ parts,ColourDomain.HallPeel.solveGraph (induce g xs) = some true) :
    solvePieces g parts = some true := by
  apply report_all_true
  intro r used
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp used
  exact all xs hxs

def solveGraph (g : Graph) : Option Bool := solvePieces (prepare g) (factor g)

theorem solve_graph_exact {g : Graph} {b : Bool} (answer : solveGraph g = some b) : b = true ↔ Colourable g 3 :=
  (solve_pieces_exact answer).trans (factor_exact g)

private theorem report_poly : ComputableInPolyTime report (encList D) D := by
  let xs := id' (encIn := encList D)
  let reject := const (encIn := encList D) (encOut := D) (some false)
  let accept := const (encIn := encList D) (encOut := D) (some true)
  let someBad := contains xs reject
  let vote := snd (encList D) D
  let allGood := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) xs
    (beq vote (const (encOut := D) (some true)))
  exact someBad.ite reject (allGood.ite accept (const (encOut := D) none))

attribute [local irreducible] ColourDomain.HallPeel.solveGraph report in
theorem solve_pieces_poly :
    ComputableInPolyTime (fun p : Graph × Pieces => solvePieces p.1 p.2) (encPair H P) D := by
  let region := induce_poly.comp ((fst (encPair H P) V).fst'.prod (snd (encPair H P) V))
  let answers := mapWithInput (f := fun (p : Graph × Pieces) r => ColourDomain.HallPeel.solveGraph (induce p.1 r))
    (snd H P) (ColourDomain.HallPeel.solve_graph_poly.comp region)
  exact report_poly.comp answers

attribute [local irreducible] solvePieces prepare factor in
theorem solve_graph_poly : ComputableInPolyTime solveGraph H D :=
  solve_pieces_poly.comp (prepare_poly.prod factor_poly)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (solveGraph (OrientationFeedback.compile f)).orElse fun _ => ColourDomain.HallPeel.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF cap f = some b) : b = true ↔ f.Satisfiable := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => exact ColourDomain.HallPeel.solve_cnf_exact (by simpa [solveCNF,test] using hit)
  | some found =>
    have eq : found = b := by simpa [solveCNF,test] using hit
    subst found
    exact (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : ColourDomain.HallPeel.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases test : solveGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,test] using previous
  | some found =>
    have proper := (solve_graph_exact test).trans (OrientationFeedback.compile_exact f)
    have agrees : found = b := Bool.eq_iff_iff.mpr (proper.trans (ColourDomain.HallPeel.solve_cnf_exact previous).symm)
    simp [solveCNF,test,agrees]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF D := by
  let primary := solve_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) value => some value)
    primary (ColourDomain.HallPeel.solve_cnf_poly cap) ((optionSome B).comp (snd encCNF B))).of_enc_eq
    (fun f => by cases h : solveGraph (OrientationFeedback.compile f) <;> simp [solveCNF,h])

end CanonicalResidual.ColourApexFold.CutFactor
