import ResidualColourCrownSideThreshold
import ResidualWideRelativeColourCrownStoppedObservation

namespace CanonicalResidual.ColourApexFold.CrownSideThreshold

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack compact_attack_exact compact_attack_poly)
open Site

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev Q := encPair G V

set_option maxHeartbeats 1000000

private theorem left_poly : ComputableInPolyTime (fun v : Nat => name (left v)) N N := binary_pair' (const 2) id'
private theorem right_poly : ComputableInPolyTime (fun v : Nat => name (right v)) N N := binary_pair' (const 3) id'

private theorem middle_r_poly (i : Rule) : ComputableInPolyTime (fun v : Nat => name (middleR v i)) N N :=
  binary_pair' (const 4) (binary_pair' id' (const (encOut := N) i.val))

private theorem middle_l_poly (i : Rule) : ComputableInPolyTime (fun v : Nat => name (middleL v i)) N N :=
  binary_pair' (const 5) (binary_pair' id' (const (encOut := N) i.val))

private theorem indexed_lists_poly {α β : Type} {B : β ↪ List Bool} (is : List α)
    (f : Nat → α → List β) (entry : ∀ i,ComputableInPolyTime (fun v => f v i) N (encList B)) :
    ComputableInPolyTime (fun v => is.flatMap (f v)) N (encList B) := by
  induction is with
  | nil => exact const []
  | cons i tail ih => exact listAppend' (entry i) ih

private theorem cell_sites_poly : ComputableInPolyTime (fun v : Nat => (cellSites v).map name) N V := by
  have copies := indexed_lists_poly (B := N) (List.finRange 6)
    (fun v i => [name (middleR v i),name (middleL v i)])
    (fun i => cons' (middle_r_poly i) (cons' (middle_l_poly i) (const [])))
  exact (cons' left_poly (cons' right_poly copies)).of_enc_eq (fun v => by
    simp [cellSites,List.map_flatMap])

private theorem path_edges_poly (i : Rule) : ComputableInPolyTime
    (fun v : Nat => (pathEdges v i).map codeEdge) N Es := by
  let p := middle_r_poly i
  let q := middle_l_poly i
  exact cons' (left_poly.prod p) (cons' (p.prod q) (cons' (q.prod right_poly)
    (cons' (p.prod (const (encOut := N) (name (stem (last i)))))
      (cons' (q.prod (const (encOut := N) (name (stem (first i))))) (const [])))))

private theorem cell_edges_poly : ComputableInPolyTime (fun v : Nat => (cellEdges v).map codeEdge) N Es := by
  exact (indexed_lists_poly (B := E) (List.finRange 6) (fun v i => (pathEdges v i).map codeEdge) path_edges_poly).of_enc_eq
    (fun v => by simp [cellEdges,List.map_flatMap])

private theorem cross_edge_poly : ComputableInPolyTime (fun e : Edge => codeEdge (crossEdge e)) E E :=
  (left_poly.comp (fst N N)).prod (right_poly.comp (snd N N))

private theorem coded_interiors_poly : ComputableInPolyTime (fun g : Graph => (interiorSites g).map name) G V :=
  (flatMapWithInput (f := fun (_ : Graph) v => (cellSites v).map name)
    (fst V Es) (cell_sites_poly.comp (snd G N))).of_enc_eq (fun _ => by simp [interiorSites,List.map_flatMap])

theorem region_poly : ComputableInPolyTime region G V := by
  exact (listAppend' (const (encOut := V) (stemSites.map name)) coded_interiors_poly).of_enc_eq
    (fun _ => by simp [region,List.map_append])

theorem wrapped_poly : ComputableInPolyTime wrapped G G := by
  let anchors := const (encIn := G) (encOut := V) ((anchorSites ++ stemSites).map name)
  let vertices := listAppend' anchors coded_interiors_poly
  let localEdges := flatMapWithInput (f := fun (_ : Graph) v => (cellEdges v).map codeEdge)
    (fst V Es) (cell_edges_poly.comp (snd G N))
  let border := const (encIn := G) (encOut := Es) (shell.map codeEdge)
  let original := (map cross_edge_poly).comp (snd V Es)
  let edges := listAppend' (listAppend' border localEdges) original
  exact (vertices.prod edges).of_enc_eq (fun g => by
    simp [wrapped,graphSites,graphEdges,List.map_append,List.map_flatMap,List.map_map,Function.comp_def])

open CrownSideRepair (boundary stems interior erase misses)

def AtThreshold (g : Graph) (r : List Nat) : Prop :=
  PairQuotient.ScopedEdges g ∧ r ⊆ g.1 ∧ (boundary g r).length = 3 ∧ (stems g r).length = 3 ∧
  (∀ c : Hue,name (anchor c) ∈ boundary g r) ∧
  (∀ x ∈ stems g r,∀ y ∈ stems g r,adjacent g x y = false) ∧
  CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Bipartite (induce g (interior g r)).2 ∧
  (∀ x ∈ boundary g r,3 * (misses g (stems g r) x).length = (stems g r).length) ∧
  ∃ paint : Nat → Hue,Proper (erase g (interior g r)) paint ∧ FixesAnchors paint

def thresholdInput (f : CNF Nat) : Graph × List Nat :=
  (wrapped (compactAttack f),region (compactAttack f))

theorem threshold_input_poly : ComputableInPolyTime thresholdInput encCNF Q :=
  (wrapped_poly.prod region_poly).comp compact_attack_poly

theorem threshold_input_exact (f : CNF Nat) : Colourable (thresholdInput f).1 3 ↔ f.Satisfiable :=
  (wrapped_exact (SquareParityPadding.fromStandard_scoped _)).trans (compact_attack_exact f)

theorem threshold_fixed_anchors_exact (f : CNF Nat) :
    (∃ paint : Nat → Hue,Proper (thresholdInput f).1 paint ∧ FixesAnchors paint) ↔ f.Satisfiable :=
  (fixed_anchors_exact (SquareParityPadding.fromStandard_scoped _)).trans (compact_attack_exact f)

theorem threshold_input_qualifies (f : CNF Nat) : AtThreshold (thresholdInput f).1 (thresholdInput f).2 := by
  let g := compactAttack f
  have scope : PairQuotient.ScopedEdges g := SquareParityPadding.fromStandard_scoped _
  exact ⟨wrapped_scope scope,region_live _,boundary_count _,stems_count _,
    fun c => boundary_is_anchors.mpr ⟨c,rfl⟩,independent_stems _,interior_bipartite _,
    fun _ => exact_one_third,relaxed_fixed_anchors scope⟩

theorem threshold_np_hard : NPHard Q {p | AtThreshold p.1 p.2 ∧ Colourable p.1 3} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨thresholdInput,threshold_input_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (threshold_input_qualifies f)).trans (threshold_input_exact f)).symm

theorem fixed_boundary_extension_np_hard : NPHard Q {p | AtThreshold p.1 p.2 ∧
    ∃ paint : Nat → Hue,Proper p.1 paint ∧ FixesAnchors paint} := by
  refine CookLevin.SAT_npComplete.2.trans ⟨thresholdInput,threshold_input_poly,fun f => ?_⟩
  exact mem_SAT.trans ((and_iff_right (threshold_input_qualifies f)).trans (threshold_fixed_anchors_exact f)).symm

theorem nonstrict_erasure_fails :
    let input := thresholdInput [[]]
    AtThreshold input.1 input.2 ∧ ¬ Colourable input.1 3 := by
  refine ⟨threshold_input_qualifies _,?_⟩
  intro proper
  obtain ⟨paint,hit⟩ := (threshold_input_exact _).mp proper
  simp [CNF.eval_cons] at hit

theorem P_eq_NP_of_threshold_solver (solve : Graph × List Nat → Bool) (poly : ComputableInPolyTime solve Q encBool)
    (correct : ∀ p,AtThreshold p.1 p.2 → (solve p = true ↔ Colourable p.1 3)) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨solve ∘ thresholdInput,poly.comp threshold_input_poly,fun f => ?_⟩
  exact mem_SAT.trans ((correct _ (threshold_input_qualifies f)).trans (threshold_input_exact f)).symm

end CanonicalResidual.ColourApexFold.CrownSideThreshold
