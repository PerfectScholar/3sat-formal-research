import ResidualColourPalettePathsRelabelDiscovery
import ResidualColourPalettePathsRelabelQuotient
import ResidualColourPalettePathsCoverage
import ResidualColourPalettePathsNative
import ResidualColourPairedRetractionRecoveryThreshold

namespace CanonicalResidual.ColourApexFold.PalettePaths

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open TerminalPadding.PairBank.Choice

private abbrev EncGraph := encPair (encList encNat) (encList (encPair encNat encNat))
private abbrev EncTrial := encOption EncGraph
private abbrev EncVerdict := encOption encBool

def condenseRegularized (g : Graph) : Option Graph := tryCondense (PairedRetraction.strip g)

theorem condense_regularized_exact {g out : Graph} (hit : condenseRegularized g = some out) :
    Colourable out 3 ↔ Colourable g 3 :=
  (try_condense_exact hit).trans (PairedRetraction.strip_exact g)

theorem condense_regularized_poly : ComputableInPolyTime condenseRegularized EncGraph EncTrial :=
  try_condense_poly.comp PairedRetraction.strip_poly

theorem stripped_image (f : CNF Nat) :
    ∃ move, AdjacencyImage (CrownSideThreshold.thresholdInput f).1 (PairedRetraction.strippedObserved f) move := by
  obtain ⟨move,unique,names,edges⟩ := PairedRetraction.Regularized.observed_source_recovered f
  exact ⟨move,⟨unique,names,edges⟩⟩

theorem regularized_condenses (f : CNF Nat) : ∃ out,
    condenseRegularized (CrownSideRegularize.observedInput f).1 = some out ∧
    out.1.length < (PairedRetraction.strippedObserved f).1.length ∧ (Colourable out 3 ↔ f.Satisfiable) := by
  obtain ⟨source,sourceHit⟩ := threshold_condenses f
  obtain ⟨move,shape⟩ := stripped_image f
  obtain ⟨_,q,_,_,_,_,_,hit⟩ := condense_image shape sourceHit
  exact ⟨reduced q,hit,try_condense_progress hit,
    (try_condense_exact hit).trans (PairedRetraction.stripped_observed_exact f)⟩

theorem regularized_two_decreases (f : CNF Nat) : ∃ out,
    condenseRegularized (CrownSideRegularize.observedInput f).1 = some out ∧
    out.1.length < (PairedRetraction.strippedObserved f).1.length ∧
    (PairedRetraction.strippedObserved f).1.length < (CrownSideRegularize.observedInput f).1.1.length := by
  obtain ⟨out,hit,smaller,_⟩ := regularized_condenses f
  exact ⟨out,hit,smaller,PairedRetraction.Regularized.observed_strictly_smaller f⟩

theorem regularized_quotient_renames (f : CNF Nat) {out : Graph}
    (hit : condenseRegularized (CrownSideRegularize.observedInput f).1 = some out) :
    ∃ canonical,tryCondense (CrownSideThreshold.thresholdInput f).1 = some canonical ∧
      ∃ code,TileKeys.Renames canonical out code := by
  obtain ⟨canonical,first⟩ := threshold_condenses f
  obtain ⟨label,img⟩ := stripped_image f
  obtain ⟨p,q,_,aligned,oldReady,_,sourceEq,folded⟩ := condense_image img first
  have resultEq : reduced q = out := Option.some.inj (folded.symm.trans hit)
  obtain ⟨code,rename⟩ := reduced_image aligned oldReady
  exact ⟨canonical,first,code,sourceEq.symm ▸ resultEq ▸ rename⟩

open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)

set_option maxRecDepth 6000 in
attribute [local irreducible] CrownSideThreshold.wrapped compactAttack tryCondense in
theorem regularized_recovers_compact (f : CNF Nat) {out : Graph}
    (hit : condenseRegularized (CrownSideRegularize.observedInput f).1 = some out) :
    ∃ code,
      Listed code (compactAttack f).1 out.1 ∧
      (∀ a ∈ (compactAttack f).1,∀ b ∈ (compactAttack f).1,code a = code b → a = b) ∧
      (∀ a ∈ (compactAttack f).1,∀ b ∈ (compactAttack f).1,
        adjacent out (code a) (code b) = adjacent (compactAttack f) a b) := by
  obtain ⟨canonical,first,after,rename⟩ := regularized_quotient_renames f hit
  let g := compactAttack f
  have live : SAT.paletteVertex 0 ∈ g.1 := by
    unfold g compactAttack
    change SAT.paletteVertex 0 ∈ (SAT.coloringEdges f).flatMap (fun e => [e.1,e.2])
    exact List.mem_flatMap.mpr ⟨(SAT.paletteVertex 0,SAT.paletteVertex 1),List.mem_cons_self,List.mem_cons_self⟩
  have scope : PairQuotient.ScopedEdges g := by
    unfold g compactAttack
    exact SquareParityPadding.fromStandard_scoped _
  have canonicalHit : tryCondense (CrownSideThreshold.wrapped g) = some canonical := first
  obtain ⟨base,noCollision,names,edges⟩ := condense_recovers_source scope live canonicalHit
  have sourceEdge (a : Nat) (ha : a ∈ g.1) (b : Nat) (hb : b ∈ g.1) :
      (base a,base b) ∈ canonical.2 ↔ (a,b) ∈ g.2 := by
    constructor
    · intro he
      obtain ⟨⟨u,v⟩,which,eq⟩ := (edges _).mp he
      obtain ⟨hu,hv⟩ := scope _ which
      have au := noCollision a ha u hu (congrArg Prod.fst eq)
      have bv := noCollision b hb v hv (congrArg Prod.snd eq)
      exact au.symm ▸ bv.symm ▸ which
    · intro he
      exact (edges _).mpr ⟨(a,b),he,rfl⟩
  have contained (a : Nat) (ha : a ∈ g.1) : base a ∈ canonical.1 := (names _).mpr ⟨a,ha,rfl⟩
  refine ⟨after ∘ base,?_,?_,?_⟩
  · intro x
    rw [← rename.names.mem_iff,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (names y).mp hy
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨base a,contained a ha,rfl⟩
  · intro a ha b hb same
    exact noCollision a ha b hb (rename.unique _ (contained a ha) _ (contained b hb) same)
  · intro a ha b hb
    have correct : adjacent canonical (base a) (base b) = adjacent g a b :=
      Bool.eq_iff_iff.mpr (by simp only [adjacent_iff,sourceEdge a ha b hb,sourceEdge b hb a ha])
    exact (rename.edges _ (contained a ha) _ (contained b hb)).symm.trans correct

private def solveFolded (g : Graph) : Option Bool := (tryCondense g).bind PairedRetraction.solveGraph

private theorem folded_def (g : Graph) : solveFolded g = (tryCondense g).bind PairedRetraction.solveGraph := rfl

private def solvePrepared (p : Graph × Graph) : Option Bool :=
  let previous := if decide (p.2.1.length < p.1.1.length) then CrownSideRepair.solveRepairedGraph p.2 else none
  previous.orElse fun _ => (solveFolded p.1).orElse fun _ => solveFolded p.2

def solveRegularized (g : Graph) : Option Bool :=
  (CrownSideRepair.solveRepairedGraph g).orElse fun _ => solvePrepared (g,PairedRetraction.strip g)

theorem solve_regularized_order (g : Graph) :
    solveRegularized g = (PalettePaths.solveGraph g).orElse
      (fun _ => (condenseRegularized g).bind PairedRetraction.solveGraph) := by
  cases direct : CrownSideRepair.solveRepairedGraph g
  · by_cases shrunk : (PairedRetraction.strip g).1.length < g.1.length
    · cases after : CrownSideRepair.solveRepairedGraph (PairedRetraction.strip g) <;>
        cases folded : solveFolded g <;>
        simp [solveRegularized,solvePrepared,PalettePaths.solveGraph,PairedRetraction.solveGraph,
          PairedRetraction.pass,condenseRegularized,shrunk,direct,after,← folded_def,folded]
    · cases folded : solveFolded g <;>
        simp [solveRegularized,solvePrepared,PalettePaths.solveGraph,PairedRetraction.solveGraph,
          PairedRetraction.pass,condenseRegularized,shrunk,direct,← folded_def,folded]
  · simp [solveRegularized,PalettePaths.solveGraph,PairedRetraction.solveGraph,direct]

theorem solve_regularized_exact {g : Graph} {b : Bool} (hit : solveRegularized g = some b) :
    b = true ↔ Colourable g 3 := by
  rw [solve_regularized_order] at hit
  cases first : PalettePaths.solveGraph g with
  | some a =>
    have eq : a = b := by simpa [first] using hit
    exact solve_graph_exact (eq ▸ first)
  | none =>
    cases folded : condenseRegularized g with
    | none => simp [first,folded] at hit
    | some out =>
      have last : PairedRetraction.solveGraph out = some b := by simpa [first,folded] using hit
      exact (PairedRetraction.solve_graph_exact last).trans (condense_regularized_exact folded)

theorem solve_regularized_preserves {g : Graph} {b : Bool} (hit : PalettePaths.solveGraph g = some b) :
    solveRegularized g = some b := by simp [solve_regularized_order,hit]

private theorem solve_folded_poly : ComputableInPolyTime solveFolded EncGraph EncVerdict :=
  (optionElimWithInput (body := fun (_ : Graph) out => PairedRetraction.solveGraph out)
    try_condense_poly (const (encOut := EncVerdict) none)
    (PairedRetraction.solve_graph_poly.comp (snd EncGraph EncGraph))).of_enc_eq (fun g => by
      cases found : tryCondense g <;> simp [solveFolded,found])

private theorem or_else_poly {A : Type} {enc : A ↪ List Bool} {first last : A → Option Bool}
    (a : ComputableInPolyTime first enc EncVerdict) (b : ComputableInPolyTime last enc EncVerdict) :
    ComputableInPolyTime (fun p => (first p).orElse (fun _ => last p)) enc EncVerdict :=
  (optionElimWithInput (body := fun (_ : A) b => some b) a b
    ((optionSome encBool).comp (snd enc encBool))).of_enc_eq (fun p => by cases first p <;> rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList encOption in
private theorem solve_prepared_poly : ComputableInPolyTime solvePrepared (encPair EncGraph EncGraph) EncVerdict := by
  let raw := fst EncGraph EncGraph
  let peeled := snd EncGraph EncGraph
  let shrunk := binary_lt' (length_list_binary' peeled.fst') (length_list_binary' raw.fst')
  let prior := shrunk.ite (CrownSideRepair.solve_repaired_graph_poly.comp peeled) (const (encOut := EncVerdict) none)
  exact or_else_poly prior (or_else_poly (solve_folded_poly.comp raw) (solve_folded_poly.comp peeled))

attribute [local irreducible] ComputableInPolyTime encPair encList encOption in
theorem solve_regularized_poly : ComputableInPolyTime solveRegularized EncGraph EncVerdict := by
  let prepare := (id' (encIn := EncGraph)).prod PairedRetraction.strip_poly
  exact or_else_poly CrownSideRepair.solve_repaired_graph_poly (solve_prepared_poly.comp prepare)

def solveObserved (f : CNF Nat) : Option Bool := solveRegularized (CrownSideRegularize.observedInput f).1

theorem solve_observed_exact {f : CNF Nat} {b : Bool} (hit : solveObserved f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_regularized_exact hit).trans (CrownSideRegularize.observed_exact f)

set_option maxRecDepth 6000 in
attribute [local irreducible] ComputableInPolyTime encPair encList encOption CrownSideRegularize.observedInput in
theorem solve_observed_poly : ComputableInPolyTime solveObserved encCNF EncVerdict := by
  have raw : ComputableInPolyTime (fun f => (CrownSideRegularize.observedInput f).1) encCNF EncGraph :=
    (fst EncGraph encNat).comp CrownSideRegularize.observed_poly
  exact solve_regularized_poly.comp raw

theorem P_eq_NP_of_solve_observed_total (total : ∀ f : CNF Nat,∃ b,solveObserved f = some b)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let run := (fun f : CNF Nat => (solveObserved f).getD false)
  have poly : ComputableInPolyTime run encCNF encBool :=
    optionGetDWithInput solve_observed_poly (const false)
  have exact_decision (f : CNF Nat) : run f = true ↔ f.Satisfiable := by
    obtain ⟨b,hit⟩ := total f
    simpa [run,hit] using solve_observed_exact hit
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨run,poly,fun f => mem_SAT.trans (exact_decision f).symm⟩

end CanonicalResidual.ColourApexFold.PalettePaths
