import ResidualColourPaletteBoundaryNative
import ResidualBinaryTorsoTwoCutEarlyNative
import CslibFrontier.Algorithms.Lean.TwoSAT

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open TerminalPadding.PairBank.Choice
open CanonicalResidual.BinaryTorsoPath.TwoCut
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CrownSideRepair (boundary)
open ClosedComponentSqueeze (assignments assignments_count)

private abbrev N := encNat
private abbrev V := encList N
private abbrev G := encPair V (encList (encPair N N))
private abbrev Tr := encPair N (encPair N N)
private abbrev F := encCNF
private abbrev Row := encList (encPair N encBool)
private abbrev Verdict := encOption encBool

def triples (xs : List Nat) : List PalettePaths.Trio :=
  xs.flatMap fun a => xs.flatMap fun b => xs.map fun c => (a,b,c)

def palettes (g : Graph) := triples g.1.dedup

theorem mem_palettes {g : Graph} {t : PalettePaths.Trio} : t ∈ palettes g ↔
    t.1 ∈ g.1 ∧ t.2.1 ∈ g.1 ∧ t.2.2 ∈ g.1 := by
  rcases t with ⟨x,y,z⟩
  simp [palettes,triples,List.mem_flatMap,eq_comm]

def discover (m k : Nat) (g : Graph) : Option (CNF Nat) :=
  (palettes g).findSome? fun t => compile m k (g,t)

theorem discover_exact {m k : Nat} {g : Graph} {f : CNF Nat} (hit : discover m k g = some f) :
    f.Satisfiable ↔ Colourable g 3 := by
  obtain ⟨t,_,found⟩ := List.exists_of_findSome?_eq_some hit
  exact compile_exact found

private theorem deny_row_width {k : Nat} {ns : List Nat} {test : List Bool → Bool} {c : Clause Nat}
    (hc : c ∈ denyRows k ns test) : c.length = ns.length := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
  simp [block]

theorem compile_width {m k : Nat} {p : Input} {f : CNF Nat} (hit : compile m k p = some f) :
    ∀ c ∈ f,c.length ≤ max 2 k := by
  unfold compile at hit
  split at hit
  next pass =>
    obtain ⟨_,sizes⟩ := Bool.and_eq_true_iff.mp pass
    have eq := Option.some.inj hit
    subst f
    intro c hc
    rcases List.mem_append.mp hc with exterior | interior
    · obtain ⟨e,_,inRow⟩ := List.mem_flatMap.mp exterior
      rw [deny_row_width inRow]
      exact ((List.length_filter_le _ _).trans (List.dedup_sublist _).length_le).trans (le_max_left 2 k)
    · obtain ⟨r,hr,inRow⟩ := List.mem_flatMap.mp interior
      have accepted := List.all_eq_true.mp sizes r hr
      have narrow : (free p (boundary p.1 r)).length ≤ k :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
      rw [deny_row_width inRow]
      exact narrow.trans (le_max_right 2 k)
  next => contradiction

theorem free_count (p : Input) (ns : List Nat) :
    (free p ns).length = ((ns.filter fun x => (pinned p x).isNone).dedup).length := by
  let repeated := ns.filter fun x => (pinned p x).isNone
  have same (x : Nat) : x ∈ free p ns ↔ x ∈ repeated.dedup := by
    simp [repeated,free]
  exact Nat.le_antisymm (((List.nodup_dedup _).filter _).length_le_of_subset (fun x => (same x).mp))
    ((List.nodup_dedup _).length_le_of_subset (fun x => (same x).mpr))

theorem boundary_assignment_savings {k : Nat} {p : Input} {ns : List Nat} (within : (free p ns).length ≤ k) :
    let repeated := ns.filter fun x => (pinned p x).isNone
    (assignments k (free p ns)).length * 2 ^ (repeated.length - (free p ns).length) = 2 ^ repeated.length := by
  dsimp only
  have small : (free p ns).length ≤ (ns.filter fun x => (pinned p x).isNone).length :=
    (free_count p ns).le.trans (List.dedup_sublist _).length_le
  rw [assignments_count within,← pow_add,Nat.add_sub_of_le small]

theorem colour_words_count (n : Nat) : (colourWords n).length = 3^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [colourWords,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.length_map,ih,pow_succ]
    omega

theorem local_candidate_budget {m k : Nat} {p : Input} {r : List Nat} (good : capacity m k p r = true) :
    (assignments k (free p (boundary p.1 r))).length * (guesses m r).length =
      2 ^ (free p (boundary p.1 r)).length * 3 ^ r.length := by
  obtain ⟨size,width⟩ := Bool.and_eq_true_iff.mp good
  rw [assignments_count (of_decide_eq_true width),guesses_exact (of_decide_eq_true size),colour_words_count]

theorem discover_complete {m k : Nat} {g : Graph} {t : PalettePaths.Trio}
    (tri : Triangle (g,t)) (fits : ∀ r ∈ pieces (g,t),capacity m k (g,t) r = true) :
    ∃ f,discover m k g = some f := by
  cases found : discover m k g with
  | none =>
    have live : t ∈ palettes g := mem_palettes.mpr
      ⟨tri.listed List.mem_cons_self,tri.listed (List.mem_cons_of_mem _ List.mem_cons_self),
        tri.listed (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    have success := List.findSome?_eq_none_iff.mp found _ live
    simp [compile,triangle_test_exact.mpr tri,List.all_eq_true.mpr fits] at success
  | some f => exact ⟨f,rfl⟩

private theorem triples_poly : ComputableInPolyTime triples V (encList Tr) := by
  let source := fst (encPair (encPair V N) N) N
  let a := source.fst'.snd'
  let b := source.snd'
  let c := snd (encPair (encPair V N) N) N
  let third := mapWithInput (f := fun (q : (List Nat × Nat) × Nat) c => (q.1.2,q.2,c))
    (fst (encPair V N) N).fst' (a.prod (b.prod c))
  let second := flatMapWithInput (f := fun (q : List Nat × Nat) b => q.1.map (fun c => (q.2,b,c)))
    (fst V N) third
  exact flatMapWithInput (f := fun (xs : List Nat) a => xs.flatMap fun b => xs.map (fun c => (a,b,c))) id' second

attribute [local irreducible] ComputableInPolyTime encPair encList encOption compile in
theorem discover_poly (m k : Nat) : ComputableInPolyTime (discover m k) G (encOption F) := by
  let seeds := triples_poly.comp ((AutarkyProfile.dedup_poly N).comp (fst V (encList (encPair N N))))
  exact findSome_poly (offer := fun g t => compile m k (g,t)) seeds (compile_poly m k)

def binaryFormula (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 2)
def solveBinary (f : CNF Nat) : Bool := (Cslib.Algorithms.Lean.TwoSAT.solveNat f).isSome
def solveSummary (f : CNF Nat) : Option Bool := if binaryFormula f then some (solveBinary f) else Early.solve f

private theorem solve_binary_eq (f : CNF Nat) : solveBinary f = TwoSAT.solve f :=
  Bool.eq_iff_iff.mpr
    ((Cslib.Algorithms.Lean.TwoSAT.isSome_solveNat_iff f).trans (TwoSAT.solve_eq_true_iff_mem f).symm)

theorem solve_summary_exact {f : CNF Nat} {b : Bool} (hit : solveSummary f = some b) :
    b = true ↔ f.Satisfiable := by
  by_cases thin : binaryFormula f = true
  · have eq : solveBinary f = b := by simpa [solveSummary,thin] using hit
    have width : ∀ c ∈ f,c.length ≤ 2 := fun c hc => of_decide_eq_true (List.all_eq_true.mp thin c hc)
    rw [← eq,solve_binary_eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact and_iff_right width
  · exact Early.solve_exact (by simpa [solveSummary,thin] using hit)

theorem solve_summary_poly : ComputableInPolyTime solveSummary F Verdict := by
  let small := binary_le' (length_list_binary' (id' (encIn := Row))) (const 2)
  let ready := allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 2)) id'
    (small.comp (snd F Row))
  let binary := TwoSAT.computableInPolyTime_solve.of_enc_eq (fun f => congrArg encBool (solve_binary_eq f))
  exact ready.ite ((optionSome encBool).comp binary) Early.solve_poly

def solveGraph (m k : Nat) (g : Graph) : Option Bool := (discover m k g).bind solveSummary

theorem solve_graph_exact {m k : Nat} {g : Graph} {a : Bool} (hit : solveGraph m k g = some a) :
    a = true ↔ Colourable g 3 := by
  cases found : discover m k g with
  | none => simp [solveGraph,found] at hit
  | some f =>
    have decides : solveSummary f = some a := by simpa [solveGraph,found] using hit
    exact (solve_summary_exact decides).trans (discover_exact found)

theorem solve_graph_total_of_binary_boundary {m k : Nat} {g : Graph} {t : PalettePaths.Trio}
    (narrow : k ≤ 2) (tri : Triangle (g,t)) (fits : ∀ r ∈ pieces (g,t),capacity m k (g,t) r = true) :
    ∃ b,solveGraph m k g = some b := by
  obtain ⟨f,built⟩ := discover_complete tri fits
  obtain ⟨t,_,summary⟩ := List.exists_of_findSome?_eq_some built
  have width c hc := (compile_width summary c hc).trans (max_le le_rfl narrow)
  have binary : binaryFormula f = true := List.all_eq_true.mpr (fun c hc => decide_eq_true (width c hc))
  exact ⟨solveBinary f,by simp [solveGraph,built,solveSummary,binary]⟩

attribute [local irreducible] ComputableInPolyTime encPair encList encOption discover in
theorem solve_graph_poly (m k : Nat) : ComputableInPolyTime (solveGraph m k) G Verdict :=
  (optionElimWithInput (body := fun (_ : Graph) f => solveSummary f) (discover_poly m k)
    (const (encOut := Verdict) none) (solve_summary_poly.comp (snd G F))).of_enc_eq (fun g => by
      cases found : discover m k g <;> simp [solveGraph,found])

def solveCoreRoute (m k : Nat) (g : Graph) : Option Bool :=
  (PalettePaths.condenseRegularized g).bind (solveGraph m k)

theorem solve_core_route_exact {m k : Nat} {g : Graph} {a : Bool} (hit : solveCoreRoute m k g = some a) :
    a = true ↔ Colourable g 3 := by
  cases found : PalettePaths.condenseRegularized g with
  | none => simp [solveCoreRoute,found] at hit
  | some h =>
    have decides : solveGraph m k h = some a := by simpa [solveCoreRoute,found] using hit
    exact (solve_graph_exact decides).trans (PalettePaths.condense_regularized_exact found)

attribute [local irreducible] ComputableInPolyTime encPair encList encOption PalettePaths.condenseRegularized in
theorem solve_core_route_poly (m k : Nat) : ComputableInPolyTime (solveCoreRoute m k) G Verdict :=
  (optionElimWithInput (body := fun (_ : Graph) q => solveGraph m k q) PalettePaths.condense_regularized_poly
    (const (encOut := Verdict) none) ((solve_graph_poly m k).comp (snd G G))).of_enc_eq (fun g => by
      cases found : PalettePaths.condenseRegularized g <;> simp [solveCoreRoute,found])

end CanonicalResidual.ColourApexFold.PaletteBoundary
