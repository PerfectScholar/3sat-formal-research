import ResidualNonGrowingPivotThreeTable
import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable

open Cslib.Logic.PL Cslib.Complexity
open ParityElimination (ParityCNF parityEval)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles

set_option maxHeartbeats 1500000

def boundaryScope (ports : List Nat) : Scope :=
  (ports.headD 0,ports.tail.headD 0,ports.tail.tail.headD 0)

def affineRows (linear : XORSAT.System) : ParityCNF :=
  linear.map fun e => [(e.vars,e.rhs)]

theorem affineRows_exact (linear : XORSAT.System) (a : Nat → Bool) :
    parityEval (affineRows linear) a = true ↔ linear.Holds a := by
  simp [parityEval,affineRows,AffineSystem.Holds,AffineEquation.Holds,ParityElimination.evalSupport,
    List.all_eq_true]

def localSummary (p : Ported) : ParityCNF :=
  if p.2.length == 3 then threeSummary p.1 (boundaryScope p.2)
  else affineRows (summarize p.1 p.2)

theorem localSummary_exact (p : Ported) (fit : p.2.length ≤ 3) (a : Nat → Bool) :
    parityEval (localSummary p) a = true ↔ ∃ w : Nat → Bool, Phase p.1 w ∧
      ∀ v ∈ p.2,w v = a v := by
  by_cases three : p.2.length = 3
  · rcases p with ⟨g,ports⟩
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp three
    simpa [localSummary,boundaryScope] using threeSummary_exact g (x,y,z) a
  · have small : p.2.length ≤ 2 := by omega
    simpa [localSummary,three,affineRows_exact] using summary_extension p.1 p.2 small a

def fit3 (pieces : List Ported) : Bool := pieces.all fun p => p.2.length ≤ 3

def joined (pieces : List Ported) : ParityCNF := pieces.flatMap localSummary

theorem joined_exact {b : Bank} (fits : fit3 (interfaces b) = true) :
    (∃ a : Nat → Bool, parityEval (joined (interfaces b)) a = true) ↔ (encode b).Satisfiable := by
  have localWidth (g : Bank) (hg : g ∈ regions b) : (exported (regions b) g).length ≤ 3 := by
    have entry : (g,exported (regions b) g) ∈ interfaces b :=
      List.mem_map.mpr ⟨g,hg,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp fits _ entry)
  have split (a : Nat → Bool) : parityEval (joined (interfaces b)) a = true ↔
      ∀ g ∈ regions b, parityEval (localSummary (g,exported (regions b) g)) a = true := by
    simp only [parityEval,joined,interfaces,List.all_eq_true,List.forall_mem_flatMap,List.forall_mem_map]
  constructor
  · rintro ⟨a,yes⟩
    have one (g : Bank) (hg : g ∈ regions b) :
        ∃ w : Nat → Bool,Phase g w ∧ ∀ v ∈ exported (regions b) g,w v = a v :=
      (localSummary_exact _ (localWidth g hg) a).mp ((split a).mp yes g hg)
    obtain ⟨c,hc⟩ := assemble one
    refine ⟨c,(encode_exact ..).mpr ?_⟩
    intro e he
    obtain ⟨g,hg,placed⟩ := region_covers he
    exact (encode_exact ..).mp (hc g hg) e placed
  · rintro ⟨a,yes⟩
    refine ⟨a,(split a).mpr ?_⟩
    intro g hg
    exact (localSummary_exact _ (localWidth g hg) a).mpr ⟨a,region_phase hg yes,fun _ _ => rfl⟩

def solvePieces (b : Bank) (pieces : List Ported) : Option Bool :=
  if fit3 pieces then (Contraction.run 1 (joined pieces)).orElse (fun _ => Interfaces.solve b)
  else Interfaces.solve b

def solve (b : Bank) : Option Bool := solvePieces b (interfaces b)

attribute [local irreducible] Contraction.run Interfaces.solve in
theorem solve_exact {b : Bank} {v : Bool} (h : solve b = some v) :
    v = true ↔ (encode b).Satisfiable := by
  by_cases width : fit3 (interfaces b) = true
  · cases found : Contraction.run 1 (joined (interfaces b)) with
    | none =>
      exact Interfaces.solve_exact (by simpa [solve,solvePieces,width,found] using h)
    | some ans =>
      have eq : ans = v := by simpa [solve,solvePieces,width,found] using h
      subst ans
      exact (Contraction.run_exact found).trans (joined_exact width)
  · exact Interfaces.solve_exact (by simpa [solve,solvePieces,width] using h)

def finish (f : CNF Nat) (b : Bank) : Option Bool :=
  (solve b).elim none fun v =>
    if v then if covered (encode b) f then some true else none else some false

def attemptCNF (f : CNF Nat) : Option Bool := finish f (extract f)

attribute [local irreducible] solve extract encode in
theorem attemptCNF_exact {f : CNF Nat} {v : Bool} (h : attemptCNF f = some v) :
    v = true ↔ f.Satisfiable := by
  unfold attemptCNF finish at h
  cases found : solve (extract f) with
  | none => rw [found,Option.elim_none] at h; cases h
  | some ans =>
    rw [found,Option.elim_some] at h
    cases ans with
    | false =>
      have verdictEq : v = false := (Option.some.inj (show some false = some v from h)).symm
      rw [verdictEq]
      constructor
      · intro absent
        exact Bool.noConfusion absent
      · rintro ⟨a,mod⟩
        exact (solve_exact found).mpr ⟨a,extract_sound f mod⟩
    | true =>
      by_cases cover : covered (encode (extract f)) f = true
      · have returned : some true = some v := by
          simpa only [cover,ite_true] using h
        rw [← Option.some.inj returned]
        constructor
        · intro _
          obtain ⟨a,mod⟩ := (solve_exact found).mp rfl
          exact ⟨a,covered_exact cover mod⟩
        · intro _
          rfl
      · have impossible : (none : Option Bool) = some v := by
          simpa only [cover,Bool.false_eq_true,ite_true,ite_false] using h
        cases impossible

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable
