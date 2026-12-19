import ResidualCNFParityEliminationMatchingBoundedComponents
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Logics.Propositional.CNF.ExactThree.ThreeOccurrence

/-! Positive triangle boards remain NP-hard with at most three live options in each
cross-triangle conflict component. All reductions use binary input encodings. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4200000
set_option maxRecDepth 11600
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R U
private abbrev E := encPair U U
private abbrev P := encParityCNF

theorem absent_poly : ComputableInPolyTime absent C (encList E) := by
  let clauseIndex := fst D U
  let position := snd D U
  let width := (length_list L).comp clauseIndex.fst'
  let outside := unary_le' width position
  have missing := filterWithInput (test := fun (d : Clause Nat × Nat) j => decide (d.1.length ≤ j))
    (const (encOut := encList U) ([0,1,2] : List Nat)) outside
  have indexed := mapWithInput (f := fun (d : Clause Nat × Nat) j => (d.2,j))
    missing (clauseIndex.snd'.prod position)
  have compute := flatMapWithInput
    (f := fun (_ : CNF Nat) (d : Clause Nat × Nat) =>
      ([0,1,2].filter fun j => decide (d.1.length ≤ j)).map (d.2,·))
    (zipIdx R) (indexed.comp (snd C D))
  exact compute.of_enc_eq (fun _ => by unfold absent; rfl)

theorem guarded_poly : ComputableInPolyTime guarded C P := by
  have unitRow : ComputableInPolyTime forceHigh E encParityRow :=
    cons' (support_poly.prod (const (encOut := B) true)) (const ([] : List ParityLiteral))
  exact listAppend' ((map unitRow).comp absent_poly) emit_poly

theorem split_bounds (f : CNF Nat) :
    WidthThree (toThreeSATThree f) ∧ ∀ v, (toThreeSATThree f).vars.count v ≤ 3 := by
  unfold toThreeSATThree
  split_ifs with width
  · have original : WidthThree f := by simpa [WidthThree] using width
    refine ⟨?_,?_⟩
    · intro c used
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
      simpa using CNF.width_toThreeOccurrence (by decide : 2 ≤ 3) original d hd
    · exact CNF.count_vars_relabel_le_of_injOn _ _ ThreeSATThree.numberCopy_injective.injOn
        (CNF.count_vars_toThreeOccurrence_le f)
  · constructor
    · intro c used
      simp_all
    · intro v
      simp [CNF.vars]

def boundedImage (f : CNF Nat) : ParityCNF := guarded (toThreeSATThree f)

theorem boundedImage_poly : ComputableInPolyTime boundedImage C P :=
  guarded_poly.comp computableInPolyTime_toThreeSATThree

theorem boundedImage_keeps_class (f : CNF Nat) :
    Shape (boundedImage f) ∧ ready (Fundamental.prepare (boundedImage f)) = true ∧
      SmallComponents (boundedImage f) := by
  obtain ⟨width,cap⟩ := split_bounds f
  exact ⟨guarded_shape _,guarded_ready width,guarded_small_components width cap⟩

theorem boundedImage_exact (f : CNF Nat) :
    (∃ a, parityEval (boundedImage f) a = true) ↔ f ∈ ThreeSAT := by
  have bounds := split_bounds f
  have source : (toThreeSATThree f).Satisfiable ↔ toThreeSATThree f ∈ ThreeSATThree :=
    ⟨fun yes => ⟨bounds.1,bounds.2,yes⟩,fun yes => yes.2.2⟩
  exact (guarded_sat bounds.1).trans (source.trans (mem_ThreeSATThree_toThreeSATThree_iff f))

def SmallPositive : Set ParityCNF :=
  {f | Shape f ∧ ready (Fundamental.prepare f) = true ∧ SmallComponents f ∧
    ∃ a, parityEval f a = true}

theorem smallPositive_npHard : NPHard P SmallPositive := by
  apply ThreeSAT_npHard.trans
  refine ⟨boundedImage,boundedImage_poly,fun f => ?_⟩
  obtain ⟨well,positive,small⟩ := boundedImage_keeps_class f
  exact ⟨fun yes => ⟨well,positive,small,(boundedImage_exact f).mpr yes⟩,
    fun yes => (boundedImage_exact f).mp yes.2.2.2⟩

theorem P_eq_NP_if_decides_small (solve : ParityCNF → Bool) (time : ComputableInPolyTime solve P B)
    (correct : ∀ f, Shape f → ready (Fundamental.prepare f) = true → SmallComponents f →
      (solve f = true ↔ ∃ a, parityEval f a = true))
    {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨solve ∘ boundedImage,time.comp boundedImage_poly,fun f => ?_⟩
  obtain ⟨well,positive,small⟩ := boundedImage_keeps_class f
  exact ((correct _ well positive small).trans (boundedImage_exact f)).symm

/-- The exact, distinct three-literal restriction at the same occurrence bound
supplies a satisfiable control without short-clause guards. -/
theorem exact_distinct_control {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (cap : ∀ x, f.vars.count x ≤ 3) : ∃ a, parityEval (emit f) a = true :=
  (emit_exact shape).mpr (CNF.satisfiable_of_exactThreeDistinct_of_count_le_three shape cap)

private def binaryControl : CNF Nat :=
  [[(0,true),(2,true)],[(0,true),(2,false)],[(0,false),(1,true)],
    [(1,false),(3,true)],[(1,false),(3,false)]]

theorem guarded_binary_control :
    SmallComponents (guarded binaryControl) ∧ ¬ (∃ a, parityEval (guarded binaryControl) a = true) := by
  have width : WidthThree binaryControl := by
    intro c used
    simp only [binaryControl,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl <;> decide
  have cap (v : Nat) : binaryControl.vars.count v ≤ 3 := by
    by_cases below : v < 4
    · interval_cases v <;> decide +kernel
    · have n0 : (0 : Nat) ≠ v := by omega
      have n1 : (1 : Nat) ≠ v := by omega
      have n2 : (2 : Nat) ≠ v := by omega
      have n3 : (3 : Nat) ≠ v := by omega
      simp [binaryControl,CNF.vars,n0,n1,n2,n3]
  refine ⟨guarded_small_components width cap, fun sat => ?_⟩
  obtain ⟨a,check⟩ := (guarded_sat width).mp sat
  have rowCheck (r : Clause Nat) (used : r ∈ binaryControl) : r.eval a = true :=
    (CNF.eval_eq_true_iff ..).mp check r used
  have x : a 0 = true := by
    have pos := rowCheck [(0,true),(2,true)] (by simp [binaryControl])
    have neg := rowCheck [(0,true),(2,false)] (by simp [binaryControl])
    cases hx : a 0 <;> cases hz : a 2 <;> simp [Clause.eval_cons,Literal.eval,hx,hz] at pos neg ⊢
  have y : a 1 = true := by
    have link := rowCheck [(0,false),(1,true)] (by simp [binaryControl])
    simpa [Clause.eval_cons,Literal.eval,x] using link
  have pos := rowCheck [(1,false),(3,true)] (by simp [binaryControl])
  have neg := rowCheck [(1,false),(3,false)] (by simp [binaryControl])
  cases hz : a 3 <;> simp [Clause.eval_cons,Literal.eval,y,hz] at pos neg

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded
