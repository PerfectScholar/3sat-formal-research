import ResidualConditionalPartitionResidualRange

/-! One extra independent ternary clause guarantees that neither normalized
phase enters the binary solver. The residuals are identical even on this
restricted family, so solving one of them still suffices for arbitrary 3-SAT. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (tautology)

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

def marker : Clause Nat := [(0,true),(1,true),(2,true)]

def name (v : Nat) : Nat := v + 3

def marked (f : CNF Nat) : CNF Nat := marker :: f.relabel name

def prepared (f : CNF Nat) : Residual := compile (marked f)

theorem marked_sat (f : CNF Nat) : (marked f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,accepted⟩
    have both : (marker.eval a && (f.relabel name).eval a) = true := accepted
    exact ⟨a ∘ name,by simpa only [CNF.eval_relabel] using (Bool.and_eq_true_iff.mp both).2⟩
  · rintro ⟨a,accepted⟩
    let extension (v : Nat) : Bool := if v < 3 then true else a (v-3)
    have head : marker.eval extension = true := by
      have holds : extension 0 = true := rfl
      simp [marker,Clause.eval_cons,Literal.eval,holds]
    have tail : (f.relabel name).eval extension = true := by
      rw [CNF.eval_relabel]
      have eq : extension ∘ name = a := by
        funext v
        simp [extension,name]
      simpa only [eq] using accepted
    exact ⟨extension,by simp only [marked,CNF.eval_cons,head,tail,Bool.and_self]⟩

theorem marked_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ marked f,r.length ≤ 3 := by
  intro r used
  rcases List.mem_cons.mp used with rfl | other
  · decide
  · obtain ⟨q,present,rfl⟩ := List.mem_map.mp other
    simpa only [Clause.length_relabel] using width q present

theorem prepared_sat (f : CNF Nat) : Satisfiable (prepared f) ↔ f.Satisfiable :=
  (compile_sat (marked f)).trans (marked_sat f)

theorem prepared_diagonal (f : CNF Nat) : (prepared f).1 = (prepared f).2 := by
  rw [prepared,compile_range]

private theorem first_row (f : CNF Nat) : [(5,true),(6,true),(7,true)] ∈ (prepared f).1 := by
  rw [prepared,compile_range]
  have survives : (!tautology marker) = true := by decide
  change [(5,true),(6,true),(7,true)] ∈
    tidy (CNF.relabel exterior ((marker :: f.relabel name).filter (fun r => !tautology r)))
  rw [List.filter_cons,survives]
  exact List.mem_cons_self

theorem prepared_wide (f : CNF Nat) :
    binary (prepared f).1 = false ∧ binary (prepared f).2 = false := by
  have wrong : binary (prepared f).1 = false := by
    rw [Bool.eq_false_iff]
    intro accepted
    exact (by decide : ¬ (3 ≤ 2)) ((binary_exact _).mp accepted _ (first_row f))
  exact ⟨wrong,prepared_diagonal f ▸ wrong⟩

theorem prepared_gate_refuses (f : CNF Nat) :
    narrowOn bottleneck false (shell (marked f)) = false ∧
      narrowOn bottleneck true (shell (marked f)) = false := by
  have one (b : Bool) : narrowOn bottleneck b (shell (marked f)) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have plan := finish_valid (Rectangular.shared_partial bottleneck) b
    have claimed := (narrowOn_exact plan (shell (marked f))).mp accepted
    have same := phase_range (marked f) plan
    have wide := (prepared_wide f).1
    rw [prepared,compile_range] at wide
    rw [same] at claimed
    rw [wide] at claimed
    contradiction
  exact ⟨one false,one true⟩

theorem prepared_decider_refuses (f : CNF Nat) : decideResidual (prepared f) = none := by
  have no (g : CNF Nat) (wide : binary g = false) : TwoSAT.solve g = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have narrow := (binary_exact g).mpr ((TwoSAT.solve_eq_true_iff g).mp yes).1
    rw [wide] at narrow
    contradiction
  obtain ⟨left,right⟩ := prepared_wide f
  simp [decideResidual,left,right,no _ left,no _ right]

attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev R := encPair C C
private abbrev L := encPair N B
private abbrev RowE := encList L
private abbrev Cells := encList (encPair N (encPair N B))
private abbrev S := encPair N (encPair Cells Cells)
private abbrev K := encList N

theorem shell_poly : ComputableInPolyTime shell C C := by
  have names : ComputableInPolyTime exterior N N := binary_add' id' (const 5)
  exact listAppend' (const deficientRaw.2) (CNF.computableInPolyTime_relabel names)

theorem compile_poly : ComputableInPolyTime compile C R := by
  let imagePair := completedImages_poly.comp
    ((const (encOut := encPair S K) (bottleneck,Rectangular.shared bottleneck)).prod shell_poly)
  exact ((tidy_poly.comp (fst C C)).prod (tidy_poly.comp (snd C C))).comp imagePair

theorem marked_poly : ComputableInPolyTime marked C C := by
  have names : ComputableInPolyTime name N N := binary_add' id' (const 3)
  exact cons' (const marker) (CNF.computableInPolyTime_relabel names)

theorem prepared_poly : ComputableInPolyTime prepared C R := compile_poly.comp marked_poly

private def widthOK (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

private theorem widthOK_exact (f : CNF Nat) : widthOK f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [widthOK,List.all_eq_true]

private theorem widthOK_poly : ComputableInPolyTime widthOK C B :=
  allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3))
    (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C RowE)) (const (encOut := U) 3))

theorem P_eq_NP_of_prepared_wide_solver (solve : Residual → Bool)
    (time : ComputableInPolyTime solve R B)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) →
      (solve (prepared f) = true ↔ Satisfiable (prepared f)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨fun f => if widthOK f then solve (prepared f) else false,
    widthOK_poly.ite (time.comp prepared_poly) (const false),?_⟩
  intro f
  by_cases h : widthOK f = true
  · have kept := (widthOK_exact f).mp h
    change ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable) ↔
      (if widthOK f then solve (prepared f) else false) = true
    simp only [h,ite_true]
    have exactResult := (correct f kept).trans (prepared_sat f)
    exact ⟨fun model => exactResult.mpr model.2,fun yes => ⟨kept,exactResult.mp yes⟩⟩
  · have noWidth : ¬ (∀ r ∈ f,r.length ≤ 3) := fun w => h ((widthOK_exact f).mpr w)
    change ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable) ↔
      (if widthOK f then solve (prepared f) else false) = true
    simp [h,noWidth]

open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query)

private def replay (f : CNF Nat) : Query × Nat := (([],shell f),0)

set_option maxHeartbeats 22000000 in
theorem automatic_three_block_keeps_fixed_output :
    compactAt (replay [marker]) = some (compile [marker]) :=
  three_blocks_still_ternary.1

private def units : CNF Nat := [[(0,true)],[(1,true)]]

open CanonicalResidual.OppositeBinaryBalance.Feedback (parityRow)
open CanonicalResidual.OppositeBinaryBalance.Feedback.Ternary (frames)

set_option maxHeartbeats 25000000 in
theorem automatic_units_learn_exterior_equality :
    parityRow ((5,6),false) ∈ (frames (replay units)).1 ∧
      parityRow ((5,6),false) ∈ (frames (replay units)).2 := by
  decide +kernel

set_option maxHeartbeats 25000000 in
theorem automatic_units_change_fixed_output :
    (compactAt (replay units)).isSome = true ∧
      compactAt (replay units) ≠ some (compile units) ∧
      compactSolveAt (replay units) = some true := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range
