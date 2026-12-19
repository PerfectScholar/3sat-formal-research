import ResidualScopeAffineSamplesNative
import DirectRecognitionNative

/-! A two-row escape from the frozen #407 plus direct #374 cap-zero portfolio. -/
namespace CanonicalResidual.Coverage.Scope407DoubleDecline

open Cslib.Logic.PL ProjectionWidth SemanticSupport
open ConflictTransversal ConflictTransversal.ClassRelaxation
open PhaseJoin.Cofactor.HornBlock ProjectionWidth.ChoiceBipartite.SideProjection

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def negative (u v : Nat) : Clause Nat := [(u,false),(v,false)]
def base : CNF Nat := [(0,3),(0,4),(1,3),(1,4),(2,5)].map (fun (u,v) => negative u v)
def rows : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)]]
def witness : CNF Nat := base ++ rows

/-- Same raw CNF on both routes, with no intervening rewrite. -/
def portfolio (f : CNF Nat) : Option Bool :=
  (ScopeAffineSamples.run f).orElse (fun _ => DirectRecognition.solve 0 f)

section
open BinaryAffine (Lit binaryCore boundary summary blocked)

private theorem core_eq : binaryCore witness = base := by decide +kernel
private theorem remaining_eq : ChoicePath.remaining witness = rows := by decide +kernel
private def palette : List Lit := (List.range 6).map (fun v => (v,true))
private abbrev table := summary (binaryCore witness) (boundary witness)

attribute [local irreducible] BinaryAffine.summary

private theorem blocked_exact {pins : List Lit} (inScope : pins ⊆ palette) :
    blocked table pins = true ↔
      ¬ ∃ a : Nat → Bool, (binaryCore witness).eval a = true ∧ BoundaryStates.Fits a pins := by
  have ok : palette.all (fun l => (boundary witness).contains (Unate.flip l)) = true := by decide +kernel
  exact BinaryAffine.summary_blocks_iff (BinaryAffine.binaryCore_width witness) (fun l h =>
    List.contains_iff_mem.mp (List.all_eq_true.mp ok l (inScope h)))

private theorem option_live {l : Lit} (inScope : l ∈ palette) :
    ChoicePath.live (table, []) l = true := by
  have all : palette.all (fun p => (binaryCore witness).eval (fun v => v == p.1) && p.2) = true :=
    by decide +kernel
  have ⟨binary,pol⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all l inScope)
  have fit : BoundaryStates.Fits (fun v => v == l.1) [l] := by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    simpa only [beq_self_eq_true] using pol.symm
  have scoped : [l] ⊆ palette := by
    intro k hk
    obtain rfl := List.mem_singleton.mp hk
    exact inScope
  have ok : blocked table [l] = false := Bool.eq_false_iff.mpr (fun h =>
    (blocked_exact scoped).mp h ⟨_,binary,fit⟩)
  simp only [ChoicePath.live, ok, Bool.not_false]

private theorem actual_graph : directGraph witness = graphWith table rows := by
  have inScope : rows.all (fun r => r.all palette.contains) = true := by decide +kernel
  have trim : PinnedChoices.trim table [] rows = rows := by
    unfold PinnedChoices.trim
    calc
      _ = rows.map id := by
        apply List.map_congr_left
        intro r hr
        apply List.filter_eq_self.mpr
        intro l hl
        exact option_live (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp inScope r hr) l hl))
      _ = rows := by simp
  change graphWith table (PinnedChoices.trim table [] (ChoicePath.remaining witness)) = _
  rw [remaining_eq, trim]

private theorem option_edge {a b : Vertex} {u v : Nat}
    (aSlot : actual rows a = some (u,true)) (bSlot : actual rows b = some (v,true))
    (asc : a.1 < b.1) (pn : [(u,true),(v,true)] ⊆ palette) (nc : negative u v ∈ base) :
    Adjacent (directGraph witness).2 a b := by
  have present : negative u v ∈ binaryCore witness := by rw [core_eq]; exact nc
  have bad : blocked table [(u,true),(v,true)] = true := (blocked_exact pn).mpr (by
    rintro ⟨m, live, fits⟩
    have hit := (CNF.eval_eq_true_iff ..).mp live (negative u v) present
    have hu := fits (u,true) (by simp)
    have hv := fits (v,true) (by simp)
    simp [negative,Clause.eval_cons,Literal.eval,hu,hv] at hit)
  have no : ChoicePath.compatible table (u,true) (v,true) = false := by
    simp only [ChoicePath.compatible, bad, Bool.not_true]
  rw [actual_graph]
  exact Or.inl (graph_edge_iff.mpr ⟨_,_,aSlot,bSlot,asc,no⟩)

theorem square_edges :
    Adjacent (directGraph witness).2 (0,0) (1,0) ∧
    Adjacent (directGraph witness).2 (0,0) (1,1) ∧
    Adjacent (directGraph witness).2 (0,1) (1,0) ∧
    Adjacent (directGraph witness).2 (0,1) (1,1) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine option_edge (u := 0) (v := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · refine option_edge (u := 0) (v := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · refine option_edge (u := 1) (v := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel
  · refine option_edge (u := 1) (v := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
    intro l used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl <;> decide +kernel

private def path : Fin 4 → Vertex := ![(0,0),(1,0),(0,1),(1,1)]

private theorem path_injective : Function.Injective path := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The square contains a four-vertex path, so no labeling of this exact
direct graph is a Shape, independently of the deficit cap. -/
theorem no_direct_shape :
    ¬ ∃ ls : Labels, Shape (directGraph witness,ls) := by
  rintro ⟨ls,h⟩
  obtain ⟨ab,_,cb,cd⟩ := square_edges
  exact DirectShape.no_four_vertex_path h path path_injective ab
    (cb.elim Or.inr Or.inl) cd

private theorem binary_live : DirectRecognition.blockedBase witness = false :=
  Bool.eq_false_iff.mpr (fun h => ((DirectRecognition.base_blocked_iff witness).mp h)
    ⟨fun _ => false, by decide +kernel⟩)

theorem direct_none (cap : Nat) : DirectRecognition.solve cap witness = none := by
  have no := (DirectRecognition.none_iff _).mpr no_direct_shape
  simp only [DirectRecognition.solve, binary_live, Bool.false_eq_true, ite_false, no, Option.bind_none]

end

end CanonicalResidual.Coverage.Scope407DoubleDecline

