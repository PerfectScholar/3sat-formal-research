
import ConflictFanoutGraph
import DirectNormalizedGeometry

namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL Cslib.Complexity ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit SemanticSupport

def name (v : Vertex) : Nat := Nat.pair v.1 v.2

theorem name_injective : Function.Injective name := by
  intro x y eq
  exact Prod.ext (Nat.pair_eq_pair.mp eq).1 (Nat.pair_eq_pair.mp eq).2

def named (g : Instance Vertex) : Instance Nat :=
  (g.1.map (List.map name),g.2.map (fun e => (name e.1,name e.2)))

theorem named_eval (g : Instance Vertex) (a : Nat → Bool) :
    (Meets a (named g).1 ∧ Independent a (named g).2) ↔
      (Meets (a ∘ name) g.1 ∧ Independent (a ∘ name) g.2) := by
  apply and_congr
  · simp only [Meets,named,List.forall_mem_map]
    constructor
    · intro h row hr
      obtain ⟨n,hn,on⟩ := h row hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hn
      exact ⟨v,hv,on⟩
    · intro h row hr
      obtain ⟨v,hv,on⟩ := h row hr
      exact ⟨name v,List.mem_map_of_mem hv,on⟩
  · simp only [Independent,named,List.forall_mem_map,Function.comp_apply]

theorem named_has (g : Instance Vertex) : HasTransversal (named g) ↔ HasTransversal g := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a ∘ name,(named_eval g a).mp h⟩
  · rintro ⟨sel,h⟩
    refine ⟨sel ∘ Nat.unpair,(named_eval g _).mpr ?_⟩
    have same : (sel ∘ Nat.unpair) ∘ name = sel := by
      funext v
      simp [Function.comp_def,name,Nat.unpair_pair]
    rwa [same]

theorem named_nodup {g : Instance Vertex} (unique : g.1.flatten.Nodup) :
    (named g).1.flatten.Nodup := by
  change (g.1.map (List.map name)).flatten.Nodup
  rw [← List.map_flatten]
  exact unique.map name_injective

theorem named_width {g : Instance Vertex} (width : ∀ row ∈ g.1, row.length ≤ 3) :
    ∀ row ∈ (named g).1, row.length ≤ 3 := by
  intro r used
  obtain ⟨row,seen,rfl⟩ := List.mem_map.mp used
  simpa using width row seen

theorem named_noLoops {g : Instance Vertex} (noLoops : ∀ e ∈ g.2, e.1 ≠ e.2) :
    ∀ e ∈ (named g).2, e.1 ≠ e.2 := by
  intro e used
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp used
  exact fun eq => noLoops r seen (name_injective eq)

theorem model_on_options (g : Instance Vertex) (noLoops : ∀ e ∈ g.2, e.1 ≠ e.2)
    (sel : Vertex → Bool) :
    Meets sel g.1 ∧ Independent sel g.2 ↔
      ∃ w : Nat → Bool, (∀ v, name v < baseOf (named g) → w (name v) = sel v) ∧
        (compiled (named g)).eval w = true := by
  let a := sel ∘ Nat.unpair
  have same : a ∘ name = sel := by
    funext v
    simp [a,Function.comp_def,name,Nat.unpair_pair]
  rw [← same, ← named_eval g a, projection (named g) (named_noLoops noLoops) a]
  constructor
  · rintro ⟨w,agree,yes⟩
    refine ⟨w,fun v h => ?_,yes⟩
    simpa [a,name,Function.comp_def,Nat.unpair_pair] using agree (name v) h
  · rintro ⟨w,agree,yes⟩
    refine ⟨w,fun v h => ?_,yes⟩
    have uniform : name (Nat.unpair v) = v := Nat.pair_unpair v
    have held := agree (Nat.unpair v) (uniform.symm ▸ h)
    exact uniform ▸ held

theorem direct_noLoops (f : CNF Nat) : ∀ e ∈ (directGraph f).2, e.1 ≠ e.2 := by
  intro e he eq
  obtain ⟨_,_,_,_,lt,_⟩ := graph_edge_iff.mp
    (show (e.1,e.2) ∈ (directGraph f).2 from he)
  exact (Nat.ne_of_lt lt) (congrArg Prod.fst eq)

def input (f : CNF Nat) : Input := labeled (compiled (named (directGraph f)))

theorem fixed_shape {f : CNF Nat} (fixed : ChoiceLearning.Fixed 1 f) :
    Shape (input f) :=
  compiled_shape _ (named_width (DirectRecognition.direct_width fixed.1))
    (named_nodup (DirectRecognition.direct_partition f)) (named_noLoops (direct_noLoops f))

theorem fixed_exact (f : CNF Nat) (live : (ProjectionWidth.BinaryAffine.binaryCore f).Satisfiable) :
    HasTransversal (input f).1 ↔ f.Satisfiable :=
  (encode_exact _).trans ((compiled_sat _ (named_noLoops (direct_noLoops f))).trans
    ((named_has _).trans (direct_exact f live)))

/-- Online fallback for the structural restriction, not a uniform bound on
the cap required by the induced solver. -/
def query (cap : Nat) (f : CNF Nat) : Option Bool :=
  let g := ChoiceLearning.prepareThree 1 f
  if DirectRecognition.blockedBase g then some false
  else HallProbe.Induced.solveTrim cap (input g)

theorem query_sound {f : CNF Nat} {cap : Nat} {b : Bool} (hit : query cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  let g := ChoiceLearning.prepareThree 1 f
  have via := ChoiceLearning.prepareThree_exact 1 f
  apply Iff.trans _ via
  change b = true ↔ g.Satisfiable
  by_cases guard : DirectRecognition.blockedBase g = true
  · have flag : b = false := by simpa [query,g,guard] using hit.symm
    have off := (DirectRecognition.base_blocked_iff g).mp guard
    have no : ¬ g.Satisfiable := by
      rintro ⟨a,yes⟩
      exact off ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mp hr).1⟩
    simp [flag,no]
  · have live : (ProjectionWidth.BinaryAffine.binaryCore g).Satisfiable := by
      classical
      by_contra h
      exact guard ((DirectRecognition.base_blocked_iff g).mpr h)
    have shape := fixed_shape (ChoiceLearning.prepareThree_fixed 1 f)
    have passed : HallProbe.Induced.solveTrim cap (input g) = some b := by
      simpa [query,g,guard] using hit
    rw [HallProbe.Induced.solveTrim_same shape,← HallProbe.solve_same shape] at passed
    exact (HallProbe.solve_exact shape passed).trans (fixed_exact g live)

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.model_on_options
#print axioms CanonicalResidual.Coverage.ConflictFanout.fixed_shape
#print axioms CanonicalResidual.Coverage.ConflictFanout.query_sound

