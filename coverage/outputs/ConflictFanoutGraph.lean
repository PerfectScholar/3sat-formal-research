
import ConflictFanoutBounds

namespace CanonicalResidual.Coverage.ConflictFanout

open Cslib.Logic.PL ConflictTransversal ConflictTransversal.ClassRelaxation

def portRows (g : Instance Nat) : CNF Nat := g.1.map (fun row => row.map (·,true))
def originalNames (g : Instance Nat) : List Nat := g.1.flatten ++ g.2.flatMap (fun e => [e.1,e.2])
def baseOf (g : Instance Nat) : Nat := (originalNames g).foldr max 0 + 1
def compiled (g : Instance Nat) : CNF Nat := portRows g ++ route (baseOf g) id g.2

theorem port_vars (g : Instance Nat) : (portRows g).vars = g.1.flatten := by
  unfold CNF.vars portRows
  rw [List.map_flatten,List.map_map]
  have e : (fun (row : List Nat) => List.map Prod.fst (row.map (·,true))) = id := by
    funext r
    simp [List.map_map,Function.comp_def]
  rw [show (List.map Prod.fst ∘ List.map (fun v : Nat => (v,true))) =
      (fun row => List.map Prod.fst (row.map (·,true))) from rfl,e,List.map_id]

private theorem maximum_old {xs : List Nat} {v : Nat} (present : v ∈ xs) :
    v < xs.foldr max 0 + 1 := by
  induction xs with
  | nil => cases present
  | cons x xs ih =>
    change v < max x (xs.foldr max 0) + 1
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · have h := ih later
      have j := Nat.le_max_right x (xs.foldr max 0)
      omega

theorem port_old (g : Instance Nat) {v : Nat} (seen : v ∈ g.1.flatten) : v < baseOf g :=
  maximum_old (List.mem_append_left _ seen)

theorem edge_scoped (g : Instance Nat) (noLoops : ∀ e ∈ g.2, e.1 ≠ e.2) :
    Scoped (baseOf g) g.2 := by
  intro e he
  have lit (v : Nat) (hv : v ∈ [e.1,e.2]) : v < baseOf g :=
    maximum_old (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hv⟩))
  exact ⟨lit _ (by simp),lit _ (by simp),noLoops e he⟩

theorem port_exact (g : Instance Nat) (a : Nat → Bool) :
    (portRows g).eval a = true ↔ Meets a g.1 := by
  constructor
  · intro model row used
    have inP : (row.map (·,true)) ∈ portRows g := List.mem_map_of_mem used
    have holds := (CNF.eval_eq_true_iff ..).mp model _ inP
    obtain ⟨l,here,yes⟩ := (Clause.eval_eq_true_iff ..).mp holds
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp here
    exact ⟨v,hv,by simpa using yes⟩
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have inP : r ∈ g.1.map (List.map (fun v : Nat => (v,true))) := used
    obtain ⟨row,inRow,rfl⟩ := List.mem_map.mp inP
    obtain ⟨v,hv,yes⟩ := model row inRow
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),List.mem_map_of_mem hv,by simpa using yes⟩

theorem projection (g : Instance Nat) (loops : ∀ e ∈ g.2, e.1 ≠ e.2) (a : Nat → Bool) :
    (Meets a g.1 ∧ Independent a g.2) ↔
      ∃ w : Nat → Bool, (∀ v < baseOf g, w v = a v) ∧ (compiled g).eval w = true := by
  have matchOpen : Old (baseOf g) (baseOf g) id := fun _ h => h
  constructor
  · rintro ⟨yes,indep⟩
    obtain ⟨w,same,rel⟩ := forward (edge_scoped g loops) matchOpen (fun _ _ => rfl) indep
    refine ⟨w,same,?_⟩
    rw [compiled,CNF.eval_append,Bool.and_eq_true]
    have keep : (portRows g).eval w = (portRows g).eval a := CNF.eval_congr (fun v hv =>
      same _ (port_old g (port_vars g ▸ hv)))
    exact ⟨keep.trans ((port_exact g a).mpr yes),rel⟩
  · rintro ⟨w,same,model⟩
    rw [compiled,CNF.eval_append,Bool.and_eq_true] at model
    have keep : (portRows g).eval w = (portRows g).eval a := CNF.eval_congr (fun v hv =>
      same _ (port_old g (port_vars g ▸ hv)))
    have live : Carries (baseOf g) a w id := fun v hv yes => (same v hv).trans yes
    exact ⟨(port_exact g a).mp (keep.symm.trans model.1),backward (edge_scoped g loops) live model.2⟩

theorem route_length (b : Nat) (t : Tails) (es : List Edge) :
    (route b t es).length = 3 * es.length := by
  induction es generalizing b t with
  | nil => rfl
  | cons e es ih => simp [route,stepRows,ih]; omega

theorem generated_rows (g : Instance Nat) :
    (compiled g).length = g.1.length + 3*g.2.length := by
  simp [compiled,portRows,route_length]

theorem retains_rows (g : Instance Nat) :
    (compiled g).take g.1.length = portRows g := by
  have same : (portRows g).length = g.1.length := by simp [portRows]
  rw [← same]
  simp [compiled]

theorem route_width (b : Nat) (t : Tails) (es : List Edge) :
    ∀ r ∈ route b t es, r.length = 2 := by
  induction es generalizing b t with
  | nil => simp [route]
  | cons e es ih =>
    intro r hr
    rcases List.mem_append.mp hr with left | right
    · simp only [stepRows,List.mem_cons,List.not_mem_nil,or_false] at left
      rcases left with rfl | rfl | rfl <;> rfl
    · exact ih _ _ r right

theorem compiled_shape (g : Instance Nat)
    (width : ∀ row ∈ g.1, row.length ≤ 3) (unique : g.1.flatten.Nodup)
    (loops : ∀ e ∈ g.2, e.1 ≠ e.2) : Shape (labeled (compiled g)) := by
  apply labeled_shape
  · intro row hr
    have parts : row ∈ portRows g ++ route (baseOf g) id g.2 := hr
    rcases List.mem_append.mp parts with before | after
    · have membership : row ∈ g.1.map (List.map (fun v : Nat => (v,true))) := before
      obtain ⟨r,seen,eq⟩ := List.mem_map.mp membership
      rw [← eq,List.length_map]
      exact width r seen
    · rw [route_width _ _ _ row after]
      decide
  · obtain ⟨any,old,_⟩ := occurrence (edge_scoped g loops)
      (show Old (baseOf g) (baseOf g) id from fun _ h => h)
      (show Separate (baseOf g) id from fun _ _ _ _ h => h)
    intro v
    rw [compiled,CNF.vars_append,List.count_append,port_vars]
    by_cases h : v < baseOf g
    · have e := List.nodup_iff_count_le_one.mp unique v
      have n := old v h
      omega
    · have none : v ∉ g.1.flatten := fun p => h (port_old _ p)
      rw [List.count_eq_zero.mpr none,Nat.zero_add]
      exact any v

theorem compiled_sat (g : Instance Nat) (loops : ∀ e ∈ g.2, e.1 ≠ e.2) :
    (compiled g).Satisfiable ↔ HasTransversal g := by
  constructor
  · rintro ⟨w,yes⟩
    exact ⟨w,(projection g loops w).mpr ⟨w,fun _ _ => rfl,yes⟩⟩
  · rintro ⟨sel,yes⟩
    obtain ⟨w,_,held⟩ := (projection g loops sel).mp yes
    exact ⟨w,held⟩

end CanonicalResidual.Coverage.ConflictFanout

#print axioms CanonicalResidual.Coverage.ConflictFanout.projection
#print axioms CanonicalResidual.Coverage.ConflictFanout.compiled_shape


