import AffineConditionalSyndromeCubeProjectionNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.CubeProjection

open Cslib.Logic.PL

def star : CNF Nat :=
  [[(1,true),(2,true),(3,true)],[(0,true),(2,true),(4,true)],[(0,true),(1,true),(5,true)],
   [(1,false),(2,false),(6,true)],[(0,false),(2,false),(7,true)],[(0,false),(1,false),(8,true)]]

def starEnds : Ends := (0,1,2)

def ports : List Nat := [3,4,5,6,7,8]

def starGuard : Clause Nat := ports.map (fun v => (v,true))

theorem star_width : ∀ r ∈ star, r.length ≤ 3 := by decide

theorem star_guard_admitted : starGuard ∈ guards starEnds star := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_listsUpTo.mpr ⟨by decide,by decide +kernel⟩,by decide +kernel⟩

private theorem local_witness (a : Nat → Bool) (v : Nat) (hv : v ∈ ports) (bit : a v = true) :
    ∃ b : Nat → Bool, (∀ w ∉ names starEnds, b w = a w) ∧ star.eval b = true := by
  have build (p : CubeCost.Point) (yes : star.eval (read starEnds p a) = true) :
      ∃ b : Nat → Bool, (∀ w ∉ names starEnds, b w = a w) ∧ star.eval b = true :=
    ⟨read starEnds p a,fun w hw => read_off _ _ _ _ hw,yes⟩
  have which : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by simpa [ports] using hv
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl
  · exact build (true,false,false) (by simp [star,read,starEnds,Clause.eval_cons,CNF.eval_cons,Literal.eval,bit])
  · exact build (false,true,false) (by simp [star,read,starEnds,Clause.eval_cons,CNF.eval_cons,Literal.eval,bit])
  · exact build (false,false,true) (by simp [star,read,starEnds,Clause.eval_cons,CNF.eval_cons,Literal.eval,bit])
  · exact build (false,true,true) (by simp [star,read,starEnds,Clause.eval_cons,CNF.eval_cons,Literal.eval,bit])
  · exact build (true,false,true) (by simp [star,read,starEnds,Clause.eval_cons,CNF.eval_cons,Literal.eval,bit])
  · exact build (true,true,false) (by simp [star,read,starEnds,Clause.eval_cons,CNF.eval_cons,Literal.eval,bit])

theorem star_project (a : Nat → Bool) :
    (project starEnds star).eval a = true ↔ ∃ v ∈ ports, a v = true := by
  have different : Distinct starEnds := by simp [starEnds,Distinct]
  constructor
  · intro good
    have member : starGuard ∈ project starEnds star := List.mem_append_right _ star_guard_admitted
    obtain ⟨l,hl,h⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp good _ member)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact ⟨v,hv,h⟩
  · rintro ⟨v,hv,yes⟩
    exact (project_exact different star_width a).mpr (local_witness a v hv yes)

theorem six_necessary (g : CNF Nat)
    (equiv : ∀ a : Nat → Bool, g.eval a = true ↔ (project starEnds star).eval a = true) :
    ∃ c ∈ g, 6 ≤ c.length := by
  classical
  have noModel : ¬ g.eval (fun _ => false) = true := by
    intro good
    obtain ⟨v,_,bad⟩ := (star_project _).mp ((equiv _).mp good)
    contradiction
  have fails : ∃ c ∈ g, ¬ c.eval (fun _ => false) = true := by
    by_contra all
    apply noModel
    exact (CNF.eval_eq_true_iff ..).mpr (fun c hc => by by_contra off; exact all ⟨c,hc,off⟩)
  obtain ⟨c,hc,off⟩ := fails
  refine ⟨c,hc,?_⟩
  have uses (v : Nat) (hv : v ∈ ports) : v ∈ c.map Prod.fst := by
    by_contra absent
    let on (w : Nat) : Bool := w == v
    have yes : g.eval on = true := (equiv _).mpr ((star_project _).mpr ⟨v,hv,by simp [on]⟩)
    obtain ⟨l,hl,trueLit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes c hc)
    have away : l.1 ≠ v := fun eq => absent (eq ▸ List.mem_map_of_mem hl)
    have offLit : on l.1 = false := Bool.eq_false_iff.mpr (fun eq => away (beq_iff_eq.mp eq))
    exact off ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,offLit.symm.trans trueLit⟩)
  have nodup : ports.Nodup := by decide
  have sub : ports ⊆ c.map Prod.fst := fun v hv => uses v hv
  have six := nodup.length_le_of_subset sub
  simpa [ports] using six

theorem star_width_sharp :
    (∀ r ∈ project starEnds star, r.length ≤ 6) ∧ ∃ r ∈ project starEnds star, r.length = 6 := by
  refine ⟨project_width star_width,starGuard,List.mem_append_right _ star_guard_admitted,by decide⟩

def samePolarity : CNF Nat :=
  [[(0,true),(3,false)],[(0,true),(4,false)],[(0,true),(1,false),(3,true)],
   [(0,true),(2,false),(4,true)],[(3,true),(5,true)]]

theorem fixed_polarity_drops_scope :
    BoxScope.accepts [0,1,2] samePolarity.zipIdx = false ∧
      admits starEnds samePolarity (palette starEnds samePolarity) = false ∧
      fastProject starEnds samePolarity = [[(3,true),(5,true)]] := by
  decide +kernel

end BooleanWitnessAlgebra.Conditional.Syndrome.CubeProjection
