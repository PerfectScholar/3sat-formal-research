import ModThreeResidueBoundaryAlias

/-! Interpret repeated coordinates directly, so contracting a triple
to one or two variables does not generate a Boolean auxiliary packet. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3500000
set_option maxRecDepth 20600

def pairRows (x y : Nat) (p : F) : CNF Nat :=
  if p == 0 then [[(x,true),(y,true)],[(x,false),(y,false)]]
  else if p == 1 then [[(x,true),(y,false)]]
  else [[(x,false),(y,true)]]

def trivial (p : F) : CNF Nat := if p == 0 then [[]] else []

def pickPort (c : Cell) (i : Fin 3) : Nat :=
  if i == 0 then c.x else if i == 1 then c.y else c.z

def ordinary (c : Cell) : CNF Nat := (source c.pole).relabel (pickPort c)

def emit (c : Cell) : CNF Nat :=
  if c.x == c.y then
    if c.x == c.z then trivial c.pole else pairRows c.x c.z c.pole
  else if c.x == c.z then pairRows c.x c.y c.pole
  else if c.y == c.z then pairRows c.y c.x c.pole
  else ordinary c

def residual (cs : List Cell) : CNF Nat := (normalize cs).flatMap emit

def narrow (f : CNF Nat) : Bool := f.all fun c => Decidable.decide (c.length ≤ 2)

def decideBinary (f : CNF Nat) : Option Bool := if narrow f then some (TwoSAT.solve f) else none

def solve (cs : List Cell) : Option Bool := decideBinary (residual cs)

private theorem field_cases : ∀ p : F,p = 0 ∨ p = 1 ∨ p = 2 := by decide +kernel

theorem pair_exact (x y : Nat) (p : F) (a : Nat → Bool) :
    (pairRows x y p).eval a = true ↔ Allowed p (a x) (a x) (a y) := by
  have h20 : (2 : F) ≠ 0 := by decide +kernel
  have h21 : (2 : F) ≠ 1 := by decide +kernel
  rcases field_cases p with rfl | rfl | rfl <;>
    cases hx : a x <;> cases hy : a y <;>
    simp [pairRows,Allowed,hx,hy,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,bit,h20,h21] <;>
    decide +kernel

theorem trivial_exact (p : F) (a : Nat → Bool) (x : Nat) :
    (trivial p).eval a = true ↔ Allowed p (a x) (a x) (a x) := by
  have h20 : (2 : F) ≠ 0 := by decide +kernel
  rcases field_cases p with rfl | rfl | rfl <;>
    cases hx : a x <;>
    simp [trivial,Allowed,CNF.eval_cons,Clause.eval_nil,bit,h20] <;>
    decide +kernel

theorem ordinary_exact (c : Cell) (a : Nat → Bool) :
    (ordinary c).eval a = true ↔ Holds c a := by
  unfold ordinary Holds
  rw [CNF.eval_relabel,source_exact]
  rfl

theorem emit_exact (c : Cell) (a : Nat → Bool) : (emit c).eval a = true ↔ Holds c a := by
  by_cases xy : c.x = c.y
  · by_cases xz : c.x = c.z
    · have yz := xy.symm.trans xz
      simpa [emit,xy,yz,Holds] using trivial_exact c.pole a c.z
    · have yz : c.y ≠ c.z := fun h => xz (xy.trans h)
      simpa [emit,xy,yz,Holds] using pair_exact c.y c.z c.pole a
  · by_cases xz : c.x = c.z
    · have zy : c.z ≠ c.y := fun h => xy (xz.trans h)
      simpa [emit,xz,zy,Holds,Allowed,add_assoc,add_left_comm,add_comm] using
        pair_exact c.z c.y c.pole a
    · by_cases yz : c.y = c.z
      · simpa [emit,xy,xz,yz,Holds,Allowed,add_assoc,add_left_comm,add_comm] using
          pair_exact c.z c.x c.pole a
      · simpa [emit,xy,xz,yz] using ordinary_exact c a

theorem emit_thin {c : Cell} (overlap : c.x = c.y ∨ c.x = c.z ∨ c.y = c.z) :
    ∀ r ∈ emit c,r.length ≤ 2 := by
  have local2 (x y : Nat) (p : F) : ∀ r ∈ pairRows x y p,r.length ≤ 2 := by
    intro r hr
    unfold pairRows at hr
    split at hr
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> exact Nat.le_refl 2
    · split at hr <;>
        simp only [List.mem_singleton] at hr <;> subst r <;> exact Nat.le_refl 2
  have local0 (p : F) : ∀ r ∈ trivial p,r.length ≤ 2 := by
    intro r hr
    unfold trivial at hr
    split at hr
    · obtain rfl := List.mem_singleton.mp hr
      decide
    · simp at hr
  unfold emit
  split
  · split
    · exact local0 _
    · exact local2 c.x c.z c.pole
  · split
    · exact local2 c.x c.y c.pole
    · split
      · exact local2 c.y c.x c.pole
      · rename_i hxy hxz hyz
        exact (overlap.elim (fun h => hxy (beq_iff_eq.mpr h)) (fun h =>
          h.elim (fun h => hxz (beq_iff_eq.mpr h)) (fun h => hyz (beq_iff_eq.mpr h)))).elim

theorem paired_emits_nothing {cs : List Cell} {c d : Cell} (hc : c ∈ cs) (hd : d ∈ cs)
    (same : matched c d = true) : emit (remap (frame cs) c) = [] := by
  obtain ⟨xy,xz⟩ := matched_contracted hc hd same
  have nonzero : (remap (frame cs) c).pole ≠ 0 := matched_nonzero (c := c) same
  have yz := xy.symm.trans xz
  simp [emit,xy,yz,trivial,nonzero]

theorem residual_exact (cs : List Cell) (a : Nat → Bool) :
    (residual cs).eval a = true ↔ Models cs (a ∘ fun i => root (frame cs,i)) := by
  unfold residual
  rw [CNF.eval_flatMap_eq_true_iff,← normalize_exact]
  exact forall₂_congr fun c _ => emit_exact c a

theorem residual_sat (cs : List Cell) : (residual cs).Satisfiable ↔ ∃ a : Nat → Bool,Models cs a := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨_,(residual_exact cs a).mp model⟩
  · rintro ⟨a,model⟩
    refine ⟨a,(residual_exact cs a).mpr ?_⟩
    have same : a ∘ (fun i => root (frame cs,i)) = a := funext (root_semantics (core_sound model))
    rwa [same]

theorem residual_thin {cs : List Cell}
    (condition : ∀ c ∈ normalize cs,c.x = c.y ∨ c.x = c.z ∨ c.y = c.z) :
    ∀ r ∈ residual cs,r.length ≤ 2 := by
  intro r used
  obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp used
  exact emit_thin (condition c hc) r hr

theorem solve_available (cs : List Cell) :
    (solve cs).isSome = true ↔ ∀ r ∈ residual cs,r.length ≤ 2 := by
  have check : narrow (residual cs) = true ↔ ∀ r ∈ residual cs,r.length ≤ 2 := by
    simp [narrow,List.all_eq_true]
  cases hn : narrow (residual cs) <;> simp [solve,decideBinary,← check,hn]

theorem solve_exact {cs : List Cell} {v : Bool} (found : solve cs = some v) :
    v = true ↔ ∃ a : Nat → Bool,accepts cs a := by
  have available : (solve cs).isSome = true := by simp [found]
  have thin := (solve_available cs).mp available
  have good : narrow (residual cs) = true :=
    List.all_eq_true.mpr (fun r used => decide_eq_true (thin r used))
  have outcome : TwoSAT.solve (residual cs) = v := by simpa [solve,decideBinary,good] using found
  rw [← outcome,TwoSAT.solve_eq_true_iff,and_iff_right thin,residual_sat]
  exact exists_congr (models_accepts cs)

theorem solve_assembled_exact {n : Nat} {cs : List Cell} (valid : Valid n cs) {v : Bool}
    (found : solve cs = some v) : v = true ↔ (assemble n cs).OneSatisfiable :=
  (solve_exact found).trans (assembled_exact valid).symm

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias
