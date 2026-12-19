import ResidualPhaseJoin
import ResidualPhasePathLower

/-! Actual overlapping pair projections realize the phase-list separation. -/
namespace CanonicalResidual.PhaseJoin.PathFixture

open Cslib.Logic.PL
open PhaseProfiles.PathLower (Cover Local Path)

def selector (n : Nat) (i : Fin n) : Nat := n+1+2*i.val
def marker (n : Nat) (i : Fin n) : Nat := n+2+2*i.val

def query (n : Nat) (i : Fin n) : PairProjection.Input :=
  ([[(selector n i,false),(marker n i,true),(i.val,false)],
    [(selector n i,true),(marker n i,true),(i.val+1,false)],
    [(marker n i,false)]],(selector n i,marker n i))

def program (n : Nat) : Program := (List.finRange n).map (query n)

private theorem query_constraint (n : Nat) (i : Fin n) (a : Nat → Bool) :
    (query n i).1.eval a = true ↔ a (marker n i) = false ∧
      (a (selector n i) = true → a i.val = false) ∧
      (a (selector n i) = false → a (i.val+1) = false) := by
  cases hz : a (selector n i) <;> cases hy : a (marker n i) <;>
    simp [query,hz,hy,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem visible_left (n : Nat) (i : Fin n) : ¬ Hides (query n i) i.val := by
  unfold Hides query selector marker
  have hi := i.isLt
  dsimp
  omega

private theorem visible_right (n : Nat) (i : Fin n) : ¬ Hides (query n i) (i.val+1) := by
  unfold Hides query selector marker
  have hi := i.isLt
  dsimp
  omega

theorem query_exact (n : Nat) (i : Fin n) (a : Nat → Bool) :
    evalFactor (factor (query n i)) a = true ↔ a i.val = false ∨ a (i.val+1) = false := by
  rw [evalFactor_exact]
  constructor
  · rintro ⟨b,agrees,model⟩
    obtain ⟨_,left,right⟩ := (query_constraint n i b).mp model
    cases h : b (selector n i)
    · exact .inr ((agrees _ (visible_right n i)).symm.trans (right h))
    · exact .inl ((agrees _ (visible_left n i)).symm.trans (left h))
  · intro disjunction
    have build (z : Bool) (left : z = true → a i.val = false)
        (right : z = false → a (i.val+1) = false) :
        ∃ b : Nat → Bool, (∀ v, ¬ Hides (query n i) v → b v = a v) ∧ (query n i).1.eval b = true := by
      let b (v : Nat) := if v = selector n i then z else if v = marker n i then false else a v
      have agrees (v : Nat) (hv : ¬ Hides (query n i) v) : b v = a v := by
        change ¬ (v = selector n i ∨ v = marker n i) at hv
        simp only [b,ite_eq_right (fun h => hv (.inl h)),ite_eq_right (fun h => hv (.inr h))]
      have apart : marker n i ≠ selector n i := by unfold marker selector; omega
      have selected : b (selector n i) = z := by simp [b]
      refine ⟨b,agrees,(query_constraint n i b).mpr ⟨by simp [b,apart],?_,?_⟩⟩
      · simpa only [selected,agrees _ (visible_left n i)] using left
      · simpa only [selected,agrees _ (visible_right n i)] using right
    rcases disjunction with left | right
    · exact build true (fun _ => left) (by simp)
    · exact build false (by simp) (fun _ => right)

private theorem query_scope {n : Nat} {i : Fin n} {v : Nat} (hv : v ∈ (query n i).1.vars) :
    v = i.val ∨ v = i.val+1 ∨ Hides (query n i) v := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  simp only [query,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at lit
  · rcases lit with h | h | h
    · exact .inr (.inr (.inl h.1))
    · exact .inr (.inr (.inr h.1))
    · exact .inl h.1
  · rcases lit with h | h | h
    · exact .inr (.inr (.inl h.1))
    · exact .inr (.inr (.inr h.1))
    · exact .inr (.inl h.1)
  · exact .inr (.inr (.inr lit.1))

theorem path_compatible (n : Nat) : Compatible (program n) := by
  intro p hp q hq apart v hides occurrence
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
  have notSame : i.val ≠ j.val := fun same => apart (congrArg (query n) (Fin.ext same))
  have within := j.isLt
  have candidates := query_scope occurrence
  simp only [Hides,query,selector,marker] at hides candidates
  rcases hides with h | h <;> rcases candidates with e | e | e <;> omega

theorem program_count (n : Nat) : (compile (program n)).length = n := by
  simp [compile,program]

theorem checked_compiles (n : Nat) : checkedCompile (program n) = some (compile (program n)) := by
  simp only [checkedCompile,(compatibleTest_spec _).mpr (path_compatible n),ite_true]

def lift {n : Nat} (a : Fin (n+1) → Bool) (v : Nat) : Bool :=
  if h : v < n+1 then a ⟨v,h⟩ else false

private theorem lift_read {n : Nat} (a : Fin (n+1) → Bool) (v : Fin (n+1)) :
    lift a v.val = a v := by
  simp only [lift,dite_eq_left v.isLt]

theorem eval_path {n : Nat} (a : Fin (n+1) → Bool) :
    eval (compile (program n)) (lift a) = true ↔ Path a := by
  rw [eval_compile]
  have left (i : Fin n) : lift a i.val = a i.castSucc := lift_read a i.castSucc
  have right (i : Fin n) : lift a (i.val+1) = a i.succ := lift_read a i.succ
  constructor
  · intro model i
    have tested := model _ (List.mem_map_of_mem (List.mem_finRange i))
    simpa only [left,right] using (query_exact n i _).mp tested
  · intro model p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    apply (query_exact n i _).mpr
    simpa only [left,right] using model i

theorem path_projection_exact {n : Nat} (a : Fin (n+1) → Bool) :
    Path a ↔ ∃ b : Nat → Bool, (∀ v, Visible (program n) v → b v = lift a v) ∧
      ∀ p ∈ program n, p.1.eval b = true :=
  (eval_path a).symm.trans (compile_exact (path_compatible n) (lift a))

theorem neighbors_share {n : Nat} {i j : Fin n} (next : j.val = i.val+1) :
    ∃ v, v ∈ (query n i).1.vars ∧ v ∈ (query n j).1.vars ∧ Visible (program n) v := by
  refine ⟨j.val,?_,?_,?_⟩
  · rw [next]
    exact CNF.mem_vars.mpr ⟨[(selector n i,true),(marker n i,true),(i.val+1,false)],by simp [query],
      false,by simp⟩
  · exact CNF.mem_vars.mpr ⟨[(selector n j,false),(marker n j,true),(j.val,false)],by simp [query],
      false,by simp⟩
  · rintro ⟨p,hp,hidden⟩
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    have inside := j.isLt
    simp only [Hides,query,selector,marker] at hidden
    rcases hidden with left | right <;> omega

theorem program_width (n : Nat) :
    ∀ p ∈ program n, ∀ r ∈ p.1, r.length ≤ 3 := by
  intro p hp r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  simp only [query,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

/-- An actual linear-size family gives the lower bound even if the flat blocks are regrouped. -/
theorem explicit_phase_lower {n k : Nat} {B P : Type} [DecidableEq B] [Fintype P]
    (block : Fin (n+1) → B) (accept : P → B → (Fin (n+1) → Bool) → Prop)
    (small : ∀ b, ((Finset.univ : Finset (Fin (n+1))).filter (fun i => block i = b)).card ≤ k)
    (locality : Local block accept)
    (same : ∀ a, Cover accept a ↔ eval (compile (program n)) (lift a) = true) :
    ∃ r : Nat, n+1 ≤ k*(3*r+1) ∧ 2^r ≤ Fintype.card P :=
  PhaseProfiles.PathLower.bounded_blocks_phase_lower block accept small locality
    (fun a => (same a).trans (eval_path a))

theorem scaled_phase_lower (k d : Nat) {B P : Type} [DecidableEq B] [Fintype P]
    (block : Fin (3*k*d+1) → B) (accept : P → B → (Fin (3*k*d+1) → Bool) → Prop)
    (small : ∀ b, ((Finset.univ : Finset (Fin (3*k*d+1))).filter (fun i => block i = b)).card ≤ k)
    (locality : Local block accept)
    (same : ∀ a, Cover accept a ↔ eval (compile (program (3*k*d))) (lift a) = true) :
    2^d ≤ Fintype.card P := by
  obtain ⟨r,count,lower⟩ := explicit_phase_lower block accept small locality same
  have enough : d ≤ r := by
    by_contra! bigger
    have three : 3*r+1 ≤ 3*d := by omega
    have upper := Nat.mul_le_mul_left k three
    have identity : k*(3*d) = 3*k*d := by ac_rfl
    rw [identity] at upper
    omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) enough).trans lower

private def collision : Program := [([[(0,true)]],(0,1)),([[(0,false)]],(0,1))]

theorem collision_rejected :
    eval (compile collision) (fun _ => false) = true ∧
    checkedCompile collision = none ∧
    ¬ ∃ b : Nat → Bool, ∀ p ∈ collision, p.1.eval b = true := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨b,models⟩
  have left : b 0 = true := by
    simpa [CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval] using
      models ([[(0,true)]],(0,1)) (by simp [collision])
  have right : b 0 = false := by
    simpa [CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval] using
      models ([[(0,false)]],(0,1)) (by simp [collision])
  exact Bool.false_ne_true (right.symm.trans left)

end CanonicalResidual.PhaseJoin.PathFixture

#print axioms CanonicalResidual.PhaseJoin.PathFixture.eval_path
#print axioms CanonicalResidual.PhaseJoin.PathFixture.path_projection_exact
#print axioms CanonicalResidual.PhaseJoin.PathFixture.explicit_phase_lower
#print axioms CanonicalResidual.PhaseJoin.PathFixture.scaled_phase_lower
#print axioms CanonicalResidual.PhaseJoin.PathFixture.collision_rejected
