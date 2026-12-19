import ResidualAffineProjectedJointHull
import ResidualGuardedParityDelayedSyndromeParallel

/-! Delete affine-relative duplicates and clauses that can be repaired without changing the remaining interface. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State affineImplies_exact)
open ConsequenceClosure (affineImplies falsifyingEquations falsifyingEquations_holds)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels
  (directions translated)

abbrev Plan := XORSAT.System × XORSAT.System

def remove (f : CNF Nat) (r : Clause Nat) : CNF Nat :=
  f.filter fun d => d != r

def blocks (slice : XORSAT.System) (d : Clause Nat) : Bool :=
  d.all fun l => affineImplies slice [l.negate]

def dominates (g : XORSAT.System) (d r : Clause Nat) : Bool :=
  blocks (g ++ falsifyingEquations r) d

def fixNames (names : List Nat) : XORSAT.System := names.map fun v => ⟨[v],false⟩

def flip (g : XORSAT.System) (v : Nat) : Bool :=
  XORSAT.solve (⟨[v],true⟩ :: g)

def repair (hom : XORSAT.System) (f : CNF Nat) (r : Clause Nat) : Bool :=
  let fixed := hom ++ fixNames f.distinctVars
  r.any fun l => flip fixed l.1

def ready (p : Plan) (f : CNF Nat) (r : Clause Nat) : Bool :=
  let rest := remove f r
  affineImplies p.1 r || repair p.2 rest r ||
    rest.any (blocks (p.1 ++ falsifyingEquations r))

def select (p : Plan) (f : CNF Nat) : Option (Clause Nat) :=
  f.find? (ready p f)

def step (p : Plan) (f : CNF Nat) : CNF Nat :=
  (select p f).elim f fun r => remove f r

def close (s : State) : CNF Nat :=
  (step (s.1,directions s.1))^[s.2.length] s.2

private theorem pins_exact {r : Clause Nat} {a : Nat → Bool} :
    (falsifyingEquations r).Holds a ↔ r.eval a = false := by
  refine ⟨?_,falsifyingEquations_holds⟩
  intro holds
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,used,pol⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have pin := holds ⟨[l.1],!l.2⟩ (List.mem_map_of_mem used)
  have no : a l.1 = !l.2 := by simpa [AffineEquation.Holds] using pin
  simp [pol] at no

private theorem eval_negated {a : Nat → Bool} {l : Literal Nat} :
    (Clause.eval a [l.negate]) = true ↔ l.eval a = false := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,Clause.eval_cons,h]

theorem blocks_exact (g : XORSAT.System) (d : Clause Nat) :
    blocks g d = true ↔ ∀ a, g.Holds a → d.eval a = false := by
  simp only [blocks,List.all_eq_true,affineImplies_exact,eval_negated]
  constructor
  · intro blocked a model
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,used,pol⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have no := blocked l used a model
    simp [Literal.eval,pol] at no
  · intro blocked l used a model
    apply Bool.eq_false_iff.mpr
    intro yes
    have hit := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Literal.eval_eq_true_iff ..).mp yes⟩
    rw [blocked a model] at hit
    contradiction

theorem dominates_exact (g : XORSAT.System) (d r : Clause Nat) :
    dominates g d r = true ↔ ∀ a, g.Holds a → d.eval a = true → r.eval a = true := by
  rw [dominates,blocks_exact]
  constructor
  · intro blocked a model pos
    by_contra no
    have off : r.eval a = false := Bool.eq_false_iff.mpr no
    have ext : (g ++ falsifyingEquations r).Holds a := fun e he =>
      (List.mem_append.mp he).elim (model e) ((pins_exact.mpr off) e)
    rw [blocked a ext] at pos
    contradiction
  · intro implies a ext
    apply Bool.eq_false_iff.mpr
    intro yes
    have base : g.Holds a := fun _ he => ext _ (List.mem_append_left _ he)
    have denial : (falsifyingEquations r).Holds a := fun _ he => ext _ (List.mem_append_right _ he)
    exact Bool.noConfusion ((pins_exact.mp denial).symm.trans (implies a base yes))

theorem repair_exact (hom : XORSAT.System) (f : CNF Nat) (r : Clause Nat) :
    repair hom f r = true ↔ ∃ l ∈ r, ∃ t : Nat → Bool,
      hom.Holds t ∧ (∀ v ∈ f.vars,t v = false) ∧ t l.1 = true := by
  simp only [repair,List.any_eq_true,flip,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable]
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  simp only [AffineSystem.Holds, List.forall_mem_cons,List.forall_mem_append,fixNames,List.forall_mem_map,
    CNF.mem_distinctVars,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  tauto

private theorem cancel_bit (x y : Bool) : x + y = false ↔ x = y := by
  cases x <;> cases y <;> decide

theorem uniform_extension_iff (g : XORSAT.System) (f : CNF Nat) (r : Clause Nat) :
    (affineImplies g r || repair (directions g) f r) = true ↔
      ∀ a, g.Holds a → ∃ b, g.Holds b ∧ r.eval b = true ∧ ∀ v ∈ f.vars,b v = a v := by
  constructor
  · intro allowed a base
    rcases Bool.or_eq_true_iff.mp allowed with already | movable
    · exact ⟨a,(⟨base,(affineImplies_exact _ _).mp already a base,fun _ _ => rfl⟩)⟩
    · obtain ⟨l,used,t,hom,fixed,flipped⟩ := (repair_exact _ _ _).mp movable
      by_cases good : r.eval a = true
      · exact ⟨a,base,good,fun _ _ => rfl⟩
      let b (v : Nat) := t v + a v
      have step (v : Nat) : b v + a v = t v := by
        dsimp only [b]
        cases a v <;> cases t v <;> decide
      have valid := (translated g a b base).mpr (by
        have same : (fun v => b v + a v) = t := funext step
        simpa [same] using hom)
      have off := (pins_exact.mpr (Bool.eq_false_iff.mpr good)) ⟨[l.1],!l.2⟩
        (List.mem_map_of_mem used)
      have old : a l.1 = !l.2 := by simpa [AffineEquation.Holds] using off
      have now : b l.1 = l.2 := by
        dsimp only [b]
        rw [flipped,old]
        cases l.2 <;> decide
      exact ⟨b,valid,(Clause.eval_eq_true_iff ..).mpr ⟨l,used,now⟩,
        fun v hv => by simp [b,fixed v hv,← Bool.zero_eq_false]⟩
  · intro extend
    cases h : affineImplies g r
    · have counter : ¬ ∀ a, g.Holds a → r.eval a = true :=
        fun yes => Bool.noConfusion (h.symm.trans ((affineImplies_exact _ _).mpr yes))
      push Not at counter
      obtain ⟨a,model,no⟩ := counter
      obtain ⟨b,other,yes,same⟩ := extend a model
      obtain ⟨l,used,readout⟩ := (Clause.eval_eq_true_iff ..).mp yes
      have old := (pins_exact.mpr (Bool.eq_false_iff.mpr no)) ⟨[l.1],!l.2⟩
        (List.mem_map_of_mem used)
      have off : a l.1 = !l.2 := by simpa [AffineEquation.Holds] using old
      have diff : b l.1 + a l.1 = true := by rw [readout,off]; cases l.2 <;> decide
      have free := (repair_exact _ _ _).mpr
        ⟨l,used,fun v => b v + a v,(translated g a b model).mp other,
        fun v hv => (cancel_bit _ _).mpr (same v hv),diff⟩
      simp [free]
    · simp

private theorem remove_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (model : f.eval a = true) : (remove f r).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun d hd => (CNF.eval_eq_true_iff ..).mp model d (List.mem_filter.mp hd).1

private theorem restore {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (others : (remove f r).eval a = true) (good : r.eval a = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  by_cases same : d = r
  · exact same ▸ good
  · exact (CNF.eval_eq_true_iff ..).mp others d (List.mem_filter.mpr ⟨hd,by simp [same]⟩)

theorem remove_exact {g : XORSAT.System} {f : CNF Nat} {r : Clause Nat}
    (h : ready (g,directions g) f r = true) :
    Satisfiable (g,remove f r) ↔ Satisfiable (g,f) := by
  constructor
  · rintro ⟨a,model,remaining⟩
    change ((affineImplies g r || repair (directions g) (remove f r) r) ||
      (remove f r).any (blocks (g ++ falsifyingEquations r))) = true at h
    rcases Bool.or_eq_true_iff.mp h with movable | redundant
    · obtain ⟨b,valid,good,agrees⟩ := (uniform_extension_iff _ _ _).mp movable a model
      have still : (remove f r).eval b = true := (CNF.eval_congr agrees).trans remaining
      exact ⟨b,valid,restore still good⟩
    · obtain ⟨d,kept,blocks⟩ := List.any_eq_true.mp redundant
      have good := (dominates_exact _ _ _).mp blocks a model ((CNF.eval_eq_true_iff ..).mp remaining d kept)
      exact ⟨a,model,restore remaining good⟩
  · rintro ⟨a,model,all⟩
    exact ⟨a,model,remove_sound all⟩

theorem step_sublist (p : Plan) (f : CNF Nat) : (step p f).Sublist f := by
  cases hit : select p f with
  | none => simp [step,hit]
  | some r => rw [step,hit,Option.elim_some]; exact List.filter_sublist

private theorem step_shrinks {p : Plan} {f : CNF Nat} {r : Clause Nat} (hit : select p f = some r) :
    (step p f).length < f.length := by
  have used : r ∈ f := List.mem_of_find?_eq_some hit
  rw [step,hit,Option.elim_some,remove,List.length_filter_lt_length_iff_exists]
  exact ⟨r,used,by simp⟩

theorem step_sat (g : XORSAT.System) (f : CNF Nat) :
    Satisfiable (g,step (g,directions g) f) ↔ Satisfiable (g,f) := by
  cases hit : select (g,directions g) f
  · simp [step,hit]
  · simpa [step,hit] using remove_exact (List.find?_some hit)

theorem close_sublist (s : State) : (close s).Sublist s.2 := by
  have kept (n : Nat) : (((step (s.1,directions s.1))^[n]) s.2).Sublist s.2 := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_sublist _ _).trans ih
  exact kept _

theorem close_sat (s : State) : Satisfiable (s.1,close s) ↔ Satisfiable s := by
  have answer (n : Nat) : Satisfiable (s.1,((step (s.1,directions s.1))^[n]) s.2) ↔ Satisfiable s := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact answer _

theorem close_stable (s : State) : select (s.1,directions s.1) (close s) = none := by
  let p : Plan := (s.1,directions s.1)
  have done (n : Nat) (f : CNF Nat) (bound : f.length ≤ n) :
      select p (((step p)^[n]) f) = none := by
    induction n generalizing f with
    | zero =>
      have empty : f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)
      subst f
      rfl
    | succ n ih =>
      cases hit : select p f with
      | none =>
        have still : step p f = f := by simp [step,hit]
        rw [Function.iterate_fixed still,hit]
      | some r =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have less := step_shrinks hit; omega)
  exact done s.2.length s.2 le_rfl

theorem remaining_obstruction (s : State) {r : Clause Nat} (used : r ∈ close s) :
    ¬ (∀ a, s.1.Holds a → ∃ b, s.1.Holds b ∧ r.eval b = true ∧
      ∀ v ∈ (remove (close s) r).vars,b v = a v) ∧
    ∀ d ∈ remove (close s) r, dominates s.1 d r = false := by
  have denied := List.find?_eq_none.mp (close_stable s) r used
  constructor
  · intro extend
    have repairable := (uniform_extension_iff _ _ _).mpr extend
    apply denied
    simp [ready,repairable]
  · intro d hd
    apply Bool.eq_false_iff.mpr
    intro proof
    apply denied
    have someRow := List.any_eq_true.mpr ⟨d,hd,proof⟩
    simp [ready,someRow]

def afterProjection (s : State) : State :=
  let p := JointHull.prepare s
  (p.1,close p)

def attempt (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then JointHull.decidePrepared (afterProjection s) else none

theorem after_projection_sat {s : State} (thin : Thin s.2) :
    Satisfiable (afterProjection s) ↔ Satisfiable s := by
  change Satisfiable ((JointHull.prepare s).1,close (JointHull.prepare s)) ↔ _
  exact (close_sat _).trans ((JointHull.prepare_eq thin) ▸ JointHull.residual_sat thin)

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  unfold attempt at hit
  split at hit
  · rename_i yes
    have thin : Thin s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp yes r used)
    exact (JointHull.decide_prepared_exact hit).trans (after_projection_sat thin)
  · contradiction

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel
