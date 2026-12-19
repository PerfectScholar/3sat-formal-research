import ResidualSemanticSupportSignedSaturationSize
import ResidualSemanticSupportFloodClosureNative

/-! Close signed contractions and single-boundary substitution under one charged schedule. -/
namespace CanonicalResidual.SemanticSupport.SignedSaturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def initial (k : Nat) (f : CNF Nat) : CNF Nat := FloodClosure.saturate k f.dedup

def advance (k : Nat) (f : CNF Nat) : CNF Nat :=
  let after := SignedFlood.prepare k f
  if after.numVars < f.numVars then FloodClosure.saturate k after.dedup else f

def saturate (k : Nat) (f : CNF Nat) : CNF Nat := (advance k)^[f.numVars] (initial k f)

structure StateBound (original current : CNF Nat) : Prop where
  names : current.vars ⊆ original.vars
  wide : (wideRows current).length ≤ (wideRows original).length
  rows : current.length ≤ rowBudget original
  width : ∀ r ∈ current, r.length ≤ (encCNF original).length + 2

private theorem input_width {f : CNF Nat} {r : Clause Nat} (h : r ∈ f) :
    r.length ≤ (encCNF f).length + 2 := by
  have h₁ := length_le_length_encList BatchBinary.encLit r
  have h₂ := length_le_encList_of_mem BatchBinary.encRow h
  exact (h₁.trans h₂).trans (Nat.le_add_right _ _)

theorem initial_bound (k : Nat) (f : CNF Nat) : StateBound f (initial k f) := by
  have names := dedup_names f
  have wide := wide_sublist (List.dedup_sublist f)
  have rows := canonical_rows names wide (List.nodup_dedup f)
  have next := unary_size k f.dedup
  refine ⟨fun _ h => names (next.1 h),next.2.1.trans wide,next.2.2.trans rows,?_⟩
  exact FloodClosure.saturate_width k (fun _ hr => input_width (List.mem_dedup.mp hr))

theorem advance_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g) : StateBound f (advance k g) := by
  unfold advance
  dsimp only
  split
  · let p := SignedFlood.prepare k g
    have names : (CNF.vars p.dedup) ⊆ f.vars :=
      fun _ hv => h.names (binary_names k g (dedup_names p hv))
    have wide := (wide_sublist (List.dedup_sublist p)).trans ((binary_wide k g).trans h.wide)
    have rows := canonical_rows names wide (List.nodup_dedup p)
    have un := unary_size k p.dedup
    refine ⟨fun _ hv => names (un.1 hv),un.2.1.trans wide,un.2.2.trans rows,?_⟩
    have width : ∀ r ∈ p, r.length ≤ (encCNF f).length + 2 :=
      SignedFlood.prepare_width k (by omega) h.width
    exact FloodClosure.saturate_width k (fun _ hr => width _ (List.mem_dedup.mp hr))
  · exact h

theorem advance_strict {k : Nat} {f : CNF Nat} (modified : advance k f ≠ f) :
    (advance k f).numVars < f.numVars := by
  let p := SignedFlood.prepare k f
  by_cases smaller : p.numVars < f.numVars
  · have step : advance k f = FloodClosure.saturate k p.dedup := by
      change (if p.numVars < f.numVars then FloodClosure.saturate k p.dedup else f) = _
      simp only [smaller,↓reduceIte]
    have keeps : (FloodClosure.saturate k p.dedup).vars ⊆ p.vars :=
      fun _ h => dedup_names p ((unary_size k p.dedup).1 h)
    rw [step]
    exact (vars_bound keeps).trans_lt smaller
  · have step : advance k f = f := by
      change (if p.numVars < f.numVars then FloodClosure.saturate k p.dedup else f) = _
      simp only [smaller,↓reduceIte]
    exact (modified step).elim

theorem advance_sat (k : Nat) (f : CNF Nat) : (advance k f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  dsimp only
  split
  · exact (FloodClosure.saturate_sat k _).trans
      ((PairComponents.Barrier.dedup_sat _).trans (SignedFlood.prepare_sat k f))
  · rfl

theorem advance_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ advance k f, r.length ≤ w := by
  unfold advance
  dsimp only
  split
  · exact FloodClosure.saturate_width k (fun r hr =>
      SignedFlood.prepare_width k two width r (List.mem_dedup.mp hr))
  · exact width

private theorem keeps_unary_fixed {k : Nat} {f : CNF Nat} (h : FloodClosure.advance k f = f) :
    FloodClosure.advance k (advance k f) = advance k f := by
  unfold advance
  dsimp only
  split
  · exact FloodClosure.saturate_fixed k _
  · exact h

private theorem stable_after (k n : Nat) (f : CNF Nat) (enough : f.numVars ≤ n) :
    advance k ((advance k)^[n] f) = (advance k)^[n] f := by
  induction n generalizing f with
  | zero =>
    by_contra changed
    have falls := advance_strict (k := k) (f := f) changed
    omega
  | succ n ih =>
    by_cases stop : advance k f = f
    · rw [Function.iterate_fixed stop]
      exact stop
    · rw [Function.iterate_succ_apply]
      exact ih _ (Nat.lt_succ_iff.mp ((advance_strict stop).trans_le enough))

theorem saturate_fixed (k : Nat) (f : CNF Nat) : advance k (saturate k f) = saturate k f := by
  apply stable_after
  exact vars_bound (fun _ h => dedup_names f ((unary_size k f.dedup).1 h))

theorem unary_fixed (k : Nat) (f : CNF Nat) : FloodClosure.advance k (saturate k f) = saturate k f := by
  unfold saturate
  generalize f.numVars = n
  induction n with
  | zero => exact FloodClosure.saturate_fixed k f.dedup
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact keeps_unary_fixed ih

theorem no_edges (k : Nat) (f : CNF Nat) : SignedFlood.edges k (saturate k f) = [] := by
  let g := saturate k f
  by_contra stays
  obtain ⟨edge,seen⟩ := List.exists_mem_of_ne_nil _ stays
  have decreases : (SignedFlood.prepare k g).numVars < g.numVars := SignedFlood.prepare_strict seen
  have keeps : (FloodClosure.saturate k (SignedFlood.prepare k g).dedup).vars ⊆
      (SignedFlood.prepare k g).vars :=
    fun _ h => dedup_names _ ((unary_size k (SignedFlood.prepare k g).dedup).1 h)
  have step : advance k g = FloodClosure.saturate k (SignedFlood.prepare k g).dedup :=
    by simp [advance,decreases]
  have smaller : (advance k g).numVars < g.numVars := by
    rw [step]
    exact (vars_bound keeps).trans_lt decreases
  have fixed : advance k g = g := saturate_fixed k f
  rw [fixed] at smaller
  exact (Nat.lt_irrefl _ smaller)

theorem saturate_sat (k : Nat) (f : CNF Nat) : (saturate k f).Satisfiable ↔ f.Satisfiable := by
  unfold saturate
  generalize f.numVars = n
  induction n with
  | zero => exact (FloodClosure.saturate_sat k _).trans (PairComponents.Barrier.dedup_sat f)
  | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]

theorem saturate_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ saturate k f, r.length ≤ w := by
  unfold saturate
  generalize f.numVars = n
  induction n with
  | zero => exact FloodClosure.saturate_width k (fun r hr => width r (List.mem_dedup.mp hr))
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width k two ih

end CanonicalResidual.SemanticSupport.SignedSaturation
