import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturation
import ResidualTernaryAffineHullSaturationScope

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation (Scoped compacted_length_le)
open Gram (Vector)
set_option maxHeartbeats 3000000

def normalize (ns : List Nat) (g : Equations) : Equations := g.map (PhaseJoin.AffineRows.canonical ns)

theorem normalize_scoped (ns : List Nat) (g : Equations) (nd : ns.Nodup) : Scoped ns (normalize ns g) := by
  intro e em
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp em
  exact ⟨nd.filter _,(List.filter_sublist).subset⟩

theorem normalize_sound (ns : List Nat) (g : Equations) (nd : ns.Nodup) (scope : ∀ e∈g,e.vars⊆ns)
    (a : Nat→Bool) (fit : g.Holds a) : (normalize ns g).Holds a := by
  intro e em
  obtain ⟨d,dm,rfl⟩ := List.mem_map.mp em
  exact (PhaseJoin.AffineRows.canonical_eval d nd (scope d dm) a).mpr (fit _ dm)

theorem row_scope (vs : System) (e : Eqn) (em : e∈rowRows vs) : e.vars⊆names vs := by
  obtain ⟨v,vm,rfl⟩ := List.mem_map.mp em
  unfold rowEquation
  split
  · intro x xm
    change x∈((TallyAffine.parityCore v).map Prod.fst) at xm
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp xm
    obtain ⟨w,wm,rfl⟩ := List.mem_map.mp pm
    exact names_cover vs v vm (eq ▸ List.mem_map_of_mem (List.mem_filter.mp wm).1)
  · simp

def extend (g es : Equations) : Equations := CanonicalResidual.AffineRelativeBasis.select g es++g

theorem extend_exact (g es : Equations) (a : Nat→Bool) : (extend g es).Holds a↔g.Holds a∧es.Holds a := by
  rw [extend,CanonicalResidual.AffineRelativeBasis.holds_append]
  constructor
  · rintro ⟨first,base⟩
    exact ⟨base,(CanonicalResidual.AffineRelativeBasis.select_exact g es a base).mp first⟩
  · rintro ⟨base,more⟩
    exact ⟨(CanonicalResidual.AffineRelativeBasis.select_exact g es a base).mpr more,base⟩

theorem extend_compact (g es : Equations) (compact : ∃ old,GuardBasis.compact old=g) :
    ∃ old,GuardBasis.compact old=extend g es := by
  obtain ⟨old,eq⟩ := compact
  have loop (todo kept : Equations) :
      todo.foldl GuardBasis.insert (kept++g)=todo.foldl (CanonicalResidual.AffineRelativeBasis.step g) kept++g := by
    induction todo generalizing kept with
    | nil => rfl
    | cons e todo ih =>
      rw [List.foldl_cons,List.foldl_cons]
      have one : GuardBasis.insert (kept++g) e=CanonicalResidual.AffineRelativeBasis.step g kept e++g := by
        unfold GuardBasis.insert CanonicalResidual.AffineRelativeBasis.step
        split <;> rfl
      rw [one,ih]
  refine ⟨old++es,?_⟩
  rw [GuardBasis.compact,List.foldl_append]
  change es.foldl GuardBasis.insert (GuardBasis.compact old)=_
  rw [eq]
  simpa only [List.nil_append,extend,CanonicalResidual.AffineRelativeBasis.select] using loop es []

theorem extend_scoped (ns : List Nat) (g es : Equations) (base : Scoped ns g) (more : Scoped ns es) :
    Scoped ns (extend g es) := by
  intro e em
  rcases List.mem_append.mp em with added|prior
  · have use := (CanonicalResidual.AffineRelativeBasis.select_sublist g es).subset added
    exact more e (List.mem_reverse.mp use)
  · exact base e prior

theorem extend_progress (g es : Equations) : extend g es=g ∨ g.length<(extend g es).length := by
  cases h : CanonicalResidual.AffineRelativeBasis.select g es with
  | nil => left; simp [extend,h]
  | cons e tail => right; simp [extend,h]

def Sound (vs : System) (g : Equations) : Prop := ∀ a,Satisfies vs a → g.Holds a

def Invariant (vs : System) (g : Equations) : Prop :=
  Sound vs g ∧ Scoped (names vs) g ∧ ∃ old,GuardBasis.compact old=g

def initial (vs : System) : Equations := extend [] (normalize (names vs) (rowRows vs))

theorem initial_invariant (vs : System) : Invariant vs (initial vs) := by
  have nd : (names vs).Nodup := List.nodup_dedup _
  refine ⟨?_,extend_scoped _ _ _ (by simp [Scoped]) (normalize_scoped _ _ nd),extend_compact _ _ ⟨[],rfl⟩⟩
  intro a fit
  exact (extend_exact _ _ a).mpr ⟨by simp [AffineSystem.Holds],
    normalize_sound _ _ nd (row_scope vs) a (row_rows_sound vs a fit)⟩

def learned (vs : System) (g : Equations) : Equations :=
  normalize (names vs) (pairRows (Kernel.prepare (quotient vs g)))

def step (vs : System) (g : Equations) : Option Equations :=
  if XORSAT.solve g then
    let ctx := Kernel.prepare (quotient vs g)
    if bad ctx.2 ctx.1.length then none else some (extend g (learned vs g))
  else none

theorem step_none (vs : System) (g : Equations) (sound : Sound vs g) (h : step vs g=none) :
    ¬∃ a,Satisfies vs a := by
  rintro ⟨a,fit⟩
  have base := sound a fit
  unfold step at h
  dsimp only at h
  split at h
  · split at h
    · rename_i reject
      exact bad_reject _ reject ⟨productPaint a,quotient_model vs g a fit base⟩
    · contradiction
  · rename_i reject
    exact reject ((XORSAT.solve_eq_true_iff g).mpr ⟨a,base⟩)

theorem step_some (vs : System) (g after : Equations) (inv : Invariant vs g) (h : step vs g=some after) :
    Invariant vs after ∧ (after=g ∨ g.length<after.length) := by
  unfold step at h
  dsimp only at h
  split at h
  · split at h
    · contradiction
    · obtain rfl := (Option.some.inj h).symm
      have nd : (names vs).Nodup := List.nodup_dedup _
      refine ⟨⟨?_,extend_scoped _ _ _ inv.2.1 (normalize_scoped _ _ nd),extend_compact _ _ inv.2.2⟩,extend_progress _ _⟩
      intro a fit
      have base := inv.1 a fit
      exact (extend_exact _ _ a).mpr ⟨base,normalize_sound _ _ nd (learned_scope vs g) a
        (pair_rows_sound_general _ a (quotient_model vs g a fit base))⟩
  · contradiction

def tick (vs : System) (state : Option Equations) : Option Equations := state.bind (step vs)

def measure (vs : System) (state : Option Equations) : Nat := state.elim 0 (fun g=>(names vs).length+2-g.length)

def Valid (vs : System) (state : Option Equations) : Prop :=
  state.elim (¬∃ a,Satisfies vs a) (Invariant vs)

theorem tick_valid (vs : System) (state : Option Equations) (inv : Valid vs state) : Valid vs (tick vs state) := by
  cases state with
  | none => exact inv
  | some g =>
    cases h : step vs g with
    | none => simpa [tick,h,Valid] using step_none vs g inv.1 h
    | some after => simpa [tick,h,Valid] using (step_some vs g after inv h).1

theorem tick_decreases (vs : System) (state : Option Equations) (inv : Valid vs state)
    (changed : tick vs state≠state) : measure vs (tick vs state)<measure vs state := by
  cases state with
  | none => exact False.elim (changed rfl)
  | some g =>
    have bound := compacted_length_le inv.2.1 inv.2.2
    cases h : step vs g with
    | none => simp [tick,h,measure]; omega
    | some after =>
      have info := step_some vs g after inv h
      rcases info.2 with same|more
      · exact False.elim (changed (by simp [tick,h,same]))
      · have bound' := compacted_length_le info.1.2.1 info.1.2.2
        simp [tick,h,measure]
        omega

theorem iterate_valid (vs : System) (state : Option Equations) (n : Nat) (inv : Valid vs state) :
    Valid vs ((tick vs)^[n] state) := by
  induction n with
  | zero => exact inv
  | succ n ih => rw [Function.iterate_succ_apply']; exact tick_valid _ _ ih

theorem fixed_iterate (vs : System) (state : Option Equations) (n : Nat) (fixed : tick vs state=state) :
    (tick vs)^[n] state=state := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem iterate_fixed (vs : System) (state : Option Equations) (n : Nat) (inv : Valid vs state)
    (enough : measure vs state≤n) : tick vs ((tick vs)^[n] state)=(tick vs)^[n] state := by
  induction n generalizing state with
  | zero =>
    cases state with
    | none => rfl
    | some g =>
      have bound := compacted_length_le inv.2.1 inv.2.2
      simp [measure] at enough
      omega
  | succ n ih =>
    by_cases fixed : tick vs state=state
    · rw [fixed_iterate vs state (n+1) fixed,fixed]
    · have smaller := tick_decreases vs state inv fixed
      rw [Function.iterate_succ_apply]
      exact ih (tick vs state) (tick_valid vs state inv) (by omega)

def close (vs : System) : Option Equations := (tick vs)^[(names vs).length+2] (some (initial vs))

theorem close_valid (vs : System) : Valid vs (close vs) := iterate_valid _ _ _ (initial_invariant vs)

theorem close_fixed (vs : System) : tick vs (close vs)=close vs :=
  iterate_fixed _ _ _ (initial_invariant vs) (by simp [measure])

#print axioms row_scope
#print axioms extend_exact
#print axioms extend_compact
#print axioms extend_progress
#print axioms initial_invariant
#print axioms step_none
#print axioms step_some
#print axioms tick_decreases
#print axioms close_valid
#print axioms close_fixed

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation


