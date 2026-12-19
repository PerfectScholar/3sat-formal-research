import ResidualColourPaletteBoundaryGateWitnessSynchronizedExchangeNative

/-! One pivot query keeps a single shrinking pool of usable literals. A
demand with one remaining option forces that option; the next pass applies
those forced options to the shared pool before inspecting any demand again. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2100000

abbrev Query := (Oracle × CNF Nat) × Lit
abbrev Report := Bool × Clause Nat

def visible (q : Clause Nat × CNF Nat) : CNF Nat :=
  q.2.map fun r => narrowRow (q.1,r)

def one (r : Clause Nat) : Option Lit :=
  match r with
  | [l] => some l
  | _ => none

def units (rs : CNF Nat) : Clause Nat := rs.filterMap one

def seed (q : Query) : Clause Nat :=
  (alphabet q.1.2).filter fun t => Exchange.fits ((q.1.1,[q.2]),t)

def sweep (q : Oracle × CNF Nat) (pool : Clause Nat) : Clause Nat :=
  let rows := visible (pool,q.2)
  if rows.contains [] then pool else
    let forced := units rows
    pool.filter fun t => Exchange.fits ((q.1,forced),t)

def close (q : Query) : Clause Nat :=
  (sweep q.1)^[Closure.alphabetCount q.1.2] (seed q)

def inspect (q : Query) : Report :=
  let rows := visible (close q,q.1.2)
  (rows.contains [],units rows)

def ImpliesUnder (b rs : CNF Nat) (x t : Lit) : Prop :=
  ∀ a : Nat → Bool,b.eval a = true → rs.eval a = true → a x.1 = x.2 → a t.1 = t.2

def ImpossibleUnder (b rs : CNF Nat) (x : Lit) : Prop :=
  ∀ a : Nat → Bool,b.eval a = true → rs.eval a = true → a x.1 = x.2 → False

theorem one_exact {r : Clause Nat} {l : Lit} : one r = some l ↔ r = [l] := by
  cases r with
  | nil => simp [one]
  | cons t rest =>
    cases rest with
    | nil => simp [one]
    | cons k ks => simp [one]

theorem units_exact {rs : CNF Nat} {l : Lit} : l ∈ units rs ↔ [l] ∈ rs := by
  constructor
  · intro found
    obtain ⟨row,used,match_⟩ := List.mem_filterMap.mp found
    rwa [← one_exact.mp match_]
  · intro found
    exact List.mem_filterMap.mpr ⟨[l],found,rfl⟩

theorem sweep_sublist (q : Oracle × CNF Nat) (pool : Clause Nat) : (sweep q pool).Sublist pool := by
  unfold sweep
  dsimp only
  split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem sweep_drop {q : Oracle × CNF Nat} {pool : Clause Nat} (changed : sweep q pool ≠ pool) :
    (sweep q pool).length < pool.length := by
  have le := (sweep_sublist q pool).length_le
  by_contra! no
  have same : (sweep q pool).length = pool.length := by omega
  exact changed ((sweep_sublist q pool).eq_of_length same)

theorem close_fixed (q : Query) : sweep q.1 (close q) = close q := by
  have bounded (n : Nat) (pool : Clause Nat) (short : pool.length ≤ n) :
      sweep q.1 ((sweep q.1)^[n] pool) = (sweep q.1)^[n] pool := by
    induction n generalizing pool with
    | zero =>
      change sweep q.1 pool = pool
      by_contra diff
      have less := sweep_drop diff
      omega
    | succ n ih =>
      by_cases stable : sweep q.1 pool = pool
      · simpa only [Function.iterate_fixed stable] using stable
      · rw [Function.iterate_succ_apply]
        exact ih _ (by have less := sweep_drop stable; omega)
  exact bounded _ _ (List.length_filter_le ..)

theorem iterate_sublist (q : Oracle × CNF Nat) (ps : Clause Nat) (n : Nat) :
    ((sweep q)^[n] ps).Sublist ps := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (sweep_sublist q _).trans ih

private theorem twoTrue {b : CNF Nat} (thin : Binary b) {a : Nat → Bool} (base : b.eval a = true)
    {l t : Lit} (lOn : a l.1 = l.2) (tOn : a t.1 = t.2) : conflict (build b,l,t) = false := by
  refine (pair_compatible thin l t).mpr ⟨a,base,fun k hk => ?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl | rfl
  · exact lOn
  · exact tOn

private theorem fitting {b : CNF Nat} (thin : Binary b) {a : Nat → Bool} (base : b.eval a = true)
    {ps : Clause Nat} (known : ∀ l ∈ ps,a l.1 = l.2) {t : Lit} (on : a t.1 = t.2) :
    Exchange.fits ((build b,ps),t) = true :=
  Exchange.fits_exact.mpr ⟨twoTrue thin base on on,fun l hl =>
    ⟨twoTrue thin base on (known l hl),twoTrue thin base (known l hl) on⟩⟩

theorem visible_all {rs : CNF Nat} {pool : Clause Nat} {a : Nat → Bool}
    (full : rs.eval a = true) (retained : ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ pool) :
    (visible (pool,rs)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨old,seen,rfl⟩ := List.mem_map.mp used
  obtain ⟨t,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ seen)
  have inAlpha := alphabet_exact.mpr (List.mem_flatten.mpr ⟨old,seen,here⟩)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨t,narrowRow_exact.mpr ⟨here,retained _ inAlpha on⟩,on⟩

private theorem sweep_retains {b rs : CNF Nat} (thin : Binary b) {a : Nat → Bool}
    (base : b.eval a = true) (full : rs.eval a = true) {pool : Clause Nat}
    (retained : ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ pool) :
    ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ sweep (build b,rs) pool := by
  intro t live on
  have all := visible_all full retained
  have necessary (l : Lit) (hl : l ∈ units (visible (pool,rs))) : a l.1 = l.2 := by
    have passed := (CNF.eval_eq_true_iff ..).mp all _ (units_exact.mp hl)
    simpa [Clause.eval_cons,Literal.eval] using passed
  unfold sweep
  dsimp only
  split
  · exact retained _ live on
  · exact List.mem_filter.mpr ⟨retained _ live on,fitting thin base necessary on⟩

theorem close_retains {b rs : CNF Nat} (thin : Binary b) {a : Nat → Bool} {x : Lit}
    (base : b.eval a = true) (full : rs.eval a = true) (xOn : a x.1 = x.2) :
    ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ close ((build b,rs),x) := by
  have iter (i : Nat) :
      ∀ t ∈ alphabet rs,a t.1 = t.2 → t ∈ (sweep (build b,rs))^[i] (seed ((build b,rs),x)) := by
    induction i with
    | zero =>
      intro t ht on
      have probe (l : Lit) (hl : l ∈ [x]) : a l.1 = l.2 := List.mem_singleton.mp hl ▸ xOn
      exact List.mem_filter.mpr ⟨ht,fitting thin base probe on⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact sweep_retains thin base full ih
  exact iter _

theorem visible_reflects {rs : CNF Nat} {pool : Clause Nat} {a : Nat → Bool}
    (full : (visible (pool,rs)).eval a = true) : rs.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have found := (CNF.eval_eq_true_iff ..).mp full _ (List.mem_map_of_mem hr)
  obtain ⟨t,there,on⟩ := (Clause.eval_eq_true_iff ..).mp found
  exact (Clause.eval_eq_true_iff ..).mpr ⟨t,(narrowRow_exact.mp there).1,on⟩

theorem visible_exact {b rs : CNF Nat} (thin : Binary b) {a : Nat → Bool} {x : Lit}
    (base : b.eval a = true) (xOn : a x.1 = x.2) :
    (visible (close ((build b,rs),x),rs)).eval a = true ↔ rs.eval a = true :=
  ⟨visible_reflects,fun full => visible_all full (close_retains thin base full xOn)⟩

theorem refutation_sound {b rs : CNF Nat} (thin : Binary b) {x : Lit}
    (dead : (inspect ((build b,rs),x)).1 = true) : ImpossibleUnder b rs x := by
  intro a base full xOn
  have pruned := (visible_exact thin base xOn).mpr full
  apply Bool.false_ne_true
  change (Clause.eval a []) = true
  apply (CNF.eval_eq_true_iff ..).mp pruned
  exact List.contains_iff_mem.mp dead

theorem implication_sound {b rs : CNF Nat} (thin : Binary b) {x u : Lit}
    (forced : u ∈ (inspect ((build b,rs),x)).2) : ImpliesUnder b rs x u := by
  intro a base full xOn
  have pruned := (visible_exact thin base xOn).mpr full
  have one := (CNF.eval_eq_true_iff ..).mp pruned _ (units_exact.mp forced)
  simpa [Clause.eval_cons,Literal.eval] using one

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned
