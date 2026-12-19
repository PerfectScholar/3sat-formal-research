import ResidualScopeAffineFeedback
import ResidualSameScopeBinaryClosureSolve

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value words words_complete)
open ScopeConsistency (Tables Models Reads mass)
open ScopeAffineSamples (visible board pairSamples reads_affine board_joint_hull)
open ScopeAffineFeedback (projectFor testWord testWord_exact trimWith)
open SameScopeTrim.BinaryClosure (wordFits wordFits_exact)

set_option maxHeartbeats 6500000

def guide (ts : Tables) : XORSAT.System := board (pairSamples ts)

theorem guide_accepts {ts : Tables} {a : Nat → Bool} (model : Models ts a) :
    ∃ b : Nat → Bool,(guide ts).Holds b ∧ ∀ v,b (visible v) = a v := by
  have pair := (ScopePairLift.lift_models ts a).mpr model
  exact (board_joint_hull ts a).mpr (fun t ht => reads_affine (pair t ht))

def step (ts : Tables) : Tables :=
  let g := guide ts
  ts.map (trimWith ts g)

theorem step_exact (ts : Tables) (a : Nat → Bool) : Models (step ts) a ↔ Models ts a := by
  constructor
  · intro model t used
    obtain ⟨w,kept,read⟩ := model (trimWith ts (guide ts) t) (List.mem_map_of_mem used)
    exact ⟨w,(List.mem_filter.mp kept).1,read⟩
  · intro model t used
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp used
    have withSupport := (ScopeConsistency.models_step ts a).mpr model
    obtain ⟨w,hw,same⟩ := withSupport (ScopeConsistency.retain ts old) (List.mem_map_of_mem ho)
    obtain ⟨listed,supported⟩ := List.mem_filter.mp hw
    obtain ⟨b,satisfies,visibleBits⟩ := guide_accepts model
    have jointly := (testWord_exact (guide ts) old w).mpr
      ⟨b,satisfies,fun v hv => (visibleBits v).trans (same v hv).symm⟩
    exact ⟨w,List.mem_filter.mpr ⟨listed,Bool.and_eq_true_iff.mpr ⟨supported,jointly⟩⟩,same⟩

private theorem sweep_mass (ts us : Tables) :
    mass (us.map (trimWith ts (guide ts))) ≤ mass us ∧
      (mass (us.map (trimWith ts (guide ts))) = mass us → us.map (trimWith ts (guide ts)) = us) := by
  induction us with
  | nil => simp [mass]
  | cons t us ih =>
    have keeps : (trimWith ts (guide ts) t).2.Sublist t.2 := List.filter_sublist
    simp only [List.map_cons,mass,List.flatMap_cons,List.length_append] at ih ⊢
    refine ⟨Nat.add_le_add keeps.length_le ih.1,fun eq => ?_⟩
    have front := keeps.length_le
    have back := ih.1
    exact congrArg₂ List.cons (Prod.ext rfl (keeps.eq_of_length (by omega))) (ih.2 (by omega))

theorem step_decreases {ts : Tables} (moves : step ts ≠ ts) : mass (step ts) < mass ts :=
  lt_of_le_of_ne (sweep_mass ts ts).1 (fun same => moves ((sweep_mass ts ts).2 same))

def close (ts : Tables) : Tables := step^[mass ts] ts

theorem close_exact (ts : Tables) (a : Nat → Bool) : Models (close ts) a ↔ Models ts a := by
  have each (n : Nat) : Models (step^[n] ts) a ↔ Models ts a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact each _

theorem close_fixed (ts : Tables) : step (close ts) = close ts := by
  have enough (n : Nat) (ts : Tables) (fuel : mass ts ≤ n) : step (step^[n] ts) = step^[n] ts := by
    induction n generalizing ts with
    | zero =>
      change step ts = ts
      by_contra live
      have drop := step_decreases live
      omega
    | succ n ih =>
      by_cases still : step ts = ts
      · simpa only [Function.iterate_fixed still] using still
      · rw [Function.iterate_succ_apply]
        have drop := step_decreases still
        exact ih (step ts) (by omega)
  exact enough _ _ le_rfl

def Small (ts : Tables) : Prop := ∀ t ∈ ts,t.1.length ≤ 3

theorem close_small {ts : Tables} (small : Small ts) : Small (close ts) := by
  have grows (n : Nat) : Small (step^[n] ts) := by
    induction n with
    | zero => exact small
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro t hit
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
      exact ih u hu
  exact grows _

def covers (g : XORSAT.System) (ts : Tables) : Bool :=
  ts.all fun t =>
    let p := projectFor g t
    words.all fun w => wordFits t w || !(testWord p t w)

private theorem reads_agree {t : Table} {a b : Nat → Bool} (same : ∀ v ∈ t.1,a v = b v) :
    Reads t a ↔ Reads t b := by
  constructor
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v hv => (h v hv).trans (same v hv)⟩
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v hv => (h v hv).trans (same v hv).symm⟩

theorem covers_exact {g : XORSAT.System} {ts : Tables} (small : Small ts) :
    covers g ts = true ↔ ∀ b : Nat → Bool,g.Holds b → Models ts (b ∘ visible) := by
  constructor
  · intro checked b model t hit
    obtain ⟨w,hw,same⟩ := words_complete t.1 (small t hit) (b ∘ visible)
    have feasible := (testWord_exact g t w).mpr ⟨b,model,fun v hv => (same v hv).symm⟩
    have result := List.all_eq_true.mp (List.all_eq_true.mp checked t hit) w hw
    have fit : wordFits t w = true := by simpa [feasible] using result
    exact (reads_agree same).mp ((wordFits_exact t w).mp fit)
  · intro all
    apply List.all_eq_true.mpr
    intro t ht
    apply List.all_eq_true.mpr
    intro w _
    cases h : testWord (projectFor g t) t w with
    | false => simp
    | true =>
      obtain ⟨b,sat,same⟩ := (testWord_exact g t w).mp h
      have fit := (wordFits_exact t w).mpr ((reads_agree same).mp (all b sat t ht))
      simp [fit]

theorem visible_exact {ts : Tables} (small : Small ts) (ok : covers (guide ts) ts = true)
    (a : Nat → Bool) :
    Models ts a ↔ ∃ b : Nat → Bool,(guide ts).Holds b ∧ ∀ v,b (visible v) = a v := by
  refine ⟨guide_accepts,?_⟩
  rintro ⟨b,holds,same⟩
  have fixed : b ∘ visible = a := funext same
  exact fixed ▸ (covers_exact small).mp ok b holds

theorem uncovered_witness {ts : Tables} (small : Small ts) (miss : covers (guide ts) ts = false) :
    ∃ b : Nat → Bool,(guide ts).Holds b ∧ ¬ Models ts (b ∘ visible) := by
  classical
  have fail : ¬ (∀ b : Nat → Bool,(guide ts).Holds b → Models ts (b ∘ visible)) :=
    fun law => Bool.false_ne_true (miss.symm.trans ((covers_exact small).mpr law))
  push Not at fail
  exact fail

def finish (g : XORSAT.System) (ts : Tables) : Option Bool :=
  if XORSAT.solve g then
    if covers g ts then some true else none
  else some false

def solveTables (ts : Tables) : Option Bool :=
  let done := close ts
  finish (guide done) done

theorem finish_exact {ts : Tables} {b : Bool} (small : Small ts) (out : finish (guide ts) ts = some b) :
    b = true ↔ ∃ a,Models ts a := by
  unfold finish at out
  split at out
  · rename_i doable
    split at out
    · rename_i fit
      obtain ⟨w,model⟩ := (XORSAT.solve_eq_true_iff _).mp doable
      have actual := (covers_exact small).mp fit w model
      obtain rfl := (Option.some.inj out).symm
      exact ⟨fun _ => ⟨w ∘ visible,actual⟩,fun _ => rfl⟩
    · contradiction
  · rename_i impossible
    obtain rfl := (Option.some.inj out).symm
    exact iff_of_false Bool.false_ne_true (fun ⟨a,model⟩ =>
      impossible ((XORSAT.solve_eq_true_iff _).mpr (by
        obtain ⟨w,hw,_⟩ := guide_accepts model
        exact ⟨w,hw⟩)))

theorem solveTables_exact {ts : Tables} {b : Bool} (small : Small ts) (out : solveTables ts = some b) :
    b = true ↔ ∃ a,Models ts a :=
  (finish_exact (close_small small) out).trans (exists_congr (close_exact ts))


theorem covered_xor {ts : Tables} (small : Small ts) (ok : covers (guide ts) ts = true)
    {a b c : Nat → Bool} (ha : Models ts a) (hb : Models ts b) (hc : Models ts c) :
    Models ts (ScopeAffineSamples.xorTriple a b c) := by
  apply (visible_exact small ok _).mpr
  apply (board_joint_hull ts _).mpr
  intro t used
  exact ScopeAffineSamples.affineReads_triple t a b c
    (reads_affine ((ScopePairLift.lift_models ts a).mpr ha t used))
    (reads_affine ((ScopePairLift.lift_models ts b).mpr hb t used))
    (reads_affine ((ScopePairLift.lift_models ts c).mpr hc t used))

theorem non_affine_declines {ts : Tables} (small : Small ts) {a b c : Nat → Bool}
    (ha : Models ts a) (hb : Models ts b) (hc : Models ts c)
    (bad : ¬ Models ts (ScopeAffineSamples.xorTriple a b c)) : solveTables ts = none := by
  let done := close ts
  have guideSat : XORSAT.solve (guide done) = true := by
    obtain ⟨w,model,_⟩ := guide_accepts ((close_exact ts a).mpr ha)
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨w,model⟩
  have failure : covers (guide done) done = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have actual := covered_xor (close_small small) ok
      ((close_exact ts a).mpr ha) ((close_exact ts b).mpr hb) ((close_exact ts c).mpr hc)
    exact bad ((close_exact ts _).mp actual)
  change finish (guide done) done = none
  simp [finish,guideSat,failure]

#print axioms guide_accepts
#print axioms step_exact
#print axioms close_fixed
#print axioms covers_exact
#print axioms visible_exact
#print axioms uncovered_witness
#print axioms solveTables_exact
#print axioms covered_xor
#print axioms non_affine_declines

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ProjectedAffine
