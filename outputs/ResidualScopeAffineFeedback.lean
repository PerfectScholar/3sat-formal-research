import ResidualScopeAffineSamplesNative
import ResidualScopeConsistencyGreatest

/-! Feed the common affine board back to exact tables, using one projection per scope. -/
namespace CanonicalResidual.ScopeAffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word Models Below Subtable Reads mass emptyTable)
open ScopeAffineSamples (AffineReads visible board board_exact)
open PhaseJoin

def hidden (g : XORSAT.System) (t : Table) : List Nat :=
  let keep := t.1.map visible
  (XORSAT.labels g).filter (fun x => !keep.contains x)

def projectFor (g : XORSAT.System) (t : Table) : XORSAT.System := AffineRows.project g (hidden g t)

def testWord (p : XORSAT.System) (t : Table) (w : Word) : Bool :=
  AffineRows.test p (fun v => value t.1 w (v/2))

theorem projection_scope {g : XORSAT.System} {t : Table} {e : AffineEquation Nat}
    (used : e ∈ projectFor g t) : e.vars ⊆ t.1.map visible := by
  intro v hv
  have labels := (AffineRows.project_board g (hidden g t) e used).subset hv
  by_contra unseen
  have erase : v ∈ hidden g t := List.mem_filter.mpr ⟨labels,by simpa using unseen⟩
  exact (AffineRows.project_omits g _ erase e used) hv

theorem projection_rows (g : XORSAT.System) (t : Table) : (projectFor g t).length ≤ g.length :=
  AffineRows.project_length g (hidden g t)

theorem testWord_exact (g : XORSAT.System) (t : Table) (w : Word) :
    testWord (projectFor g t) t w = true ↔
      ∃ b : Nat → Bool, g.Holds b ∧ ∀ v ∈ t.1, b (visible v) = value t.1 w v := by
  let a : Nat → Bool := fun x => value t.1 w (x/2)
  have read (v : Nat) : a (visible v) = value t.1 w v := by
    simp [a,visible,show (2*v)/2 = v by omega]
  change AffineRows.test (projectFor g t) a = true ↔ _
  rw [AffineRows.test_exact]
  constructor
  · intro check
    obtain ⟨b,agree,model⟩ := (AffineRows.project_exact g (hidden g t) a).mp check
    refine ⟨b,model,fun v used => (agree _ ?_).trans (read v)⟩
    have visibleName := List.mem_map_of_mem (f := visible) used
    simp only [hidden,List.mem_filter,not_and]
    exact fun _ h => by simp [visibleName] at h
  · rintro ⟨b,model,boundary⟩
    have projected : (projectFor g t).Holds b :=
      (AffineRows.project_exact g (hidden g t) b).mpr ⟨b,fun _ _ => rfl,model⟩
    intro e used
    have same : e.vars.map a = e.vars.map b := by
      apply List.map_congr_left
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (projection_scope used hx)
      exact (read v).trans (boundary v hv).symm
    change (e.vars.map a).sum = e.rhs
    rw [same]
    exact projected e used

def trimWith (ts : Tables) (g : XORSAT.System) (t : Table) : Table :=
  let constraints := projectFor g t
  (t.1,t.2.filter (fun w => ScopeConsistency.supported ts t w && testWord constraints t w))

def retain (ts : Tables) (t : Table) : Table := trimWith ts (board ts) t

def advance (ts : Tables) : Tables :=
  let g := board ts
  ts.map (trimWith ts g)

theorem models_advance (ts : Tables) (a : Nat → Bool) : Models (advance ts) a ↔ Models ts a := by
  constructor
  · intro model t present
    obtain ⟨w,kept,agrees⟩ := model (retain ts t) (List.mem_map_of_mem present)
    exact ⟨w,(List.mem_filter.mp kept).1,agrees⟩
  · intro model t hit
    obtain ⟨u,original,rfl⟩ := List.mem_map.mp hit
    have overlap := (ScopeConsistency.models_step ts a).mpr model
    obtain ⟨w,used,read⟩ := overlap (ScopeConsistency.retain ts u) (List.mem_map_of_mem original)
    obtain ⟨before,pairwise⟩ := List.mem_filter.mp used
    obtain ⟨b,valid,visibleBits⟩ := (board_exact ts a).mpr (fun v hv => ScopeAffineSamples.reads_affine (model v hv))
    have jointly : testWord (projectFor (board ts) u) u w = true :=
      (testWord_exact (board ts) u w).mpr ⟨b,valid,fun v hv => (visibleBits v).trans (read v hv).symm⟩
    exact ⟨w,List.mem_filter.mpr ⟨before,Bool.and_eq_true_iff.mpr ⟨pairwise,jointly⟩⟩,read⟩

private theorem mass_cons (t : Table) (ts : Tables) : mass (t :: ts) = t.2.length + mass ts := by
  simp [mass]

private theorem filter_mass (ts us : Tables) :
    mass (us.map (retain ts)) ≤ mass us ∧
      (mass (us.map (retain ts)) = mass us → us.map (retain ts) = us) := by
  induction us with
  | nil => simp [mass]
  | cons t us ih =>
    have sub : (retain ts t).2.Sublist t.2 := List.filter_sublist
    simp only [List.map_cons,mass_cons]
    refine ⟨Nat.add_le_add sub.length_le ih.1,fun eq => ?_⟩
    have first := sub.length_le
    have rest := ih.1
    exact congrArg₂ List.cons (Prod.ext rfl (sub.eq_of_length (by omega))) (ih.2 (by omega))

theorem advance_mass (ts : Tables) : mass (advance ts) ≤ mass ts := (filter_mass ts ts).1

theorem advance_decreases {ts : Tables} (changed : advance ts ≠ ts) : mass (advance ts) < mass ts :=
  lt_of_le_of_ne (advance_mass ts) (fun eq => changed ((filter_mass ts ts).2 eq))

theorem advance_fixed_iff (ts : Tables) : advance ts = ts ↔
    ∀ t ∈ ts, ∀ w ∈ t.2, ScopeConsistency.supported ts t w = true ∧
      testWord (projectFor (board ts) t) t w = true := by
  let ok (t : Table) := ∀ w ∈ t.2, ScopeConsistency.supported ts t w = true ∧
    testWord (projectFor (board ts) t) t w = true
  have table_fixed (t : Table) : retain ts t = t ↔ ok t := by
    constructor
    · intro fixed w used
      have kept : w ∈ (retain ts t).2 := by rwa [fixed]
      exact Bool.and_eq_true_iff.mp (List.mem_filter.mp kept).2
    · intro h
      refine Prod.ext rfl (List.filter_eq_self.mpr ?_)
      exact fun w hw => Bool.and_eq_true_iff.mpr (h w hw)
  have all (us : Tables) : us.map (retain ts) = us ↔ ∀ t ∈ us, ok t := by
    induction us with
    | nil => simp
    | cons t rest ih => simp only [List.map_cons,List.cons.injEq,List.forall_mem_cons,table_fixed,ih]
  exact all ts

theorem overlap_of_fixed {ts : Tables} (fixed : advance ts = ts) : ScopeConsistency.step ts = ts := by
  apply (ScopeConsistency.step_fixed_iff ts).mpr
  intro t ht w hw
  exact (ScopeConsistency.supported_exact ..).mp ((advance_fixed_iff ts).mp fixed t ht w hw).1

def close (ts : Tables) : Tables := (advance^[mass ts]) ts

theorem models_close (ts : Tables) (a : Nat → Bool) : Models (close ts) a ↔ Models ts a := by
  have all (fuel : Nat) (us : Tables) : Models ((advance^[fuel]) us) a ↔ Models us a := by
    induction fuel generalizing us with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply,ih,models_advance]
  exact all _ _

theorem close_fixed (ts : Tables) : advance (close ts) = close ts := by
  have done (n : Nat) (us : Tables) (enough : mass us ≤ n) : advance ((advance^[n]) us) = (advance^[n]) us := by
    induction n generalizing us with
    | zero =>
      by_contra changes
      have rank := advance_decreases (show advance us ≠ us from changes)
      omega
    | succ k ih =>
      by_cases fixed : advance us = us
      · rw [Function.iterate_fixed fixed,fixed]
      · rw [Function.iterate_succ_apply]
        have rank := advance_decreases fixed
        exact ih _ (by omega)
  exact done _ _ le_rfl

theorem close_idempotent (ts : Tables) : close (close ts) = close ts := Function.iterate_fixed (close_fixed ts) _

def reject (ts : Tables) : Bool := emptyTable (close (ScopePairLift.lift ts))

theorem reject_sound {ts : Tables} (hit : reject ts = true) (a : Nat → Bool) : ¬ Models ts a := by
  intro valid
  exact ScopeConsistency.empty_rejects hit a
    ((models_close _ a).mpr ((ScopePairLift.lift_models _ a).mpr valid))

end CanonicalResidual.ScopeAffineFeedback
