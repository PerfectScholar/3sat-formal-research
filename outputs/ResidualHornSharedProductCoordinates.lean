import ResidualHornSharedProductAliasQuotientNative
import ResidualAffineObservationConditionedNative

/-! Read the affine solution set with a zero phase and one phase per free coordinate. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open SharedJoinHardness (Frames)
open Conditioned (cutBasis cutBasis_nodup cutBasis_sublist cutBasis_realizes cutBasis_determines)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins read)

set_option maxHeartbeats 2100000
set_option maxRecDepth 19000

abbrev Plan := (Equations × Names) × Names
abbrev Chart := Pins × List (Nat × Pins)
abbrev Form := Names × Bool

def prepare (p : Frames) : Plan := ((p.2,coordinateNames p),cutBasis p.2 (coordinateNames p))

def chosen (p : Plan) (target : Option Nat) : Equations :=
  p.2.map (fun v => pin (v,target == some v)) ++ p.1.1

def point (p : Plan) (target : Option Nat) : Pins :=
  SharedAffine.recover (SharedAffine.askAffine (chosen p target)) p.1.2

def chart (p : Plan) : Chart := (point p none,p.2.map fun v => (v,point p (some v)))

def form (t : Chart) (v : Nat) : Form :=
  (((t.2.filter fun q => read q.2 v != read t.1 v).map Prod.fst),read t.1 v)

def eval (f : Form) (a : Assignment) : Bool := (f.1.map a).sum + f.2

def restore (t : Chart) (a : Assignment) : Assignment := fun v => eval (form t v) a

theorem free_inside (p : Frames) : (prepare p).2 ⊆ coordinateNames p :=
  fun _ h => List.mem_dedup.mp ((cutBasis_sublist ..).subset h)

theorem point_models {p : Frames} (live : XORSAT.Satisfiable p.2) (target : Option Nat) :
    ∃ a,p.2.Holds a ∧ (∀ v ∈ (prepare p).2,a v = (target == some v)) ∧
      ∀ v ∈ coordinateNames p,a v = read (point (prepare p) target) v := by
  let plan := prepare p
  let wanted : Assignment := fun v => target == some v
  let phase := chosen plan target
  have pinned (a : Assignment) : phase.Holds a ↔ (∀ v ∈ plan.2,a v = wanted v) ∧ p.2.Holds a := by
    change AffineSystem.Holds (plan.2.map (fun v => pin (v,wanted v)) ++ p.2) a ↔ _
    rw [AffineRelativeBasis.holds_append]
    simp only [AffineSystem.Holds,List.forall_mem_map,AffineClauseVolume.pin_holds]
  obtain ⟨base,on,reads⟩ := cutBasis_realizes live (coordinateNames p) wanted
  have consistent : SharedAffine.askAffine phase [] = true :=
    (XORSAT.solve_eq_true_iff phase).mpr ⟨base,(pinned base).mpr ⟨reads,on⟩⟩
  obtain ⟨a,fit,exactReads⟩ := SharedAffine.recover_exact (SharedAffine.askAffine_test phase) consistent plan.1.2
  obtain ⟨answers,model⟩ := (pinned a).mp fit
  exact ⟨a,model,answers,exactReads⟩

theorem point_reads_basis {p : Frames} (live : XORSAT.Satisfiable p.2) (target : Option Nat)
    {v : Nat} (hv : v ∈ (prepare p).2) : read (point (prepare p) target) v = (target == some v) := by
  obtain ⟨a,_,answers,readout⟩ := point_models live target
  exact (readout v (free_inside p hv)).symm.trans (answers v hv)

private def difference (p : Plan) (v j : Nat) : Bool :=
  read (point p (some j)) v + read (point p none) v

private theorem filter_sum (ns : Names) (mask a : Nat → Bool) :
    ((ns.filter mask).map a).sum = (ns.map fun j => mask j * a j).sum := by
  induction ns with
  | nil => rfl
  | cons j rest ih =>
    cases h : mask j
    · simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,ih]
      change _ = 0 * a j + _
      rw [zero_mul,zero_add]
    · simp only [List.filter_cons,h,ite_true,List.map_cons,List.sum_cons,ih]
      change _ = 1 * a j + _
      rw [one_mul]

private theorem read_filter (p : Plan) (v : Nat) (a : Assignment) (todo : Names) :
    (List.map a (List.map Prod.fst (List.filter (fun q : Nat × Pins => read q.2 v != read (point p none) v)
      (todo.map fun j => (j,point p (some j)))))).sum = (todo.map fun j => difference p v j * a j).sum := by
  have bit (j : Nat) : (read (point p (some j)) v != read (point p none) v) = difference p v j := by
    unfold difference
    cases read (point p (some j)) v <;> cases read (point p none) v <;> rfl
  simpa only [List.filter_map,List.map_map,Function.comp_def,bit] using filter_sum todo (difference p v) a

theorem restore_sum (p : Plan) (v : Nat) (a : Assignment) :
    restore (chart p) a v = (p.2.map fun j => difference p v j * a j).sum + read (point p none) v := by
  unfold restore chart eval form
  rw [read_filter]

private theorem weighted_read (ns : Names) (unique : ns.Nodup) {v : Nat} (used : v ∈ ns) (a : Assignment) :
    (ns.map fun j => (j == v) * a j).sum = a v := by
  induction ns with
  | nil => simp at used
  | cons j rest ih =>
    by_cases same : j = v
    · subst j
      have absent := (List.nodup_cons.mp unique).1
      have zeros : rest.map (fun j => (j == v) * a j) = rest.map (fun _ => false) := by
        apply List.map_congr_left
        intro j hj
        have ne : j ≠ v := fun eq => absent (eq ▸ hj)
        simp [ne,Bool.mul_eq_and]
      rw [List.map_cons,List.sum_cons,zeros]
      have silent (xs : Names) : (xs.map fun _ => (false : Bool)).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons v vs ih => rw [List.map_cons,List.sum_cons,ih]; rfl
      rw [silent]
      rw [beq_self_eq_true]
      change 1 * a v + 0 = a v
      rw [one_mul,add_zero]
    · have tail := ih (List.nodup_cons.mp unique).2 ((List.mem_cons.mp used).resolve_left (Ne.symm same))
      have notHit : (j == v) = false := Bool.eq_false_iff.mpr fun eq => same (beq_iff_eq.mp eq)
      rw [List.map_cons,List.sum_cons,tail,notHit]
      cases a j <;> cases a v <;> rfl

theorem restore_free {p : Frames} (live : XORSAT.Satisfiable p.2) (a : Assignment)
    {v : Nat} (used : v ∈ (prepare p).2) : restore (chart (prepare p)) a v = a v := by
  rw [restore_sum,point_reads_basis live none used]
  have entries : ((prepare p).2.map fun j => difference (prepare p) v j * a j) =
      ((prepare p).2.map fun j => (j == v) * a j) := by
    apply List.map_congr_left
    intro j _
    rw [difference,point_reads_basis live (some j) used,point_reads_basis live none used]
    change ((j == v) + 0) * a j = (j == v) * a j
    rw [add_zero]
  have hit := weighted_read (prepare p).2 (cutBasis_nodup ..) used a
  rw [entries,hit]
  cases a v <;> rfl

theorem restored_has_model {p : Frames} (live : XORSAT.Satisfiable p.2) (desired : Assignment) :
    ∃ a,p.2.Holds a ∧ ∀ v ∈ coordinateNames p,a v = restore (chart (prepare p)) desired v := by
  let plan := prepare p
  obtain ⟨base,on,_,reads⟩ := point_models live none
  have combine (todo : Names) (inside : todo ⊆ plan.2) :
      ∃ a,p.2.Holds a ∧ ∀ v ∈ coordinateNames p,
        a v = (todo.map fun j => difference plan v j * desired j).sum + read (point plan none) v := by
    induction todo with
    | nil => exact ⟨base,on,fun v hv => (reads v hv).trans (by cases read (point plan none) v <;> rfl)⟩
    | cons j rest ih =>
      obtain ⟨a,fit,known⟩ := ih (fun _ h => inside (List.mem_cons_of_mem _ h))
      cases bit : desired j with
      | false =>
        exact ⟨a,fit,fun v hv => (known v hv).trans (by simp [bit,Bool.mul_eq_and,Bool.zero_eq_false])⟩
      | true =>
        obtain ⟨axis,good,_,axisReads⟩ := point_models live (some j)
        refine ⟨fun v => axis v + base v + a v,AffineWidthTwo.mix3 good on fit,fun v hv => ?_⟩
        simp only [axisReads v hv,reads v hv,known v hv,List.map_cons,List.sum_cons,difference,bit,Bool.mul_eq_and,Bool.and_true]
        exact (add_assoc ..).symm
  obtain ⟨a,ha,same⟩ := combine plan.2 (fun _ h => h)
  exact ⟨a,ha,fun v hv => (same v hv).trans (restore_sum plan v desired).symm⟩

theorem restore_original {p : Frames} {a : Assignment} (on : p.2.Holds a) :
    ∀ v ∈ coordinateNames p,restore (chart (prepare p)) a v = a v := by
  have live : XORSAT.Satisfiable p.2 := ⟨a,on⟩
  obtain ⟨z,fit,same⟩ := restored_has_model live a
  have agrees : ∀ v ∈ (prepare p).2,z v = a v := fun v hv =>
    (same v (free_inside p hv)).trans (restore_free live a hv)
  have whole := cutBasis_determines fit on agrees
  exact fun v hv => (same v hv).symm.trans (whole v hv)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates
