import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorContractionNative
import ResidualPrivatePairBatchNative

/-! Recompute the sparse schedule after projecting its previous batch.
The designated boundary names remain visible throughout the iteration. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 620000

def scheduled (ports : List Nat) (f : CNF Nat) : List Nat :=
  (PrivatePairBatch.schedule f).filter fun v => !ports.contains v

theorem scheduled_exact (ports : List Nat) (f : CNF Nat) (v : Nat) : v ∈ scheduled ports f ↔
    (v ∈ f.vars ∧ PrivatePairBatch.Sparse f v) ∧ v ∉ ports := by
  simp [scheduled,PrivatePairBatch.schedule_exact]

def sweep (ports : List Nat) (f : CNF Nat) : CNF Nat :=
  PrivatePairBatch.process f (scheduled ports f)

theorem sweep_scope (ports : List Nat) (f : CNF Nat) : (sweep ports f).vars ⊆ f.vars :=
  PrivatePairBatch.process_scope _ _

theorem sweep_removed {ports : List Nat} {f : CNF Nat} {v : Nat} (used : v ∈ scheduled ports f) :
    v ∉ (sweep ports f).vars :=
  PrivatePairBatch.process_removes (fun _ hw => ((scheduled_exact ..).mp hw).1.2) v used

theorem sweep_keeps (ports : List Nat) (f : CNF Nat) (a : Nat → Bool) : (sweep ports f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v, v ∈ ports ∨ v ∈ (sweep ports f).vars → b v = a v) ∧ f.eval b = true := by
  have exact_ := PrivatePairBatch.process_exact (f := f) (vs := scheduled ports f)
    (fun w hw => ((scheduled_exact ..).mp hw).1.2)
  constructor
  · intro yes
    obtain ⟨b,agrees,model⟩ := (exact_ a).mp yes
    refine ⟨b,fun v shared => agrees v ?_,model⟩
    intro selected
    rcases shared with locked | live
    · exact ((scheduled_exact ..).mp selected).2 locked
    · exact sweep_removed selected live
  · rintro ⟨b,agrees,model⟩
    have y := (exact_ b).mpr ⟨b,fun _ _ => rfl,model⟩
    exact (CNF.eval_congr fun v hv => agrees v (.inr hv)) ▸ y

theorem sweep_strict {ports : List Nat} {f : CNF Nat} {v : Nat} (chosen : v ∈ scheduled ports f) :
    (sweep ports f).distinctVars.length < f.distinctVars.length := by
  have original : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr ((scheduled_exact ..).mp chosen).1.1
  have sub : (sweep ports f).distinctVars ⊆ f.distinctVars.erase v := by
    rw [(CNF.nodup_distinctVars f).erase_eq_filter]
    intro u hu
    have live := CNF.mem_distinctVars.mp hu
    have different : u ≠ v := fun eq => sweep_removed chosen (eq ▸ live)
    exact List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr (sweep_scope ports f live),bne_iff_ne.mpr different⟩
  have count := (CNF.nodup_distinctVars _).length_le_of_subset sub
  rw [List.length_erase_of_mem original] at count
  have nonempty := List.length_pos_of_mem original
  omega

theorem sweep_fixed_iff (ports : List Nat) (f : CNF Nat) : sweep ports f = f ↔ scheduled ports f = [] := by
  constructor
  · intro fixed
    cases h : scheduled ports f with
    | nil => rfl
    | cons v rest =>
      have drop := sweep_strict (f := f) (ports := ports) (v := v) (h.symm ▸ List.mem_cons_self)
      rw [fixed] at drop
      exact (Nat.lt_irrefl _ drop).elim
  · intro h
    simp [sweep,h,PrivatePairBatch.process]

def close (p : List Nat × CNF Nat) : CNF Nat := (sweep p.1)^[p.2.distinctVars.length] p.2

theorem close_fixed (p : List Nat × CNF Nat) : scheduled p.1 (close p) = [] := by
  have stop (n : Nat) (f : CNF Nat) (fuel : f.distinctVars.length ≤ n) : scheduled p.1 ((sweep p.1)^[n] f) = [] := by
    induction n generalizing f with
    | zero =>
      change scheduled p.1 f = []
      cases h : scheduled p.1 f with
      | nil => rfl
      | cons v rest =>
        have drop := sweep_strict (f := f) (ports := p.1) (v := v) (h.symm ▸ List.mem_cons_self)
        omega
    | succ n ih =>
      cases h : scheduled p.1 f with
      | nil => simpa only [Function.iterate_fixed ((sweep_fixed_iff ..).mpr h)] using h
      | cons v rest =>
        have drop := sweep_strict (f := f) (ports := p.1) (v := v) (h.symm ▸ List.mem_cons_self)
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop _ _ le_rfl

theorem rounds_scope (ports : List Nat) (f : CNF Nat) (n : Nat) :
    ((sweep ports)^[n] f).vars ⊆ f.vars := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => ih (sweep_scope ports ((sweep ports)^[n] f) h)

theorem rounds_exact (ports : List Nat) (f : CNF Nat) (n : Nat) (a : Nat → Bool) :
    ((sweep ports)^[n] f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v, v ∈ ports ∨ v ∈ ((sweep ports)^[n] f).vars → b v = a v) ∧ f.eval b = true := by
  induction n generalizing a with
  | zero =>
    constructor
    · exact fun h => ⟨a,fun _ _ => rfl,h⟩
    · rintro ⟨b,agrees,model⟩
      exact (CNF.eval_congr fun v hv => agrees v (.inr hv)) ▸ model
  | succ n ih =>
    rw [Function.iterate_succ_apply',sweep_keeps]
    constructor
    · rintro ⟨mid,agree,nice⟩
      obtain ⟨b,stable,model⟩ := (ih mid).mp nice
      exact ⟨b,fun v keep => (stable v (keep.imp id (fun live => sweep_scope ports ((sweep ports)^[n] f) live))).trans
        (agree v keep),model⟩
    · rintro ⟨b,agree,model⟩
      exact ⟨b,agree,(ih b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

theorem close_exact (p : List Nat × CNF Nat) (a : Nat → Bool) : (close p).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v, v ∈ p.1 ∨ v ∈ (close p).vars → b v = a v) ∧ p.2.eval b = true :=
  rounds_exact _ _ _ _

theorem close_sat (p : List Nat × CNF Nat) : (close p).Satisfiable ↔ p.2.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (close_exact p a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨b,model⟩
    exact ⟨b,(close_exact p b).mpr ⟨b,fun _ _ => rfl,model⟩⟩

def answer (p : CNF Nat × Pair) : Option Bool :=
  (PairCofactor.run (close ([],cofactor p.1 p.2))).orElse (fun _ => Contraction.answer p)

theorem answer_exact {p : CNF Nat × Pair} {b : Bool} (result : answer p = some b) :
    b = true ↔ (cofactor p.1 p.2).Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ hit => (PairCofactor.run_exact hit).trans (close_sat _))
    (fun _ hit => Contraction.answer_exact hit) result

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure
