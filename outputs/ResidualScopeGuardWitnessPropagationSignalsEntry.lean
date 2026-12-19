import ResidualScopeGuardWitnessPropagationSignalsNative
import ResidualScopeGuardWitnessPropagationEnvelopeEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000
local notation "normalize" => SemanticSupport.ForcedFlood.Detach.normalize

def transform (p : Obligations.Input) : Option (CNF Nat) := (compile p).bind project

theorem transform_exact {p : Obligations.Input} {f : CNF Nat} (found : transform p = some f) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ u : Nat → Bool, (∀ v, v ∉ p.2 → u v = a v) ∧ p.1.eval u = true := by
  cases built : compile p with
  | none => simp [transform,built] at found
  | some b => exact source_exact built (by simpa [transform,built] using found) a

theorem transform_sat {p : Obligations.Input} {f : CNF Nat} (found : transform p = some f) :
    f.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨u,_,yes⟩ := (transform_exact found a).mp model
    exact ⟨u,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(transform_exact found a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem transform_shape {p : Obligations.Input} {f : CNF Nat} (found : transform p = some f) {k : Nat}
    (width : ∀ c ∈ p.1, c.length ≤ k) : (∀ c ∈ f, c.length ≤ k) ∧ (∀ v ∈ f.vars, v ∈ p.1.vars ∧ v ∉ p.2) := by
  cases h : compile p with
  | none => simp [transform,h] at found
  | some b =>
    have got : project b = some f := by simpa [transform,h] using found
    have relation : b = (base p).map (part p.2) := by
      unfold compile at h
      split at h
      · exact (Option.some.inj h).symm
      · simp at h
    have record (r : Propagation.Record) (hr : r ∈ b) : ∃ c ∈ p.1, part p.2 c = r := by
      rw [relation] at hr
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp hr
      exact ⟨c,(List.mem_filter.mp hc).1,eq⟩
    refine ⟨project_width got (fun r hr => ?_),?_⟩
    · obtain ⟨c,hc,eq⟩ := record r hr
      rw [← eq,part_length]
      exact width c hc
    · intro v hv
      obtain ⟨c,hc,s,hl⟩ := CNF.mem_vars.mp (project_exterior got hv)
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
      obtain ⟨source,hs,eq⟩ := record r hr
      rw [← eq] at hl
      obtain ⟨used,off⟩ := List.mem_filter.mp hl
      exact ⟨CNF.mem_vars.mpr ⟨source,hs,s,used⟩,by simpa using off⟩

abbrev encInput := encPair encCNF (encList encNat)

theorem transform_poly : ComputableInPolyTime transform encInput (encOption encCNF) := by
  have run := optionElimWithInput (body := fun (_ : Obligations.Input) b => project b) compile_poly
    (const none) (project_poly.comp (snd encInput encBoard))
  exact run.of_enc_eq fun p => by cases h : compile p <;> simp [transform,h]

def decideResidual (f : CNF Nat) : Option Bool := if Envelope.short f then some (TwoSAT.solve f) else PooledUnits.solve f

private theorem decide_exact {f : CNF Nat} {b : Bool} (h : decideResidual f = some b) : b = true ↔ f.Satisfiable := by
  unfold decideResidual at h
  split at h
  · rename_i width
    cases h
    exact (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (Envelope.short_iff.mp width))
  · exact PooledUnits.solve_exact h

private theorem decide_poly : ComputableInPolyTime decideResidual encCNF (encOption encBool) :=
  (computableInPolyTime_all_length_le 2).ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) PooledUnits.solve_poly

def run (p : Obligations.Input) : Option Bool := (transform p).bind decideResidual

theorem run_exact {p : Obligations.Input} {b : Bool} (found : run p = some b) : b = true ↔ p.1.Satisfiable := by
  cases h : transform p with
  | none => simp [run,h] at found
  | some g => exact (decide_exact (show decideResidual g = some b by simpa [run,h] using found)).trans (transform_sat h)

theorem run_poly : ComputableInPolyTime run encInput (encOption encBool) := by
  have code := optionElimWithInput (body := fun (_ : Obligations.Input) g => decideResidual g) transform_poly
    (const none) (decide_poly.comp (snd encInput encCNF))
  exact code.of_enc_eq fun p => by cases h : transform p <;> simp [run,h]

def automatic (f : CNF Nat) : Option Bool := run (f,pool f)

def solve (k : Nat) (f : CNF Nat) : Option Bool := (automatic (normalize k f)).orElse (fun _ => Envelope.solve k f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (found : solve k f = some b) : b = true ↔ f.Satisfiable := by
  cases h : automatic (normalize k f) with
  | none => exact Envelope.solve_exact (by simpa [solve,h] using found)
  | some a =>
    have eq : a = b := by simpa [solve,h] using found
    subst b
    have hit : run (normalize k f,pool (normalize k f)) = some a := h
    exact (run_exact hit).trans (SemanticSupport.ForcedFlood.Detach.normalize_sat k f)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have proposed := run_poly.comp (id'.prod pool_poly)
  have first := proposed.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k)
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) first
    (Envelope.solve_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact code.of_enc_eq fun f => by cases h : run (normalize k f,pool (normalize k f)) <;> simp [solve,automatic,h]

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (old : Envelope.solve k f = some b) : solve k f = some b := by
  cases h : solve k f with
  | none => unfold solve at h; cases hit : automatic (normalize k f) <;> simp [hit,old] at h
  | some a => exact congrArg some (Bool.eq_iff_iff.mpr ((solve_exact h).trans (Envelope.solve_exact old).symm))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.Signals
