import ResidualSignedIncidenceCountNative
import ResidualOneTerminalBatch
import ResidualSplitPathSubsumption

/-! Erase only the signed-owner components that are solvable for every exterior assignment. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open TwoTerminal.SignedIncidence (inside)
open TwoTerminal.SignedIncidence.Components (query discover discover_mem discover_count block_owners block_connected)
open TwoTerminal.SignedIncidence.ComponentCount (block_both matched_iff_count)

def full (f : CNF Nat) (b : Names) : Bool :=
  decide ((localRows f b).dedup.length ≤ b.dedup.length)

def selected (f : CNF Nat) : List Names := (discover (query f)).filter (full f)

def erase (f : CNF Nat) : CNF Nat := outsideRows f (selected f).flatten

theorem selected_free {f : CNF Nat} {b : Names} (picked : b ∈ selected f) :
    OneTerminalBatch.Free f b := by
  obtain ⟨found,enough⟩ := List.mem_filter.mp picked
  have known := discover_mem.mp found
  have matching := (matched_iff_count (block_owners known) (block_both known)
    (block_connected known)).mpr (of_decide_eq_true enough)
  intro a
  obtain ⟨w,same,all⟩ := TwoTerminal.SignedIncidence.matching_lift matching a
  exact ⟨w,same,(CNF.eval_eq_true_iff ..).mpr fun r hr => by
    obtain ⟨l,used,_,value⟩ := all r hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,value⟩⟩

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ (selected f).flatten, b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ picked => selected_free picked) a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,_,hb⟩ := (erase_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,ha⟩⟩⟩

theorem erase_sublist (f : CNF Nat) : (erase f).Sublist f := List.filter_sublist

theorem selected_budget (f : CNF Nat) :
    (selected f).length ≤ (inside f).length := by
  have smaller := (List.length_filter_le (full f) (discover (query f))).trans (discover_count (query f))
  rwa [TwoTerminal.SignedIncidence.Components.active_query] at smaller

def reduced (f : CNF Nat) : CNF Nat := erase (PureSweep.sweep f)

theorem reduced_sat (f : CNF Nat) : (reduced f).Satisfiable ↔ f.Satisfiable :=
  (erase_sat _).trans (PureSweep.sweep_sat f)

def attempt (f : CNF Nat) : Option Bool :=
  (Subsumption.attempt f).elim (Subsumption.attempt (reduced f)) some

theorem attempt_extends {f : CNF Nat} {b : Bool} (h : Subsumption.attempt f = some b) :
    attempt f = some b := by simp [attempt,h]

theorem attempt_sound {f : CNF Nat} {b : Bool} (h : attempt f = some b) :
    b = true ↔ f.Satisfiable := by
  cases base : Subsumption.attempt f with
  | some _ => exact Subsumption.attempt_sound (by simpa [attempt,base] using h)
  | none =>
    have hit : Subsumption.attempt (reduced f) = some b := by simpa [attempt,base] using h
    exact (Subsumption.attempt_sound hit).trans (reduced_sat f)

theorem attempt_of_reduced_reject {f : CNF Nat}
    (h : Subsumption.attempt (reduced f) = some false) : attempt f = some false := by
  cases base : Subsumption.attempt f with
  | none => simpa [attempt,base] using h
  | some val =>
    cases val with
    | false => exact attempt_extends base
    | true =>
      have sat := (reduced_sat f).mpr ((Subsumption.attempt_sound base).mp rfl)
      exact Bool.noConfusion ((Subsumption.attempt_sound h).mpr sat)

end CanonicalResidual.SemanticSupport.SplitPath.ComponentPeel
