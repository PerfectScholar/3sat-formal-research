import ResidualPrivateTraceEquivalence
import ResidualDenseHubNative
import ResidualDenseRecoveryBlocks

/-! The certified positive phase and its source have identical bounded-probe outcomes. -/
namespace CanonicalResidual.Probe

open Cslib.Logic.PL

theorem Trace.relabel_back {k : Nat} {g : CNF Nat} (proof : Trace k g) {ρ : Nat → Nat}
    (injective : Function.Injective ρ) : ∀ f, g = f.relabel ρ → Trace k f := by
  induction proof with
  | @empty k g found =>
    intro f equality
    rw [equality] at found
    obtain ⟨r,hr,same⟩ := List.mem_map.mp found
    have len : r.length = 0 := by simpa using congrArg List.length same
    rw [List.length_eq_zero_iff.mp len] at hr
    exact .empty hr
  | @unit k g l found tail ih =>
    intro f equality
    rw [equality] at found
    obtain ⟨r,hr,same⟩ := List.mem_map.mp found
    have len : r.length = 1 := by simpa using congrArg List.length same
    rcases r with _ | ⟨⟨v,b⟩,_ | ⟨x,rest⟩⟩
    · simp at len
    · have mapped : (ρ v,b) = l := List.singleton_inj.mp same
      refine .unit (v,b) hr (ih (f.restrict v b) ?_)
      rw [equality,← mapped]
      exact TrailRestriction.restrict_relabel injective f v b
    · simp at len
  | @split k g v no yes ihNo ihYes =>
    intro f equality
    by_cases hit : ∃ w, ρ w = v
    · obtain ⟨w,rfl⟩ := hit
      refine .split w (ihNo _ ?_) (ihYes _ ?_) <;>
        rw [equality,TrailRestriction.restrict_relabel injective]
    · have away : v ∉ g.vars := by
        rw [equality,CNF.vars_relabel]
        intro used
        obtain ⟨w,_,same⟩ := List.mem_map.mp used
        exact hit ⟨w,same⟩
      exact (ihNo f ((CNF.restrict_eq_self_of_notMem_vars away).trans equality)).increase (Nat.le_succ _)

theorem trace_relabel_iff {k : Nat} {f : CNF Nat} {ρ : Nat → Nat} (injective : Function.Injective ρ) :
    Trace k (f.relabel ρ) ↔ Trace k f :=
  ⟨fun proof => proof.relabel_back injective f rfl,fun proof => proof.relabel ρ injective⟩

end CanonicalResidual.Probe

namespace CanonicalResidual.DenseHub

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseCore (complete HasTwoRoots originalName shift link pairSign)
open SignedAttachments (source_mod sourceName)
open SignedPropagationSubstitution (signedValue)

def witnessValue (v : Nat) : Bool := (v == 0) || !DenseCore.flip (v-1)

private theorem witness_shift (v : Nat) : witnessValue (shift v) = !DenseCore.flip v := by
  simp [witnessValue,shift]

theorem source_sub {f : CNF Nat} : f.relabel originalName ⊆ complete f := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  apply DenseCore.core_used
  rw [← DenseRecovery.core_source]
  exact List.mem_map_of_mem (List.mem_map_of_mem (SignedAttachments.source_row (List.mem_map_of_mem hq)))

private theorem hub_off (f : CNF Nat) : 0 ∉ (f.relabel originalName).vars := by
  rw [CNF.vars_relabel]
  intro on
  obtain ⟨v,_,same⟩ := List.mem_map.mp on
  exact DenseCore.shift_ne_zero _ same

private theorem marker_off (f : CNF Nat) {v : Nat} (small : v % 6 < 5) :
    shift v ∉ (f.relabel originalName).vars := by
  rw [CNF.vars_relabel]
  intro on
  obtain ⟨w,_,same⟩ := List.mem_map.mp on
  have matchName : sourceName w = v := DenseCore.shift_injective same
  rw [← matchName,source_mod] at small
  omega

theorem witness_pays (f : CNF Nat) : PrivateTrace.PaysRemoved (complete f) (f.relabel originalName) witnessValue := by
  intro r hr excluded
  rcases DenseCore.row_cases hr with fromCore | ⟨u,_,v,_,_,rfl⟩
  · rcases DenseRecovery.core_cases fromCore with ⟨s,hs,rfl⟩ | ⟨_,_,s,inside,rfl⟩
    · exact (excluded (List.mem_map_of_mem hs)).elim
    · obtain ⟨l,hl,marker,on⟩ := SignedAttachments.block_marker inside true
      have visible : (shift l.1,signedValue l.2 (DenseCore.flip l.1)) ∈
          (PolarityChange.row DenseCore.flip s).relabel shift :=
        List.mem_map_of_mem (List.mem_map_of_mem hl)
      refine ⟨_,visible,marker_off f marker,?_⟩
      simp only [witness_shift,on]
      cases DenseCore.flip l.1 <;> rfl
  · cases sign : pairSign u v with
    | true => exact ⟨(0,true),DenseCore.mem_link.mpr ⟨sign.symm,Or.inl rfl⟩,hub_off f,rfl⟩
    | false =>
      have zero := ((DenseRecovery.link_negative_iff u v).mp sign).2
      have supportPay (w : Nat) (small : w % 6 = 0) (inLink : shift w = shift u ∨ shift w = shift v) :
          ∃ l ∈ link u v, l.1 ∉ (f.relabel originalName).vars ∧ witnessValue l.1 = l.2 := by
        refine ⟨(shift w,false),DenseCore.mem_link.mpr ⟨sign.symm,Or.inr inLink⟩,marker_off f (by omega),?_⟩
        simp [witness_shift,DenseCore.flip,small]
      exact zero.elim (fun h => supportPay u h (.inl rfl)) (fun h => supportPay v h (.inr rfl))

theorem positive_trace_iff {f : CNF Nat} (roots : HasTwoRoots f) (k : Nat) :
    Probe.Trace k ((complete f).restrict 0 true) ↔ Probe.Trace k f := by
  have pin : (0,true) ∈ PrivateTrace.pins (complete f) (f.relabel originalName) witnessValue :=
    PrivateTrace.private_pin (CNF.mem_distinctVars.mp (live_hub roots)) (hub_off f) witnessValue
  have eq := PrivateTrace.trace_iff_after (k := k) (ps := [(0,true)]) source_sub (witness_pays f)
    (fun _ h => (List.mem_singleton.mp h).symm ▸ pin) (List.nodup_singleton _)
  have inj : Function.Injective originalName := DenseCore.shift_injective.comp SignedAttachments.sourceName_injective
  simpa only [CNF.restrictList_cons,CNF.restrictList_nil] using eq.trans (Probe.trace_relabel_iff inj)

theorem positive_scan_eq {f : CNF Nat} (roots : HasTwoRoots f) (k : Nat) :
    Probe.scan k ((complete f).restrict 0 true) = Probe.scan k f :=
  Bool.eq_iff_iff.mpr ((Probe.scan_iff ..).trans ((positive_trace_iff roots k).trans (Probe.scan_iff ..).symm))

theorem raw_trace_iff (f : CNF Nat) (k : Nat) : Probe.Trace k (complete f) ↔ Probe.Trace k f :=
  (PrivateTrace.trace_iff_after (ps := []) source_sub (witness_pays f) (List.nil_subset _) List.nodup_nil).trans
    (Probe.trace_relabel_iff (DenseCore.shift_injective.comp SignedAttachments.sourceName_injective))

theorem raw_scan_eq (f : CNF Nat) (k : Nat) : Probe.scan k (complete f) = Probe.scan k f :=
  Bool.eq_iff_iff.mpr ((Probe.scan_iff ..).trans ((raw_trace_iff f k).trans (Probe.scan_iff ..).symm))

def scanRecovered (k : Nat) (f : CNF Nat) : Bool := Probe.scan k ((DenseRecovery.recover f).getD f)

theorem scanRecovered_eq (k : Nat) (f : CNF Nat) : scanRecovered k f = Probe.scan k f := by
  cases found : DenseRecovery.recover f with
  | none => simp [scanRecovered,found]
  | some g => simpa [scanRecovered,found] using (PrivateTrace.recover_scan found k)

theorem scanRecovered_poly (k : Nat) : ComputableInPolyTime (scanRecovered k) encCNF encBool :=
  (Probe.scan_poly k).comp (optionGetDWithInput DenseRecovery.recover_poly id')

end CanonicalResidual.DenseHub
