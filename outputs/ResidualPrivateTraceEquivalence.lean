import ResidualProbeTransport
import ResidualTrailRestriction
import ResidualDenseRecoveryNative

/-! Restricting a certified assignment outside the retained names preserves every split-depth threshold. -/
namespace CanonicalResidual.PrivateTrace

open Cslib.Logic.PL
open Probe (Trace)

def privateNames (f g : CNF Nat) : List Nat := f.distinctVars.filter fun v => !g.vars.contains v

def pins (f g : CNF Nat) (value : Nat → Bool) : Clause Nat := (privateNames f g).map fun v => (v,value v)

def PaysRemoved (f g : CNF Nat) (value : Nat → Bool) : Prop :=
  ∀ r ∈ f, r ∉ g → ∃ l ∈ r, l.1 ∉ g.vars ∧ value l.1 = l.2

theorem privateNames_iff {f g : CNF Nat} {v : Nat} : v ∈ privateNames f g ↔ v ∈ f.vars ∧ v ∉ g.vars := by
  simp [privateNames,CNF.mem_distinctVars]

theorem private_pin {f g : CNF Nat} {v : Nat} (live : v ∈ f.vars) (off : v ∉ g.vars) (value : Nat → Bool) :
    (v,value v) ∈ pins f g value := List.mem_map_of_mem (privateNames_iff.mpr ⟨live,off⟩)

private theorem pin_names (f g : CNF Nat) (value : Nat → Bool) :
    (pins f g value).map Prod.fst = privateNames f g := by simp [pins,List.map_map,Function.comp_def]

private theorem row_var {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem safe {f g : CNF Nat} {value : Nat → Bool} (paid : PaysRemoved f g value) :
    AutarkyWidth.Autarky f (privateNames f g).toFinset value := by
  intro r hr hit
  obtain ⟨l,hl,member⟩ := hit
  have off := (privateNames_iff.mp (List.mem_toFinset.mp member)).2
  have absent : r ∉ g := fun h => off (row_var h hl)
  obtain ⟨q,hq,privateName,on⟩ := paid r hr absent
  exact ⟨q,hq,List.mem_toFinset.mpr (privateNames_iff.mpr ⟨row_var hr hq,privateName⟩),on⟩

private theorem erased_sub {f g : CNF Nat} {value : Nat → Bool} (paid : PaysRemoved f g value) :
    UniformAutarky.erase (privateNames f g) f ⊆ g := by
  intro r hr
  obtain ⟨original,miss⟩ := UniformAutarky.mem_erase.mp hr
  by_contra no
  obtain ⟨l,hl,privateName,_⟩ := paid r original no
  exact (miss l hl) (List.mem_toFinset.mpr (privateNames_iff.mpr ⟨row_var original hl,privateName⟩))

private theorem restrictList_mono {f g : CNF Nat} (sub : f ⊆ g) (ps : Clause Nat) :
    f.restrictList ps ⊆ g.restrictList ps := by
  induction ps generalizing f g with
  | nil => exact sub
  | cons l rest ih => exact ih (Probe.restrict_mono sub l.1 l.2)

private theorem restrictList_off {f : CNF Nat} {ps : Clause Nat} (away : ∀ l ∈ ps, l.1 ∉ f.vars) :
    f.restrictList ps = f := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.restrictList_cons,CNF.restrict_eq_self_of_notMem_vars (away l List.mem_cons_self)]
    exact ih (fun q h => away q (List.mem_cons_of_mem _ h))

theorem trace_iff_after {f g : CNF Nat} {value : Nat → Bool} {ps : Clause Nat} {k : Nat}
    (sub : g ⊆ f) (paid : PaysRemoved f g value) (subset : ps ⊆ pins f g value)
    (unique : ps.Nodup) : Trace k (f.restrictList ps) ↔ Trace k g := by
  let trail := pins f g value
  have different : (trail.map Prod.fst).Nodup := by
    change ((pins f g value).map Prod.fst).Nodup
    rw [pin_names]
    exact (CNF.nodup_distinctVars f).filter _
  constructor
  · intro proof
    obtain ⟨remain,perm⟩ := TrailRestriction.prefix_perm unique subset
    have exactErase : f.restrictList trail = UniformAutarky.erase (privateNames f g) f :=
      (Probe.erase_eq_path (safe paid)).symm
    have after : f.restrictList trail = (f.restrictList ps).restrictList remain := by
      rw [TrailRestriction.list_perm perm different,TrailRestriction.list_append]
    have all := proof.restrictList remain
    rw [← after,exactErase] at all
    exact all.mono (erased_sub paid)
  · intro proof
    have privateOnly (l : Literal Nat) (hl : l ∈ ps) : l.1 ∉ g.vars := by
      have named := List.mem_map_of_mem (f := Prod.fst) (subset hl)
      rw [pin_names] at named
      exact (privateNames_iff.mp named).2
    have kept := restrictList_mono sub ps
    rw [restrictList_off privateOnly] at kept
    exact proof.mono kept

theorem verified_pays {f g : CNF Nat} {h : Nat} (ok : DenseRecovery.verified f g h = true) :
    PaysRemoved f g (DenseRecovery.value f h) := by
  intro r hr no
  have checked := List.all_eq_true.mp ok r hr
  have outside : DenseRecovery.pays f g h r = true := (Bool.or_eq_true_iff.mp checked).resolve_left
    (fun hit => no (List.contains_iff_mem.mp hit))
  exact (DenseRecovery.pays_iff f g h r).mp outside

theorem recover_trace {f g : CNF Nat} {k : Nat} (hit : DenseRecovery.recover f = some g) :
    Trace k f ↔ Trace k g := by
  cases found : DenseRecovery.locate f with
  | none => simp [DenseRecovery.recover,found] at hit
  | some h =>
    by_cases ok : DenseRecovery.verified f (DenseRecovery.crossingRows f h) h = true
    · have eq : DenseRecovery.crossingRows f h = g := by
        simpa [DenseRecovery.recover,found,DenseRecovery.recoverAt,ok] using hit
      subst g
      have sub : DenseRecovery.crossingRows f h ⊆ f := List.filter_sublist.subset
      exact trace_iff_after (ps := []) sub (verified_pays ok) (by simp) List.nodup_nil
    · simp [DenseRecovery.recover,found,DenseRecovery.recoverAt,ok] at hit

theorem recover_scan {f g : CNF Nat} (hit : DenseRecovery.recover f = some g) (k : Nat) :
    Probe.scan k g = Probe.scan k f :=
  Bool.eq_iff_iff.mpr ((Probe.scan_iff _ _).trans ((recover_trace hit).symm.trans (Probe.scan_iff _ _).symm))

end CanonicalResidual.PrivateTrace
