import ResidualUnitBankAdaptiveSharedGate

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate

open Cslib.Logic.PL
open TwoTerminal (Names)
open SymbolicBlock (compile compile_exact compile_scope)

set_option maxHeartbeats 1500000

def widthFour (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 4))

theorem width_four_iff (f : CNF Nat) : widthFour f = true ↔ ∀ r ∈ f,r.length ≤ 4 := by
  simp [widthFour,List.all_eq_true]

def Packable (f : CNF Nat) (s : Names) : Prop :=
  2 ≤ s.length ∧ (∀ r ∈ compile (f,s),r.length ≤ 4) ∧ ∃ p,Supports (compile (f,s)) p

def offer (f : CNF Nat) (s : Names) : Option Offer :=
  if 2 ≤ s.length then
    let body := compile (f,s)
    if widthFour body then (choosePair body).map (fun p => (s,pack body (s.headD 0) p)) else none
  else none

theorem offer_none_iff (f : CNF Nat) (s : Names) : offer f s = none ↔ ¬ Packable f s := by
  by_cases enough : 2 ≤ s.length
  · by_cases w : widthFour (compile (f,s)) = true
    · have size := (width_four_iff _).mp w
      cases h : choosePair (compile (f,s)) with
      | none => simp [offer,enough,w,h,Packable,(choose_pair_none_iff _).mp h]
      | some p =>
        have support := choose_pair_sound h
        simp [offer,enough,w,h,Packable,show ∃ p,Supports (compile (f,s)) p from ⟨p,support⟩]
        exact size
    · simp [offer,enough,w,Packable,(width_four_iff _).not.mp w]
  · simp [offer,enough,Packable]

def pick (f : CNF Nat) : Option Offer := (ScopeWindow.catalogue f).findSome? (offer f)

theorem pick_result {f : CNF Nat} {a : Offer} (hit : pick f = some a) :
    2 ≤ a.1.length ∧ a.1.length ≤ 3 ∧ a.1.Nodup ∧ a.1 ⊆ f.distinctVars ∧
      ∃ p,Supports (compile (f,a.1)) p ∧ (∀ r ∈ compile (f,a.1),r.length ≤ 4) ∧
        a.2 = pack (compile (f,a.1)) (a.1.headD 0) p := by
  obtain ⟨pre,s,tail,eq,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  have listed : s ∈ ScopeWindow.catalogue f := by simp [eq]
  obtain ⟨_,small,unique,visible⟩ := ScopeWindow.candidate_shape listed
  by_cases enough : 2 ≤ s.length
  · by_cases w : widthFour (compile (f,s)) = true
    · cases h : choosePair (compile (f,s)) with
      | none => simp [offer,enough,w,h] at found
      | some p =>
        have eq : (s,pack (compile (f,s)) (s.headD 0) p) = a := by simpa [offer,enough,w,h] using found
        subst a
        exact ⟨enough,small,unique,visible,⟨p,choose_pair_sound h,(width_four_iff _).mp w,rfl⟩⟩
    · simp [offer,enough,w] at found
  · simp [offer,enough] at found

def NoPackedBlock (f : CNF Nat) : Prop := ∀ s ∈ ScopeWindow.catalogue f,¬ Packable f s

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔ NoPackedBlock f := by
  unfold pick NoPackedBlock
  simpa only [offer_none_iff] using (List.findSome?_eq_none_iff (l := ScopeWindow.catalogue f) (p := offer f))

private theorem head_uses_slot {s : Names} (enough : 2 ≤ s.length) : s.headD 0 ∈ s := by
  cases s with
  | nil => simp at enough
  | cons x rest => exact List.mem_cons_self

private theorem another_slot {s : Names} (enough : 2 ≤ s.length) (distinct : s.Nodup) :
    ∃ v ∈ s,v ≠ s.headD 0 := by
  rcases s with _ | ⟨u,_ | ⟨v,rest⟩⟩ <;> simp at enough
  have apart : u ≠ v := fun eq => (List.nodup_cons.mp distinct).1 (by simp [eq])
  exact ⟨v,by simp,apart.symm⟩

theorem picked_projection {f : CNF Nat} {a : Offer} (hit : pick f = some a) (base : Nat → Bool) :
    (∃ w : Nat → Bool,(∀ v ∉ a.1,w v = base v) ∧ a.2.eval w = true) ↔
      ∃ b : Nat → Bool,(∀ v ∉ a.1,b v = base v) ∧ f.eval b = true := by
  obtain ⟨enough,small,_,_,p,fit,_,out⟩ := pick_result hit
  let g := compile (f,a.1)
  let z := a.1.headD 0
  have zIn : z ∈ a.1 := head_uses_slot enough
  have fresh : z ∉ g.vars := fun used =>
    (compile_scope small (CNF.mem_distinctVars.mpr used)).2 zIn
  rw [out]
  change (∃ w : Nat → Bool,(∀ v ∉ a.1,w v = base v) ∧ (pack g z p).eval w = true) ↔ _
  constructor
  · rintro ⟨w,agrees,seen⟩
    have model : g.eval w = true :=
      (pack_exact fit fresh w).mpr ⟨w z,by simpa only [Function.update_eq_self] using seen⟩
    obtain ⟨b,outside,holds⟩ := (compile_exact small w).mp model
    exact ⟨b,fun v hv => (outside v hv).trans (agrees v hv),holds⟩
  · intro has
    have model := (compile_exact (q := (f,a.1)) small base).mpr has
    obtain ⟨bit,seen⟩ := (pack_exact fit fresh base).mp model
    refine ⟨Function.update base z bit,?_,seen⟩
    intro v hv
    have apart : v ≠ z := fun eq => hv (by rw [eq]; exact zIn)
    exact Function.update_of_ne apart bit base

theorem picked_shape {f : CNF Nat} {a : Offer} (hit : pick f = some a) :
    a.2.Nodup ∧ (∀ r ∈ a.2,r.length ≤ 3) := by
  obtain ⟨_,_,_,_,p,fit,width,eq⟩ := pick_result hit
  rw [eq]
  exact ⟨List.nodup_dedup _,pack_width width fit⟩

theorem picked_names {f : CNF Nat} {a : Offer} (hit : pick f = some a) {v : Nat}
    (used : v ∈ a.2.distinctVars) :
    v ∈ f.distinctVars ∧ (v ∈ a.1 → v = a.1.headD 0) := by
  obtain ⟨enough,small,_,within,p,fit,_,eq⟩ := pick_result hit
  rw [eq] at used
  rcases pack_names fit used with old | eq
  · have info := compile_scope small old
    exact ⟨info.1,fun h => (info.2 h).elim⟩
  · exact ⟨eq.symm ▸ within (head_uses_slot enough),fun _ => eq⟩

theorem picked_sat {f : CNF Nat} {a : Offer} (hit : pick f = some a) : a.2.Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨w,holds⟩
    obtain ⟨b,_,model⟩ := (picked_projection hit w).mp ⟨w,fun _ _ => rfl,holds⟩
    exact ⟨b,model⟩
  · rintro ⟨b,model⟩
    obtain ⟨w,_,holds⟩ := (picked_projection hit b).mpr ⟨b,fun _ _ => rfl,model⟩
    exact ⟨w,holds⟩

def step (f : CNF Nat) : CNF Nat :=
  let earlier := SymbolicBlock.safeStep f
  if earlier == f then (pick f).elim f Prod.snd else earlier

private theorem earlier_sat (f : CNF Nat) : (SymbolicBlock.safeStep f).Satisfiable ↔ f.Satisfiable := by
  by_cases ok : NAE.SharedSelectors.widthCheck f = true
  · simpa [SymbolicBlock.safeStep,ok] using SymbolicBlock.step_sat ((ScopeProjection.width_iff _).mp ok)
  · simp [SymbolicBlock.safeStep,ok]

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases same : SymbolicBlock.safeStep f = f
  · cases h : pick f with
    | none => simp [step,same,h]
    | some a => simpa [step,same,h] using picked_sat h
  · simpa [step,same] using earlier_sat f

theorem step_shape (f : CNF Nat) : step f = f ∨ ((step f).Nodup ∧ ∀ r ∈ step f,r.length ≤ 3) := by
  by_cases same : SymbolicBlock.safeStep f = f
  · cases h : pick f with
    | none => exact Or.inl (by simp [step,same,h])
    | some a => exact Or.inr (by simpa [step,same,h] using picked_shape h)
  · simpa [step,same] using SymbolicBlock.safe_step_shape f

theorem step_width {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ step f,r.length ≤ 3 := by
  rcases step_shape f with eq | ok
  · rwa [eq]
  · exact ok.2

theorem step_names (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  by_cases same : SymbolicBlock.safeStep f = f
  · cases h : pick f with
    | none => simpa [step,same,h] using hv
    | some a => exact (picked_names h (by simpa [step,same,h] using hv)).1
  · exact SymbolicBlock.safe_step_names f (by simpa [step,same] using hv)

theorem picked_decreases {f : CNF Nat} {a : Offer} (h : pick f = some a) : a.2.numVars < f.numVars := by
  obtain ⟨enough,_,distinct,inside,_⟩ := pick_result h
  obtain ⟨v,hv,apart⟩ := another_slot enough distinct
  have present : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (inside hv))
  have gone : v ∉ a.2.vars.toFinset := by
    intro seen
    exact apart ((picked_names h (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp seen))).2 hv)
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro u hu
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mp
      (picked_names h (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp hu))).1)
  · intro eq
    exact gone (eq.symm ▸ present)

theorem step_decreases {f : CNF Nat} (changed : step f ≠ f) : (step f).numVars < f.numVars := by
  by_cases same : SymbolicBlock.safeStep f = f
  · cases h : pick f with
    | none => exact (changed (by simp [step,same,h])).elim
    | some a => simpa [step,same,h] using picked_decreases h
  · by_cases width : NAE.SharedSelectors.widthCheck f = true
    · have fits := (ScopeProjection.width_iff _).mp width
      have earlier : SymbolicBlock.step f ≠ f := by simpa [SymbolicBlock.safeStep,width] using same
      simpa [step,SymbolicBlock.safeStep,width,earlier] using SymbolicBlock.step_changes_decrease fits earlier
    · exact (same (by simp [SymbolicBlock.safeStep,width])).elim

theorem step_fixed_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    step f = f ↔ ScopeWindow.NoWindow f ∧ SymbolicBlock.NoShortBlock f ∧ NoPackedBlock f := by
  have wf := (ScopeProjection.width_iff _).mpr width
  constructor
  · intro eq
    have old : SymbolicBlock.safeStep f = f := by
      by_contra no
      exact no (by simp [step,no] at eq)
    have prior := (SymbolicBlock.step_fixed_iff width).mp (by simpa [SymbolicBlock.safeStep,wf] using old)
    have stopped : pick f = none := by
      cases h : pick f with
      | none => rfl
      | some a =>
        have lt := picked_decreases h
        have same : a.2 = f := by simpa [step,old,h] using eq
        rw [same] at lt
        exact (Nat.lt_irrefl _ lt).elim
    exact ⟨prior.1,prior.2,(pick_none_iff _).mp stopped⟩
  · rintro ⟨before,short,packed⟩
    have old := (SymbolicBlock.step_fixed_iff width).mpr ⟨before,short⟩
    simp [step,SymbolicBlock.safeStep,wf,old,(pick_none_iff _).mpr packed]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate
