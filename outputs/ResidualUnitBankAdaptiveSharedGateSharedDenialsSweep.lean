import ResidualUnitBankAdaptiveSharedGateSharedDenials

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials

open Cslib.Logic.PL
open BinaryTorsoPath.TwoCut (Pins Query regions)

set_option maxHeartbeats 1750000

abbrev Offer := Report × CNF Nat

def useReport (q : Query) (p : Report) : Option Offer :=
  if p.2.isEmpty then none else some (p,rebuild q p)

def offer (q : Query) : Option Offer :=
  if q.2.1 == q.2.2 then none else useReport q (report q)

def pick (f : CNF Nat) : Option Offer :=
  (BinaryTorsoPath.TwoCut.candidates f).findSome? fun pins => offer (f,pins)

theorem offer_spec {q : Query} {o : Offer} (hit : offer q = some o) :
    q.2.1 ≠ q.2.2 ∧ (report q).2 ≠ [] ∧ o = (report q,rebuild q (report q)) := by
  by_cases same : q.2.1 = q.2.2
  · simp [offer,same] at hit
  by_cases absent : (report q).2 = []
  · simp [offer,same,useReport,absent] at hit
  · exact ⟨same,absent,(by simpa [offer,same,useReport,absent] using hit : (report q,rebuild q (report q)) = o).symm⟩

theorem offer_complete {q : Query} (apart : q.2.1 ≠ q.2.2) (nonempty : (report q).2 ≠ []) :
    offer q = some (report q,rebuild q (report q)) := by
  simp [offer,useReport,apart,nonempty]

theorem pick_spec {f : CNF Nat} {o : Offer} (hit : pick f = some o) :
    ∃ p ∈ BinaryTorsoPath.TwoCut.candidates f, p.1 ≠ p.2 ∧ (report (f,p)).2 ≠ [] ∧
      o = (report (f,p),rebuild (f,p) (report (f,p))) := by
  obtain ⟨pre,p,post,listed,result,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨p,by simp [listed],offer_spec result⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔
    ∀ p ∈ BinaryTorsoPath.TwoCut.candidates f, p.1 ≠ p.2 → (report (f,p)).2 = [] := by
  simp only [pick,List.findSome?_eq_none_iff]
  constructor
  · intro no p listed apart
    by_contra nonempty
    have absent := no p listed
    rw [offer_complete apart nonempty] at absent
    contradiction
  · intro no p listed
    by_cases apart : p.1 ≠ p.2
    · simp [offer,useReport,apart,no p listed apart]
    · simp [offer,not_ne_iff.mp apart]

theorem picked_exact {f : CNF Nat} {o : Offer} (hit : pick f = some o) (a : Nat → Bool) :
    o.2.eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ o.1.2.flatten,b v = a v) ∧ f.eval b = true := by
  obtain ⟨p,_,apart,_,rfl⟩ := pick_spec hit
  exact rebuild_exact apart a

private theorem picked_vars {f : CNF Nat} {o : Offer} (hit : pick f = some o) {v : Nat}
    (visible : v ∈ o.2.distinctVars) : v ∈ f.distinctVars ∧ v ∉ o.1.2.flatten := by
  obtain ⟨p,listed,_,_,rfl⟩ := pick_spec hit
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp visible)
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with outer | table
  · have kept := TwoTerminal.mem_outside.mp outer
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,kept.1,b,hl⟩),kept.2 (v,b) hl⟩
  · have present : v ∈ (guard (f,p)).vars := CNF.mem_vars.mpr ⟨r,table,b,hl⟩
    refine ⟨?_,guard_outside (f,p) present⟩
    obtain ⟨phase,_,rfl⟩ := List.mem_map.mp table
    have pair := BinaryTorsoPath.TwoCut.mem_candidates.mp listed
    simp only [TwoTerminal.forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    exact hl.elim (fun eq => eq.1.symm ▸ pair.1) (fun eq => eq.1.symm ▸ pair.2)

private theorem picked_shape {f : CNF Nat} {o : Offer} (hit : pick f = some o) (small : ∀ r ∈ f,r.length ≤ 3) :
    o.2.Nodup ∧ ∀ r ∈ o.2,r.length ≤ 3 := by
  obtain ⟨p,_,_,_,rfl⟩ := pick_spec hit
  refine ⟨List.nodup_dedup _,?_⟩
  intro r hr
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with outer | table
  · exact small r (TwoTerminal.mem_outside.mp outer).1
  · obtain ⟨phase,_,rfl⟩ := List.mem_map.mp table
    exact Nat.le_succ 2

theorem picked_decreases {f : CNF Nat} {o : Offer} (hit : pick f = some o) : o.2.numVars < f.numVars := by
  obtain ⟨p,_,_,nonempty,eq⟩ := pick_spec hit
  obtain ⟨s,selected⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨_,_,active,seen,_⟩ := PairPart.region_geometry ((selected_iff (f,p) s).mp selected).1
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil s active
  have before : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (seen hv))
  have removed : v ∈ o.1.2.flatten := eq.symm ▸ List.mem_flatten.mpr ⟨s,selected,hv⟩
  have absent : v ∉ o.2.vars.toFinset := fun h =>
    (picked_vars hit (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp h))).2 removed
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro w hw
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mp
      (picked_vars hit (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp hw))).1)
  · intro equal
    exact absent (equal.symm ▸ before)

def step (f : CNF Nat) : CNF Nat :=
  if NAE.SharedSelectors.widthCheck f then (pick f).elim f Prod.snd else f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => simp [step,width,hit]
    | some o =>
      have same : o.2.Satisfiable ↔ f.Satisfiable := by
        constructor
        · rintro ⟨a,model⟩
          obtain ⟨b,_,works⟩ := (picked_exact hit a).mp model
          exact ⟨b,works⟩
        · rintro ⟨a,model⟩
          exact ⟨a,(picked_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩
      simpa [step,width,hit] using same
  · simp [step,width]

theorem step_shape (f : CNF Nat) : step f = f ∨ ((step f).Nodup ∧ ∀ r ∈ step f,r.length ≤ 3) := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => exact .inl (by simp [step,width,hit])
    | some o => exact .inr (by simpa [step,width,hit] using picked_shape hit ((ScopeProjection.width_iff _).mp width))
  · exact .inl (by simp [step,width])

theorem step_names (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => simpa [step,width,hit] using hv
    | some o => exact (picked_vars hit (by simpa [step,width,hit] using hv)).1
  · simpa [step,width] using hv

theorem step_decreases {f : CNF Nat} (changed : step f ≠ f) : (step f).numVars < f.numVars := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => exact (changed (by simp [step,width,hit])).elim
    | some o => simpa [step,width,hit] using picked_decreases hit
  · exact (changed (by simp [step,width])).elim

theorem step_fixed_iff {f : CNF Nat} (small : ∀ r ∈ f,r.length ≤ 3) : step f = f ↔ pick f = none := by
  have fits := (ScopeProjection.width_iff f).mpr small
  cases hit : pick f with
  | none => simp [step,fits,hit]
  | some o =>
    have rank := picked_decreases hit
    have unequal : o.2 ≠ f := fun eq => (Nat.lt_irrefl f.numVars) (eq ▸ rank)
    simp [step,fits,hit,unequal]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.SharedDenials
