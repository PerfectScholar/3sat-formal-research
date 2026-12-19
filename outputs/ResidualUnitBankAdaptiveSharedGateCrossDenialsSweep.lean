import ResidualUnitBankAdaptiveSharedGateCrossDenials

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials

open Cslib.Logic.PL
open TwoTerminal (Names bits forbidden)
open BinaryTorsoPath.TwoCut (Pins Bits Query Profile regions valueAt)
open SharedDenials (Report prepareEntry rebuild passes)

set_option maxHeartbeats 1800000

abbrev Offer := Report × CNF Nat

theorem retains_local_selection {f : CNF Nat} {p : Pins} (listed : p ∈ pairs f) {s : Names}
    (previous : s ∈ (SharedDenials.report (f,p)).2) : s ∈ (select (snapshot f).1 (record f p)).2 := by
  have logged : record f p ∈ records f := List.mem_map_of_mem listed
  obtain ⟨area,verified⟩ := (SharedDenials.selected_iff (f,p) s).mp previous
  refine (selected_iff logged _ s).mpr ⟨area,List.all_eq_true.mpr ?_⟩
  intro b hb
  change (if valueAt b (mask ((snapshot f).1,p)) == some false then true else _) = true
  by_cases no : valueAt b (mask ((snapshot f).1,p)) = some false
  · simp [no]
  · have allowedLocal : valueAt b (SharedDenials.report (f,p)).1 ≠ some false := by
      intro denied
      exact no (mask_excludes_local f logged b denied)
    have check := List.all_eq_true.mp verified b hb
    have goalVal : PairPart.witnesses (SharedDenials.read (prepareEntry (f,p) s).2.2 b)
        (PairPart.sampleBank (prepareEntry (f,p) s).2.1 (prepareEntry (f,p) s).1) = true := by
      change (if valueAt b (SharedDenials.report (f,p)).1 == some false then true else _) = true at check
      simpa only [beq_iff_eq,allowedLocal,ite_false] using check
    simp only [beq_iff_eq,no,ite_false]
    exact goalVal

def useReport (q : Query) (p : Report) : Option Offer :=
  if p.2.isEmpty then none else some (p,rebuild q p)

def offer (f base : CNF Nat) (r : Record) : Option Offer := useReport (f,r.1) (select base r)

def choose (f : CNF Nat) (s : Snapshot) : Option Offer :=
  s.2.findSome? (offer f s.1)

def pick (f : CNF Nat) : Option Offer := choose f (snapshot f)

theorem offer_complete {f : CNF Nat} {r : Record} (yes : (select (snapshot f).1 r).2 ≠ []) :
    offer f (snapshot f).1 r = some (select (snapshot f).1 r,rebuild (f,r.1) (select (snapshot f).1 r)) := by
  simp [offer,useReport,yes]

theorem pick_spec {f : CNF Nat} {o : Offer} (hit : pick f = some o) :
    ∃ r ∈ records f,(select (snapshot f).1 r).2 ≠ [] ∧
      o = (select (snapshot f).1 r,rebuild (f,r.1) (select (snapshot f).1 r)) := by
  obtain ⟨pre,r,post,enum,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  have listed : r ∈ records f := by
    change records f = _ at enum
    simp [enum]
  by_cases absent : (select (snapshot f).1 r).2 = []
  · simp [offer,useReport,absent] at found
  · exact ⟨r,listed,absent,(by simpa [offer,useReport,absent] using found :
      (select (snapshot f).1 r,rebuild (f,r.1) (select (snapshot f).1 r)) = o).symm⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔ ∀ r ∈ records f,(select (snapshot f).1 r).2 = [] := by
  change ((records f).findSome? (offer f (snapshot f).1) = none) ↔ _
  rw [List.findSome?_eq_none_iff]
  constructor
  · intro no r hr
    by_contra someArea
    have zero := no r hr
    rw [offer_complete someArea] at zero
    contradiction
  · exact fun no r hr => by simp [offer,useReport,no r hr]

theorem picked_exact {f : CNF Nat} {o : Offer} (hit : pick f = some o) (a : Nat → Bool) :
    o.2.eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ o.1.2.flatten,b v = a v) ∧ f.eval b = true := by
  obtain ⟨r,listed,_,rfl⟩ := pick_spec hit
  exact rebuild_exact listed a

private theorem picked_names {f : CNF Nat} {o : Offer} (hit : pick f = some o) {v : Nat}
    (visible : v ∈ o.2.distinctVars) : v ∈ f.distinctVars ∧ v ∉ o.1.2.flatten := by
  obtain ⟨r,listed,_,rfl⟩ := pick_spec hit
  obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp visible)
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with outer | table
  · have kept := TwoTerminal.mem_outside.mp outer
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,kept.1,b,hl⟩),kept.2 (v,b) hl⟩
  · have pair := pairs_spec (record_case listed).1
    refine ⟨?_,?_⟩
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp table
      simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
      exact hl.elim (fun eq => eq.1.symm ▸ pair.1) (fun eq => eq.1.symm ▸ pair.2.1)
    · intro removed
      obtain ⟨s,hs,hv⟩ := List.mem_flatten.mp removed
      obtain ⟨offL,offR,_,_,_⟩ := PairPart.region_geometry ((selected_iff listed _ s).mp hs).1
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp table
      simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
      exact hl.elim (fun eq => offL (eq.1 ▸ hv)) (fun eq => offR (eq.1 ▸ hv))

private theorem picked_shape {f : CNF Nat} {o : Offer} (hit : pick f = some o) (small : ∀ c ∈ f,c.length ≤ 3) :
    o.2.Nodup ∧ ∀ c ∈ o.2,c.length ≤ 3 := by
  obtain ⟨r,_,_,rfl⟩ := pick_spec hit
  refine ⟨List.nodup_dedup _,?_⟩
  intro c hc
  rcases List.mem_append.mp (List.mem_dedup.mp hc) with outer | table
  · exact small c (TwoTerminal.mem_outside.mp outer).1
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp table
    exact Nat.le_succ 2

theorem picked_decreases {f : CNF Nat} {o : Offer} (hit : pick f = some o) : o.2.numVars < f.numVars := by
  obtain ⟨r,listed,nonempty,eq⟩ := pick_spec hit
  obtain ⟨s,selected⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨_,_,active,seen,_⟩ := PairPart.region_geometry ((selected_iff listed _ s).mp selected).1
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil s active
  have before : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (seen hv))
  have removed : v ∈ o.1.2.flatten := eq.symm ▸ List.mem_flatten.mpr ⟨s,selected,hv⟩
  have absent : v ∉ o.2.vars.toFinset := fun h =>
    (picked_names hit (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp h))).2 removed
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro w hw
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mp
      (picked_names hit (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp hw))).1)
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
    | some o => exact (picked_names hit (by simpa [step,width,hit] using hv)).1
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

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.CrossDenials
