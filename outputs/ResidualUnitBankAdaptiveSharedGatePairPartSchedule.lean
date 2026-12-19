import ResidualUnitBankAdaptiveSharedGatePairPart

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart

open Cslib.Logic.PL
open TwoTerminal (Names Closed localRows outsideRows forbidden)
open BinaryTorsoPath.TwoCut (Pins Query regions)

local notation "pairs" => BinaryTorsoPath.TwoCut.candidates

set_option maxHeartbeats 1700000

abbrev Offer := Names × CNF Nat

def render (q : Query) (s : Names) (p : BinaryTorsoPath.TwoCut.Profile) : CNF Nat :=
  (outsideRows q.1 s ++ emit q.2 p).dedup

def offer (q : Query) (s : Names) : Option Offer :=
  if q.2.1 == q.2.2 then none
  else
    let p := profile q s
    if complete p then some (s,render q s p) else none

def atPair (q : Query) : Option Offer := (regions q).findSome? (offer q)

def pick (f : CNF Nat) : Option Offer := (pairs f).findSome? fun p => atPair (f,p)

theorem offer_spec {q : Query} {s : Names} {a : Offer} (hit : offer q s = some a) :
    q.2.1 ≠ q.2.2 ∧ complete (profile q s) = true ∧ a = (s,render q s (profile q s)) := by
  by_cases same : q.2.1 = q.2.2
  · simp [offer,same] at hit
  by_cases ready : complete (profile q s) = true
  · exact ⟨same,ready,(by simpa [offer,same,ready] using hit : (s,render q s (profile q s)) = a).symm⟩
  · simp [offer,same,ready] at hit

theorem offer_complete {q : Query} {s : Names} (apart : q.2.1 ≠ q.2.2)
    (ready : complete (profile q s) = true) : offer q s = some (s,render q s (profile q s)) := by
  simp [offer,apart,ready]

theorem pick_spec {f : CNF Nat} {a : Offer} (hit : pick f = some a) :
    ∃ p ∈ pairs f, a.1 ∈ regions (f,p) ∧ p.1 ≠ p.2 ∧
      complete (profile (f,p) a.1) = true ∧ a.2 = render (f,p) a.1 (profile (f,p) a.1) := by
  obtain ⟨front,p,tail,enumerated,atP,_⟩ := List.findSome?_eq_some_iff.mp hit
  have chosen : p ∈ pairs f := by simp [enumerated]
  obtain ⟨pre,s,post,parts,atS,_⟩ := List.findSome?_eq_some_iff.mp atP
  have listed : s ∈ regions (f,p) := by simp [parts]
  obtain ⟨apart,ready,rfl⟩ := offer_spec atS
  exact ⟨p,chosen,listed,apart,ready,rfl⟩

theorem pick_none_iff (f : CNF Nat) : pick f = none ↔
    ∀ p ∈ pairs f, p.1 ≠ p.2 → ∀ s ∈ regions (f,p), complete (profile (f,p) s) = false := by
  simp only [pick,atPair,List.findSome?_eq_none_iff]
  constructor
  · intro stop p hp apart s hs
    cases h : complete (profile (f,p) s) with
    | false => rfl
    | true =>
      have denied := stop p hp s hs
      rw [offer_complete apart h] at denied
      contradiction
  · intro stop p hp s hs
    by_cases apart : p.1 ≠ p.2
    · simp [offer,apart,stop p hp apart s hs]
    · simp [offer,not_ne_iff.mp apart]

theorem region_geometry {q : Query} {s : Names} (listed : s ∈ regions q) :
    q.2.1 ∉ s ∧ q.2.2 ∉ s ∧ s ≠ [] ∧ s ⊆ q.1.distinctVars ∧ Closed q.1 q.2 s := by
  have active {v : Nat} (used : v ∈ s) : v ∈ q.1.distinctVars ∧ v ≠ q.2.1 ∧ v ≠ q.2.2 :=
    (BinaryTorsoPath.TwoCut.hidden_exact q v).mp
      (PhaseJoin.Cofactor.Blocks.mem_active.mp (PhaseJoin.Cofactor.Blocks.block_scope
        (TwoTerminal.SignedIncidence.Components.discover_mem.mp listed) used)).2
  have nonempty : s ≠ [] := by
    obtain ⟨v,live,eq⟩ := PhaseJoin.Cofactor.Blocks.block_cases
      (TwoTerminal.SignedIncidence.Components.discover_mem.mp listed)
    have seed : v ∈ s := eq ▸ TwoTerminal.SignedIncidence.Components.seed_hit live
    exact fun empty => List.not_mem_nil (empty ▸ seed)
  refine ⟨fun h => (active h).2.1 rfl,fun h => (active h).2.2 rfl,nonempty,fun _ h => (active h).1,?_⟩
  intro r hr l hl
  by_cases left : l.1 = q.2.1
  · exact Or.inr (Or.inl left)
  by_cases right : l.1 = q.2.2
  · exact Or.inr (Or.inr right)
  exact Or.inl (BinaryTorsoPath.TwoCut.region_closed listed hr hl ⟨left,right⟩)

theorem render_exact {q : Query} {s : Names} (region : s ∈ regions q) (apart : q.2.1 ≠ q.2.2)
    (ready : complete (profile q s) = true) (a : Nat → Bool) :
    (render q s (profile q s)).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ s,b v = a v) ∧ q.1.eval b = true := by
  obtain ⟨offL,offR,_,_,scope⟩ := region_geometry region
  rw [render,WidthThreeProjection.dedup_eval]
  exact TwoTerminal.combine_exact a ((emit_exact ready a).trans
    (TwoTerminal.specification_extends apart offL offR scope a))

theorem picked_exact {f : CNF Nat} {a : Offer} (hit : pick f = some a) (a₀ : Nat → Bool) :
    a.2.eval a₀ = true ↔ ∃ b : Nat → Bool,(∀ v ∉ a.1,b v = a₀ v) ∧ f.eval b = true := by
  obtain ⟨p,_,region,apart,ready,eq⟩ := pick_spec hit
  rw [eq,render_exact region apart ready]

private theorem pair_live {f : CNF Nat} {p : Pins} (seen : p ∈ pairs f) :
    p.1 ∈ f.distinctVars ∧ p.2 ∈ f.distinctVars := by
  obtain ⟨x,used,item⟩ := List.mem_flatMap.mp seen
  obtain ⟨y,usedY,rfl⟩ := List.mem_map.mp item
  exact ⟨used,usedY⟩

theorem picked_names {f : CNF Nat} {a : Offer} (hit : pick f = some a) {v : Nat}
    (appears : v ∈ a.2.distinctVars) : v ∈ f.distinctVars ∧ v ∉ a.1 := by
  obtain ⟨p,listed,region,_,_,eq⟩ := pick_spec hit
  obtain ⟨offL,offR,_,_,_⟩ := region_geometry region
  obtain ⟨r,hr,c,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp appears)
  rw [eq] at hr
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with outer | boundary
  · obtain ⟨was,unrelated⟩ := TwoTerminal.mem_outside.mp outer
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,was,c,hl⟩),unrelated (v,c) hl⟩
  · obtain ⟨bits,_,rfl⟩ := List.mem_map.mp boundary
    simp only [forbidden,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨(pair_live listed).1,offL⟩
    · exact ⟨(pair_live listed).2,offR⟩

theorem picked_shape {f : CNF Nat} {a : Offer} (hit : pick f = some a) (width : ∀ r ∈ f,r.length ≤ 3) :
    a.2.Nodup ∧ ∀ r ∈ a.2,r.length ≤ 3 := by
  obtain ⟨_,_,_,_,_,eq⟩ := pick_spec hit
  rw [eq]
  refine ⟨List.nodup_dedup _,?_⟩
  intro r hr
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with outer | boundary
  · exact width r (TwoTerminal.mem_outside.mp outer).1
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp boundary
    exact Nat.le_succ 2

theorem picked_decreases {f : CNF Nat} {a : Offer} (hit : pick f = some a) : a.2.numVars < f.numVars := by
  obtain ⟨_,_,region,_,_,_⟩ := pick_spec hit
  obtain ⟨_,_,nonempty,live,_⟩ := region_geometry region
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil a.1 nonempty
  have present : v ∈ f.vars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mp (live hv))
  have gone : v ∉ a.2.vars.toFinset := fun h =>
    (picked_names hit (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp h))).2 hv
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro w used
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mp
      (picked_names hit (CNF.mem_distinctVars.mpr (List.mem_toFinset.mp used))).1)
  · intro eq
    exact gone (eq.symm ▸ present)

def step (f : CNF Nat) : CNF Nat :=
  if NAE.SharedSelectors.widthCheck f then (pick f).elim f Prod.snd else f

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => simp [step,width,hit]
    | some a =>
      have same : a.2.Satisfiable ↔ f.Satisfiable := by
        constructor
        · rintro ⟨w,works⟩
          obtain ⟨b,_,model⟩ := (picked_exact hit w).mp works
          exact ⟨b,model⟩
        · rintro ⟨w,works⟩
          exact ⟨w,(picked_exact hit w).mpr ⟨w,fun _ _ => rfl,works⟩⟩
      simpa [step,width,hit] using same
  · simp [step,width]

theorem step_shape (f : CNF Nat) : step f = f ∨ ((step f).Nodup ∧ ∀ r ∈ step f,r.length ≤ 3) := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => exact Or.inl (by simp [step,width,hit])
    | some a => exact Or.inr (by simpa [step,width,hit] using picked_shape hit ((ScopeProjection.width_iff _).mp width))
  · exact Or.inl (by simp [step,width])

theorem step_names (f : CNF Nat) : (step f).distinctVars ⊆ f.distinctVars := by
  intro v hv
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => simpa [step,width,hit] using hv
    | some a => exact (picked_names hit (by simpa [step,width,hit] using hv)).1
  · simpa [step,width] using hv

theorem step_decreases {f : CNF Nat} (changed : step f ≠ f) : (step f).numVars < f.numVars := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · cases hit : pick f with
    | none => exact (changed (by simp [step,width,hit])).elim
    | some a => simpa [step,width,hit] using picked_decreases hit
  · exact (changed (by simp [step,width])).elim

theorem step_fixed_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) : step f = f ↔ pick f = none := by
  have fits := (ScopeProjection.width_iff _).mpr width
  cases hit : pick f with
  | none => simp [step,fits,hit]
  | some a =>
    have rank := picked_decreases hit
    have unequal : a.2 ≠ f := fun eq => (Nat.lt_irrefl f.numVars) (eq ▸ rank)
    simp [step,fits,hit,unequal]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.PairPart
