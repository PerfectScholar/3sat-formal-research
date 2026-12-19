import ResidualColourPaletteBoundaryGateWitnessParityScaffold

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessParityScaffold

open Cslib.Logic.PL
open Support (Scope)
open WitnessDefault (ChoiceRow)
open WitnessPureWide (ThreeHosts signedScope neg)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private def slotName (k : Key) (i : Fin 3) : Nat :=
  if i = 0 then source k.1 else if i = 1 then hub k.2 else copy k.1

private def slotSign (b : Bits) (i : Fin 3) : Bool :=
  if i = 0 then b.1 else if i = 1 then b.2.1 else b.2.2

private theorem pool_twice (i : Fin 3) (b : Bool) :
    ∃ x ∈ patterns,∃ y ∈ patterns,slotSign x i = b ∧ slotSign y i = b ∧ x ≠ y := by
  fin_cases i <;> cases b
  · exact ⟨(false,true,true),by decide,(false,false,false),by decide,by decide,by decide,by decide⟩
  · exact ⟨(true,false,true),by decide,(true,true,false),by decide,by decide,by decide,by decide⟩
  · exact ⟨(true,false,true),by decide,(false,false,false),by decide,by decide,by decide,by decide⟩
  · exact ⟨(false,true,true),by decide,(true,true,false),by decide,by decide,by decide,by decide⟩
  · exact ⟨(true,true,false),by decide,(false,false,false),by decide,by decide,by decide,by decide⟩
  · exact ⟨(false,true,true),by decide,(true,false,true),by decide,by decide,by decide,by decide⟩

private theorem emits_slot (k : Key) (b : Bits) (i : Fin 3) :
    (slotName k i,slotSign b i) ∈ gateRow k b := by
  fin_cases i <;> simp [slotName,slotSign,gateRow]

private theorem gate_row_injective (k : Key) : Function.Injective (gateRow k) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  simpa [gateRow,and_assoc] using eq

private theorem emits_twice {k : Key} {p : Literal Nat}
    (name : p.1 = source k.1 ∨ p.1 = hub k.2 ∨ p.1 = copy k.1) :
    ∃ u ∈ gate k,∃ v ∈ gate k,p ∈ u ∧ p ∈ v ∧ u ≠ v := by
  have spot : ∃ i : Fin 3,p.1 = slotName k i := by
    rcases name with left | center | right
    · exact ⟨0,left⟩
    · exact ⟨1,center⟩
    · exact ⟨2,right⟩
  obtain ⟨i,hi⟩ := spot
  obtain ⟨x,hx,y,hy,a,b,apart⟩ := pool_twice i p.2
  have occurs {g : Bits} (value : slotSign g i = p.2) : p ∈ gateRow k g := by
    have eq : (slotName k i,slotSign g i) = p := Prod.ext hi.symm value
    exact eq ▸ emits_slot k g i
  exact ⟨_,List.mem_map_of_mem hx,_,List.mem_map_of_mem hy,occurs a,occurs b,
    fun eq => apart (gate_row_injective k eq)⟩

private theorem hub_inj : Function.Injective hub := by
  intro p q eq
  cases p <;> cases q <;> simp [hub] at eq ⊢

theorem gate_disjoint {j k : Key} (distinct : j ≠ k) {r s : ChoiceRow}
    (hr : r ∈ gate j) (hs : s ∈ gate k) : r ≠ s := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hs
  intro eq
  have namesEq := congrArg (List.map Prod.fst) eq
  simp only [gate_row_vars,List.cons.injEq] at namesEq
  have left := namesEq.1
  simp only [source] at left
  exact distinct (Prod.ext (by omega) (hub_inj namesEq.2.1))

theorem two_gate_slots {f : CNF Nat} {p : Literal Nat} (used : p.1 ∈ (expanded f).vars) :
    ∃ j k : Key,j.1 ∈ names f ∧ k.1 ∈ names f ∧ j ≠ k ∧
      (p.1 = source j.1 ∨ p.1 = hub j.2 ∨ p.1 = copy j.1) ∧
      (p.1 = source k.1 ∨ p.1 = hub k.2 ∨ p.1 = copy k.1) := by
  have zero : (0 : Nat) ∈ names f := by simp [names]
  have one : (1 : Nat) ∈ names f := by simp [names]
  rcases used_names used with h0 | h1 | ⟨v,used,hs | hc⟩
  · exact ⟨(0,false),(1,false),zero,one,by decide,Or.inr (Or.inl h0),Or.inr (Or.inl h0)⟩
  · exact ⟨(0,true),(1,true),zero,one,by decide,Or.inr (Or.inl h1),Or.inr (Or.inl h1)⟩
  · exact ⟨(v,false),(v,true),used,used,fun h => Bool.noConfusion (congrArg Prod.snd h),Or.inl hs,Or.inl hs⟩
  · exact ⟨(v,false),(v,true),used,used,fun h => Bool.noConfusion (congrArg Prod.snd h),
      Or.inr (Or.inr hc),Or.inr (Or.inr hc)⟩

theorem expanded_hosts {f : CNF Nat} {p : Literal Nat} (used : p ∈ (expanded f).flatten) :
    ThreeHosts (expanded f) (neg p) := by
  obtain ⟨r,hr,hp⟩ := List.mem_flatten.mp used
  have vars : (neg p).1 ∈ (expanded f).vars := CNF.mem_vars.mpr ⟨r,hr,p.2,hp⟩
  obtain ⟨j,k,hj,hk,apart,left,right⟩ := two_gate_slots vars
  obtain ⟨u,hu,v,hv,atU,atV,diff⟩ := emits_twice left
  obtain ⟨w,hw,_,_,atW,_,_⟩ := emits_twice right
  exact ⟨u,gate_mem hj hu,v,gate_mem hj hv,w,gate_mem hk hw,atU,atV,atW,diff,
    gate_disjoint apart hu hw,gate_disjoint apart hv hw⟩

theorem expanded_nonempty (f : CNF Nat) : expanded f ≠ [] := by
  have seed : (0 : Nat) ∈ names f := by simp [names]
  have mem : gateRow (0,false) (false,true,true) ∈ expanded f :=
    gate_mem seed (List.mem_map_of_mem (by simp [patterns]))
  exact fun eq => List.not_mem_nil (eq ▸ mem)

theorem expanded_stalls {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    WitnessCascade.tick (some (signedScope (expanded f))) = some (signedScope (expanded f)) ∧
    WitnessPath.step (expanded f) (WitnessPath.initial (signedScope (expanded f))) =
      WitnessPath.initial (signedScope (expanded f)) ∧
    WitnessTriple.solve (signedScope (expanded f)) = none := by
  have h := expanded_shape shape
  exact ⟨WitnessPureWide.cascade_fixed h,WitnessPureWide.pair_support_fixed h,
    WitnessPureWide.triple_entry_open h (expanded_nonempty f) (fun _ used => expanded_hosts used)⟩

def legacyRestriction (v : Nat) : Option Bool := if v < 4 then some true else none

theorem legacy_padding_strips (f : CNF Nat) :
    (WitnessPureWide.padded f).restrictBy legacyRestriction = WitnessPureWide.renamed f := by
  let core := WitnessPureWide.renamed f
  let added := WitnessPureWide.padding core
  have untouched {r : ChoiceRow} (hr : r ∈ core) {p : Literal Nat} (hp : p ∈ r) :
      legacyRestriction p.1 = none := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hp
    simp [WitnessPureWide.original,legacyRestriction]
  have assigned {r : ChoiceRow} (hr : r ∈ added) :
      ∃ p ∈ r,legacyRestriction p.1 = some p.2 := by
    obtain ⟨v,_,inGroup⟩ := List.mem_flatMap.mp hr
    have h : ∃ p : Literal Nat,r ∈ WitnessPureWide.attach p :=
      (List.mem_append.mp inGroup).elim (fun x => ⟨_,x⟩) (fun x => ⟨_,x⟩)
    obtain ⟨p,hp⟩ := h
    obtain ⟨ij,stored,rfl⟩ := List.mem_map.mp hp
    have inPool := (List.mem_filter.mp stored).1
    obtain ⟨i,j⟩ := ij
    simp only [WitnessPureWide.fillers,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at inPool
    refine ⟨(j,true),by simp [WitnessPureWide.rowAt],?_⟩
    rcases inPool with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  let keep (r : ChoiceRow) := decide (∀ p ∈ r,legacyRestriction p.1 ≠ some p.2)
  have coreEq : core.filter keep = core := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (fun p hp => by rw [untouched hr hp]; simp)
  have extraEq : added.filter keep = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨inAdded,yes⟩ := List.mem_filter.mp hr
    obtain ⟨p,hp,sat⟩ := assigned inAdded
    exact (of_decide_eq_true yes) p hp sat
  change (List.filter keep (core ++ added)).map
    (fun r => r.filter fun p => decide (legacyRestriction p.1 = none)) = core
  rw [List.filter_append,coreEq,extraEq,List.append_nil]
  have same (r : ChoiceRow) (hr : r ∈ core) :
      (r.filter fun p => decide (legacyRestriction p.1 = none)) = id r :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (untouched hr hp))
  simpa only [List.map_id] using List.map_congr_left same

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessParityScaffold
