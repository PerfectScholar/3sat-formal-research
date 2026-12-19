
import ResidualChainPrivateMatchingExchange
import ResidualChainPrivateOccurrenceBoundary

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover

set_option maxHeartbeats 1350000

abbrev Port (k : Nat) := Fin k × Fin 3
abbrev Mode (k : Nat) := Fin k → Bool
abbrev BoardName (k : Nat) := Nat ⊕ Port k

def center (i : Fin k) : Port k := (i,0)
def left (i : Fin k) : Port k := (i,1)
def right (i : Fin k) : Port k := (i,2)

def Feasible (pins : Finset (Port k)) : Prop :=
  ∀ i, center i ∈ pins → left i ∉ pins ∧ right i ∉ pins

def phasePins (mode : Mode k) : Finset (Port k) :=
  Finset.univ.filter (fun p => mode p.1 = (p.2 != 0))

private theorem center_in (mode : Mode k) (i : Fin k) :
    center i ∈ phasePins mode ↔ mode i = false := by
  simp [phasePins,center]

private theorem left_in (mode : Mode k) (i : Fin k) :
    left i ∈ phasePins mode ↔ mode i = true := by
  simp [phasePins,left]

private theorem right_in (mode : Mode k) (i : Fin k) :
    right i ∈ phasePins mode ↔ mode i = true := by
  simp [phasePins,right]

theorem phase_feasible (mode : Mode k) : Feasible (phasePins mode) := by
  intro i hc
  rw [center_in] at hc
  simp [left_in,right_in,hc]

theorem feasible_iff_phase (pins : Finset (Port k)) :
    Feasible pins ↔ ∃ mode : Mode k, pins ⊆ phasePins mode := by
  constructor
  · intro can
    let mode (i : Fin k) : Bool := if center i ∈ pins then false else true
    refine ⟨mode,?_⟩
    rintro ⟨i,j⟩ hit
    have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases j with rfl | rfl | rfl
    · exact (center_in ..).mpr (ite_eq_left (show center i ∈ pins from hit))
    · have free : center i ∉ pins := fun used => (can i used).1 hit
      exact (left_in ..).mpr (by simp [mode,free])
    · have free : center i ∉ pins := fun used => (can i used).2 hit
      exact (right_in ..).mpr (by simp [mode,free])
  · rintro ⟨mode,inside⟩ i chosen
    have ⟨l,r⟩ := phase_feasible mode i (inside chosen)
    exact ⟨fun h => l (inside h),fun h => r (inside h)⟩

/-- Fixed auxiliary demands and port demands use disjoint row names. All
    slot sets are fixed before querying a particular set of ports. -/
structure Chart (k : Nat) where
  mandatory : Finset Nat
  slots : BoardName k → Finset (BoardName k)

private def aux : Nat ↪ BoardName k := ⟨Sum.inl,Sum.inl_injective⟩

private def port : Port k ↪ BoardName k := ⟨Sum.inr,Sum.inr_injective⟩

def required (c : Chart k) (pins : Finset (Port k)) : Finset (BoardName k) :=
  c.mandatory.map aux ∪ pins.map port

def Accept (c : Chart k) (pins : Finset (Port k)) : Prop := Admits c.slots (required c pins)

theorem accept_iff_matching (c : Chart k) (pins : Finset (Port k)) :
    Accept c pins ↔
      ∃ pick : required c pins → BoardName k, Function.Injective pick ∧
          ∀ i, pick i ∈ c.slots i.val :=
  admits_iff_matching ..

private theorem required_insert (c : Chart k) (pins : Finset (Port k)) (p : Port k) :
    required c (insert p pins) = insert (port p) (required c pins) := by
  simp only [required,Finset.map_insert,Finset.union_insert]

private theorem accept_down (c : Chart k) {p q : Finset (Port k)} (small : p ⊆ q)
    (accepted : Accept c q) : Accept c p := by
  apply admits_down _ accepted
  exact Finset.union_subset_union_right (Finset.map_subset_map.mpr small)

private theorem exchange_port (c : Chart k) {a b d : Port k} (apart : b ≠ d)
    (one : Accept c {a}) (two : Accept c {b,d}) :
    Accept c {b,a} ∨ Accept c {d,a} := by
  simp only [Accept,← insert_empty_eq,required_insert] at one two ⊢
  exact anchored_exchange c.slots (required c ∅) (fun eq => apart (port.injective eq)) one two

theorem chart_one_phase (c : Chart k) (sound : ∀ pins, Accept c pins → Feasible pins)
    {u v : Mode k} (acceptU : Accept c (phasePins u)) (acceptV : Accept c (phasePins v)) : u = v := by
  have clashModes {a b : Mode k} {i : Fin k}
      (yesA : Accept c (phasePins a)) (yesB : Accept c (phasePins b))
      (ac : a i = false) (bc : b i = true) : False := by
    have one : Accept c {center i} := accept_down c
      (Finset.singleton_subset_iff.mpr ((center_in ..).mpr ac)) yesA
    have two : Accept c {left i,right i} := accept_down c
      (by
        intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact (left_in ..).mpr bc
        · exact (right_in ..).mpr bc) yesB
    have distinct : left i ≠ right i := fun eq =>
      (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.snd eq)
    rcases exchange_port c distinct one two with leftBad | rightBad
    · exact (sound _ leftBad i (by simp)).1 (by simp)
    · exact (sound _ rightBad i (by simp)).2 (by simp)
  funext i
  cases hu : u i <;> cases hv : v i
  · rfl
  · exact (clashModes acceptU acceptV hu hv).elim
  · exact (clashModes acceptV acceptU hv hu).elim
  · rfl

theorem exact_cover_lower_bound {n : Nat} (charts : Fin n → Chart k)
    (correct : ∀ pins, Feasible pins ↔ ∃ j, Accept (charts j) pins) :
    2^k ≤ n := by
  classical
  let choose (mode : Mode k) := Classical.choose ((correct _).mp (phase_feasible mode))
  have fact (mode : Mode k) : Accept (charts (choose mode)) (phasePins mode) :=
    Classical.choose_spec ((correct _).mp (phase_feasible mode))
  have inj : Function.Injective choose := by
    intro u v same
    exact chart_one_phase (charts (choose u)) (fun pins h => (correct pins).mpr ⟨_,h⟩)
      (fact u) (same.symm ▸ fact v)
  simpa [Mode,Fintype.card_fun] using Fintype.card_le_of_injective choose inj

def chartFor (mode : Mode k) : Chart k :=
  ⟨∅,fun x => if x ∈ (phasePins mode).map port then {x} else ∅⟩

theorem chartFor_exact (mode : Mode k) (pins : Finset (Port k)) :
    Accept (chartFor mode) pins ↔ pins ⊆ phasePins mode := by
  constructor
  · intro accepted p hp
    have req : port p ∈ required (chartFor mode) pins :=
      Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
    have test := accepted {port p} (Finset.singleton_subset_iff.mpr req)
    by_contra excluded
    have absent : port p ∉ (phasePins mode).map port := by
      intro used
      obtain ⟨q,hq,eq⟩ := Finset.mem_map.mp used
      exact excluded (port.injective eq ▸ hq)
    rw [Finset.card_singleton,Finset.singleton_biUnion] at test
    have blank : (chartFor mode).slots (port p) = ∅ := ite_eq_right absent
    simp [blank] at test
  · intro fits active inside
    have agreed : ∀ x ∈ active, (chartFor mode).slots x = {x} := by
      intro x hx
      have req := inside hx
      have used : x ∈ pins.map port := by simpa [required,chartFor] using req
      exact ite_eq_left (Finset.map_subset_map.mpr fits used)
    rw [Finset.biUnion_congr rfl agreed,Finset.biUnion_singleton]
    change active.card ≤ (active.image id).card
    rw [Finset.image_id]

theorem exact_cover_upper_bound (k : Nat) :
    ∃ charts : Fin (2^k) → Chart k, ∀ pins, Feasible pins ↔ ∃ j, Accept (charts j) pins := by
  classical
  have card : Fintype.card (Mode k) = 2^k := by simp [Mode]
  let index := Fintype.equivFinOfCardEq card
  refine ⟨fun j => chartFor (index.symm j),fun pins => ?_⟩
  rw [feasible_iff_phase]
  constructor
  · rintro ⟨mode,h⟩
    exact ⟨index mode,(chartFor_exact ..).mpr (by simpa using h)⟩
  · rintro ⟨j,h⟩
    exact ⟨index.symm j,(chartFor_exact ..).mp h⟩

#print axioms feasible_iff_phase
#print axioms accept_iff_matching
#print axioms chart_one_phase
#print axioms exact_cover_lower_bound
#print axioms exact_cover_upper_bound

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MatchingCover
