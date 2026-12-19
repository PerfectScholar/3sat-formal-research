import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresRoleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Form Triple Source rowHolds)
open Wires.RoleExpansion (tag gadget transform)

theorem recognizes_wire {f : Form} {r s : Triple} (hr : r ∈ f) (hs : s ∈ f)
    (known : Wires.wire r s = true) : recognizes f r.1 s.1 = true := by
  apply (recognizes_exact ..).mpr
  intro a star
  have haveR : r ∈ Pivot.incident f r.1 := List.mem_filter.mpr ⟨hr,by simp [Pivot.mentions]⟩
  obtain ⟨_,z,_,second⟩ := (Wires.wire_exact ..).mp known
  have haveS : s ∈ Pivot.incident f r.1 := by
    apply List.mem_filter.mpr
    refine ⟨hs,(Pivot.mentions_exact ..).mpr ?_⟩
    rcases (Wires.tailOf_exact ..).mp second with ⟨same,_⟩ | ⟨same,_⟩
    · exact Or.inr (Or.inl same)
    · exact Or.inr (Or.inr same)
  exact Wires.wire_sound known (star r haveR) (star s haveS)

def chain (p : Nat) (x y : Nat) : List Nat → Form
  | [] => [(x,p,y)]
  | v :: rest => (x,p,v) :: chain p v y rest

theorem chain_mentions {p x y : Nat} {middle : List Nat} {r : Triple} (used : r ∈ chain p x y middle) :
    Pivot.mentions r p = true := by
  induction middle generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp used
    simp [Pivot.mentions]
  | cons v rest ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · simp [Pivot.mentions]
    · exact ih tail

theorem chain_propagates {p x y : Nat} {middle : List Nat} {a : Nat → Bool}
    (work : Source (chain p x y middle) a) (off : a x ≠ a p) : a x = a y := by
  induction middle generalizing x with
  | nil =>
    have h : a x = a p ∨ a x = a y := work _ List.mem_cons_self
    exact h.resolve_left off
  | cons v rest ih =>
    have h : a x = a p ∨ a x = a v := work _ List.mem_cons_self
    have same := h.resolve_left off
    have remains : Source (chain p v y rest) a := fun r hr => work r (List.mem_cons_of_mem _ hr)
    exact same.trans (ih remains (fun pin => off (same.trans pin)))

theorem recognizes_chain {f : Form} {p x y : Nat} {middle : List Nat}
    (head : (p,x,y) ∈ f) (inside : chain p x y middle ⊆ f) : recognizes f p x = true := by
  apply (recognizes_exact ..).mpr
  intro a model
  have chainModel : Source (chain p x y middle) a := fun r hr =>
    model r (List.mem_filter.mpr ⟨inside hr,chain_mentions hr⟩)
  have guard : a p = a x ∨ a p = a y :=
    model (p,x,y) (List.mem_filter.mpr ⟨head,by simp [Pivot.mentions]⟩)
  by_contra apart
  have transport := chain_propagates chainModel (fun same => apart same.symm)
  exact apart (guard.elim id (fun same => same.trans transport.symm))

theorem role_gadget_recognized {q : Query} {r : Triple} (used : r ∈ q.1) {j x : Nat}
    (place : (j = 0 ∧ x = r.1) ∨ (j = 1 ∧ x = r.2.1) ∨ (j = 2 ∧ x = r.2.2)) :
    recognizes (transform q).1 (tag (j+1) x) (tag 0 x) = true ∧
      tag (j+1) x ∈ Pivot.names (transform q).1 ∧ tag 0 x ∈ targets (transform q).1 (tag (j+1) x) := by
  have subset : gadget j x ⊆ (transform q).1 := by
    intro t ht
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨r,used,Wires.RoleExpansion.mem_block.mpr ?_⟩
    rcases place with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ht)
    · exact Or.inr (Or.inr (Or.inl ht))
    · exact Or.inr (Or.inr (Or.inr ht))
  have touches {t : Triple} (h : t ∈ gadget j x) : Pivot.mentions t (tag (j+1) x) = true := by
    simp only [gadget,Wires.threeRows,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> simp [Pivot.mentions]
  let t : Triple := (tag 0 x,tag (j+1) x,tag (j+4) x)
  have localRow : t ∈ gadget j x := by simp [t,gadget,Wires.threeRows]
  refine ⟨?_,?_,?_⟩
  · apply (recognizes_exact ..).mpr
    intro a rows
    have part : Source (gadget j x) a := fun r hr =>
      rows r (List.mem_filter.mpr ⟨subset hr,touches hr⟩)
    exact (Wires.threeRows_eq part).symm
  · exact List.mem_flatMap.mpr ⟨t,subset localRow,by simp [t,Pivot.rowNames]⟩
  · apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr
      ⟨t,List.mem_filter.mpr ⟨subset localRow,touches localRow⟩,by simp [t,Pivot.rowNames]⟩

theorem role_transform_has_move {q : Query} (present : q.1 ≠ []) : ∃ out,select (transform q) = some out := by
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ present
  obtain ⟨hit,pivot,target⟩ := role_gadget_recognized used (j := 0) (x := r.1) (Or.inl ⟨rfl,rfl⟩)
  have apart : tag (0+1) r.1 ≠ tag 0 r.1 := by unfold tag; omega
  cases h : select (transform q) with
  | none =>
    have stopped := ((select_none _).mp h).2
    have conflict := (first_none _).mp stopped _ pivot _ target apart
    rw [hit] at conflict
    contradiction
  | some out => exact ⟨out,rfl⟩

def outside : Query := ([(0,1,2),(0,1,3),(1,0,4),(4,2,3)],0,1)

def recentered : Query := ([(1,0,2),(0,1,3),(1,0,4),(4,2,3)],0,1)

theorem outside_same_support :
    outside.1.map (fun r => (Pivot.rowNames r).toFinset) =
      recentered.1.map (fun r => (Pivot.rowNames r).toFinset) := by
  decide +kernel

set_option maxHeartbeats 3500000 in
theorem outside_both_fixed : select outside = none ∧ select recentered = none := by
  decide +kernel

theorem outside_opposite_answers : ¬ Pinned outside ∧ Pinned recentered := by
  constructor
  · rintro ⟨a,model,yes,no⟩
    change a 0 = true at yes
    change a 1 = false at no
    have h₁ : a 0 = a 1 ∨ a 0 = a 2 := model (0,1,2) (by simp [outside])
    have h₂ : a 0 = a 1 ∨ a 0 = a 3 := model (0,1,3) (by simp [outside])
    have h₃ : a 1 = a 0 ∨ a 1 = a 4 := model (1,0,4) (by simp [outside])
    have h₄ : a 4 = a 2 ∨ a 4 = a 3 := model (4,2,3) (by simp [outside])
    simp only [yes,no,Bool.true_eq_false,Bool.false_eq_true,false_or] at h₁ h₂ h₃
    rw [← h₁,← h₂,← h₃] at h₄
    simp at h₄
  · let b (x : Nat) : Bool := x == 0 || x == 3
    refine ⟨b,?_,rfl,rfl⟩
    intro r listed
    simp only [recentered,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem old_decision {q : Query} (pins : q.2 = (0,1)) (shared : (1,0,4) ∈ q.1)
    (rows : ∀ r ∈ q.1,0 ∈ Pivot.rowNames r ∨ 1 ∈ Pivot.rowNames r ∨ 4 ∈ Pivot.rowNames r) :
    ∃ b,Wires.solve q = some b := by
  let g := Anchors.saturated q
  have loop (v : Nat) : Merge.connected g v v = true := (Merge.connected_exact ..).mpr .refl
  have opposite : Anchors.opposite g q.2 1 0 = true := by
    simp [Anchors.opposite,pins,loop]
  have h₁ : (1,4) ∈ support q.1 := List.mem_dedup.mpr (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨(1,0,4),shared,by decide +kernel⟩,by decide⟩)
  have learned : (1,4) ∈ g := by
    change (1,4) ∈ Anchors.saturated q
    rw [← Anchors.saturated_fixed q]
    apply List.mem_filter.mpr
    refine ⟨h₁,Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨(1,0,4),shared,?_⟩))⟩
    change Anchors.discharges g q.2 (1,4) (1,0,4) = true
    simp [Anchors.discharges,edge,opposite]
  have link : Merge.connected g 1 4 = true :=
    (Merge.connected_exact ..).mpr (Relation.ReflTransGen.single (Or.inl learned))
  have marks {v : Nat} (used : Merge.connected g 0 v = true ∨ Merge.connected g 1 v = true) :
      (Anchors.colour (q,g) v).isSome = true := by
    rcases used with yes | yes
    · simp [Anchors.colour,pins,yes]
    · by_cases h : Merge.connected g 0 v = true <;> simp [Anchors.colour,pins,h,yes]
  obtain ⟨b,answer⟩ := Anchors.decide_covers q (by
    intro r hr
    rcases rows r hr with a | a | a
    · exact .inr ⟨0,a,marks (Or.inl (loop 0))⟩
    · exact .inr ⟨1,a,marks (Or.inr (loop 1))⟩
    · exact .inr ⟨4,a,marks (Or.inr link)⟩)
  exact ⟨b,Wires.solve_retains (by simp [Anchors.solve,answer])⟩

theorem outside_old_answers : Wires.solve outside = some false ∧ Wires.solve recentered = some true := by
  obtain ⟨b,answer⟩ := old_decision (q := outside) rfl (by decide +kernel) (by
    intro r hr
    simp only [outside,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Pivot.rowNames])
  obtain ⟨c,other⟩ := old_decision (q := recentered) rfl (by decide +kernel) (by
    intro r hr
    simp only [recentered,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [Pivot.rowNames])
  have bfalse := Bool.eq_false_iff.mpr fun bad => outside_opposite_answers.1 ((Wires.solve_sound answer).mp bad)
  have ctrue := (Wires.solve_sound other).mpr outside_opposite_answers.2
  exact ⟨bfalse ▸ answer,ctrue ▸ other⟩


end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
