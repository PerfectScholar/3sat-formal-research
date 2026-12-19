import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutAnchorsBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires

open SignedSharing (Form Triple Source Distinct complement_source)
open Merge (connected connected_exact)

theorem two_rows_no_wire_separate {r s : Triple} {a b : Nat} (apart : a ≠ b)
    (dr : r.2.1 ≠ r.2.2) (ds : s.2.1 ≠ s.2.2) (noWire : wire r s = false) :
    Pinned ([r,s],a,b) := by
  by_cases outside : (a ≠ r.1 ∧ a ≠ s.1) ∨ (b ≠ r.1 ∧ b ≠ s.1)
  · exact two_rows_other_pins r s a b apart dr ds outside
  have pa : a = r.1 ∨ a = s.1 := by
    by_contra! off
    exact outside (.inl off)
  have pb : b = r.1 ∨ b = s.1 := by
    by_contra! off
    exact outside (.inr off)
  rcases pa with h | h <;> rcases pb with h' | h'
  · exact (apart (h.trans h'.symm)).elim
  · subst a
    subst b
    by_contra no
    have found := (wire_iff_pair_unsat apart dr ds).mpr no
    simp [noWire] at found
  · subst a
    subst b
    have other : Pinned ([r,s],r.1,s.1) := by
      by_contra no
      have found := (wire_iff_pair_unsat apart.symm dr ds).mpr no
      simp [noWire] at found
    obtain ⟨v,valid,l,ch⟩ := other
    exact ⟨fun x => !v x,complement_source valid,by simp [ch],by simp [l]⟩
  · exact (apart (h.trans h'.symm)).elim

def threeRows (a b u v : Nat) : Form := [(a,b,u),(b,a,v),(u,b,v)]

theorem threeRows_eq {a b u v : Nat} {x : Nat → Bool} (model : Source (threeRows a b u v) x) :
    x a = x b := by
  by_contra different
  have h₁ : x a = x b ∨ x a = x u := model (a,b,u) (by simp [threeRows])
  have h₂ : x b = x a ∨ x b = x v := model (b,a,v) (by simp [threeRows])
  have h₃ : x u = x b ∨ x u = x v := model (u,b,v) (by simp [threeRows])
  have link₁ := h₁.resolve_left different
  have link₂ := h₂.resolve_left (Ne.symm different)
  exact different (link₁.trans (h₃.elim id (fun h => h.trans link₂.symm)))

def forced : Query := (threeRows 0 1 2 3,0,1)

def recentered : Query := ([(0,1,2),(1,0,3),(3,1,2)],0,1)

theorem threeRows_same_support :
    forced.1.map (fun r => (Pivot.rowNames r).toFinset) =
      recentered.1.map (fun r => (Pivot.rowNames r).toFinset) := by
  decide +kernel

theorem threeRows_both_fixed :
    select forced = none ∧ select recentered = none := by
  decide +kernel

theorem threeRows_opposite_answers : ¬ Pinned forced ∧ Pinned recentered := by
  constructor
  · rintro ⟨b,model,l,h⟩
    exact Bool.noConfusion (l.symm.trans ((threeRows_eq model).trans h))
  · let b (x : Nat) : Bool := x == 0 || x == 2
    refine ⟨b,?_,rfl,rfl⟩
    intro r used
    change r ∈ [(0,1,2),(1,0,3),(3,1,2)] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl

theorem threeRows_every_subpair_separates {r s : Triple} (hr : r ∈ forced.1) (hs : s ∈ forced.1) :
    Pinned ([r,s],0,1) := by
  have separated (t : Triple) (listed : t ∈ forced.1) : t.2.1 ≠ t.2.2 := by
    simp only [forced,threeRows,List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl | rfl <;> decide
  have noWire : wire r s = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have inList := wire_member hr hs yes
    have noPairs : wires forced.1 = [] := by decide +kernel
    rw [noPairs] at inList
    exact List.not_mem_nil inList
  exact two_rows_no_wire_separate (by decide) (separated r hr) (separated s hs) noWire

def joinedGood : Query := Ports.joined (([],0,1) : Query)

def joinedBad : Query := Ports.joined (([],0,0) : Query)

theorem earlier_joined_declines :
    Anchors.decide joinedGood = none ∧ Anchors.decide joinedBad = none := by
  have empty : Distinct [] := by simp [Distinct]
  exact ⟨Anchors.joined_declines empty,Anchors.joined_declines empty⟩

theorem joined_good_core : core joinedGood = ([(1,0,2),(1,0,3)],2,3) := by
  decide +kernel

theorem joined_bad_core : core joinedBad = ([(1,0,2),(1,0,2)],2,2) := by
  decide +kernel

theorem joined_good_accepted : decide joinedGood = some true := by
  let q : Query := ([(1,0,2),(1,0,3)],2,3)
  have hq : core joinedGood = q := joined_good_core
  have markLeft : (Anchors.colour (q,Anchors.saturated q) 2).isSome = true := by
    have own := (connected_exact (Anchors.saturated q) 2 2).mpr .refl
    simp [Anchors.colour,q,own]
  have markRight : (Anchors.colour (q,Anchors.saturated q) 3).isSome = true := by
    have own := (connected_exact (Anchors.saturated q) 3 3).mpr .refl
    by_cases linked : connected (Anchors.saturated q) 2 3 = true <;> simp [Anchors.colour,q,linked,own]
  obtain ⟨answer,known⟩ := Anchors.decide_covers q (by
    intro t ht
    change t ∈ [(1,0,2),(1,0,3)] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact .inr ⟨2,by simp [Pivot.rowNames],markLeft⟩
    · exact .inr ⟨3,by simp [Pivot.rowNames],markRight⟩)
  have holds : Pinned q := by
    let a (x : Nat) : Bool := x == 2
    refine ⟨a,?_,rfl,rfl⟩
    intro t ht
    change t ∈ [(1,0,2),(1,0,3)] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl <;> exact .inl rfl
  have yes := (Anchors.decide_sound known).mpr holds
  subst answer
  simpa only [decide,hq] using known

theorem joined_bad_rejected : decide joinedBad = some false := by
  let q : Query := ([(1,0,2),(1,0,2)],2,2)
  have hq : core joinedBad = q := joined_bad_core
  rw [decide,hq]
  have own := (connected_exact (Anchors.saturated q) 2 2).mpr .refl
  change (if connected (Anchors.saturated q) 2 2 then some false else _) = some false
  rw [ite_eq_left own]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Wires
