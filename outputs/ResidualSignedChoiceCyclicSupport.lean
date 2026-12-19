import ResidualSignedChoiceAlternatingDiscovery

/-! Exact support of all perfect matchings relative to a reference matching. -/
namespace CanonicalResidual.SignedChoice.CyclicSupport

open Relation Equiv

variable {α : Type*}

abbrev Reach (edge : α → α → Prop) := ReflTransGen edge

def Same (edge : α → α → Prop) (v w : α) : Prop := Reach edge v w ∧ Reach edge w v

def Allowed (edge : α → α → Prop) (v w : α) : Prop := edge v w ∧ Reach edge w v

theorem same_trans {edge : α → α → Prop} {u v w : α} (uv : Same edge u v) (vw : Same edge v w) :
    Same edge u w := ⟨uv.1.trans vw.1,vw.2.trans uv.2⟩

def blocks (edge : α → α → Prop) : Setoid α where
  r := Same edge
  iseqv := ⟨fun _ => ⟨.refl,.refl⟩,fun h => ⟨h.2,h.1⟩,same_trans⟩

theorem allowed_iff_same {edge : α → α → Prop} {v w : α} :
    Allowed edge v w ↔ edge v w ∧ Same edge v w :=
  ⟨fun h => ⟨h.1,.single h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem path_exits {edge : α → α → Prop} {v w : α} (path : Reach edge v w)
    (inside : α → Prop) (start : inside v) (finish : ¬ inside w) :
    ∃ x y, inside x ∧ ¬ inside y ∧ edge x y := by
  induction path with
  | refl => exact (finish start).elim
  | @tail x y _ last ih =>
    classical
    by_cases hx : inside x
    · exact ⟨x,y,hx,finish,last⟩
    · exact ih hx

theorem perm_reach {edge : α → α → Prop} (p : Perm α) (moves : ∀ v, edge v (p v))
    (v : α) (i : Nat) : Reach edge v ((p ^ i) v) := by
  induction i with
  | zero => simpa using (ReflTransGen.refl : Reach edge v v)
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.tail (moves _)

theorem perm_uses_allowed [Finite α] {edge : α → α → Prop} (p : Perm α)
    (moves : ∀ v, edge v (p v)) (v : α) : Allowed edge v (p v) := by
  have orbit : p.SameCycle (p v) v := (Equiv.Perm.sameCycle_apply_left).2 Equiv.Perm.SameCycle.rfl
  obtain ⟨i,hit⟩ := orbit.exists_nat_pow_eq
  have path := perm_reach p moves (p v) i
  rw [hit] at path
  exact ⟨moves v,path⟩

theorem allowed_extends [Fintype α] {edge : α → α → Prop} (loops : ∀ v, edge v v)
    {v w : α} (allowed : Allowed edge v w) : ∃ p : Perm α, p v = w ∧ ∀ x, edge x (p x) := by
  classical
  let options (x : α) : Finset α :=
    if x = v then {w} else Finset.univ.filter (fun y => edge x y ∧ y ≠ w)
  have hall (s : Finset α) : s.card ≤ (s.biUnion options).card := by
    let tail := s.erase v
    let restricted := (s.biUnion options).erase w
    have target_tail : tail.card ≤ restricted.card := by
      have base : tail.erase w ⊆ restricted := by
        intro y hy
        have ⟨apart,inside⟩ := Finset.mem_erase.mp hy
        have ⟨notPinned,original⟩ := Finset.mem_erase.mp inside
        apply Finset.mem_erase.mpr
        refine ⟨apart,Finset.mem_biUnion.mpr ⟨y,original,?_⟩⟩
        simp [options,notPinned,loops y,apart]
      by_cases contains : w ∈ tail
      · have exits := path_exits allowed.2 (fun x => x ∈ tail) contains (Finset.notMem_erase _ _)
        obtain ⟨x,y,source,outside,arc⟩ := exits
        have apart : y ≠ w := fun same => outside (same.symm ▸ contains)
        have extra : y ∈ restricted := by
          obtain ⟨notPinned,original⟩ := Finset.mem_erase.mp source
          refine Finset.mem_erase.mpr ⟨apart,Finset.mem_biUnion.mpr ⟨x,original,?_⟩⟩
          simp [options,notPinned,arc,apart]
        have includes : insert y (tail.erase w) ⊆ restricted := Finset.insert_subset_iff.mpr ⟨extra,base⟩
        have size : (insert y (tail.erase w)).card = tail.card := by
          rw [Finset.card_insert_of_notMem (fun hy => outside (Finset.mem_of_mem_erase hy)),
            Finset.card_erase_of_mem contains]
          have pos := Finset.card_pos.mpr ⟨w,contains⟩
          omega
        exact size ▸ Finset.card_le_card includes
      · rw [Finset.erase_eq_of_notMem contains] at base
        exact Finset.card_le_card base
    by_cases pinned : v ∈ s
    · have serves : w ∈ s.biUnion options := Finset.mem_biUnion.mpr ⟨v,pinned,by simp [options]⟩
      have startSize := Finset.card_erase_of_mem pinned
      have endSize := Finset.card_erase_of_mem serves
      have targetPositive := Finset.card_pos.mpr ⟨w,serves⟩
      have startPositive := Finset.card_pos.mpr ⟨v,pinned⟩
      dsimp [tail,restricted] at target_tail
      omega
    · rw [show tail = s from Finset.erase_eq_of_notMem pinned] at target_tail
      exact target_tail.trans (Finset.card_le_card (Finset.erase_subset _ _))
  obtain ⟨map,injective,offered⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective options).mp hall
  have pinned : map v = w := by simpa [options] using offered v
  let p := Equiv.ofBijective map ⟨injective,Finite.surjective_of_injective injective⟩
  refine ⟨p,pinned,fun x => ?_⟩
  change edge x (map x)
  by_cases isPinned : x = v
  · subst x
    rw [pinned]
    exact allowed.1
  · have hit := offered x
    rw [show options x = Finset.univ.filter (fun y => edge x y ∧ y ≠ w) by simp [options,isPinned]] at hit
    exact (Finset.mem_filter.mp hit).2.1

theorem supported_edge_iff [Fintype α] {edge : α → α → Prop} (loops : ∀ v, edge v v) (v w : α) :
    Allowed edge v w ↔ ∃ p : Perm α, p v = w ∧ ∀ x, edge x (p x) := by
  refine ⟨allowed_extends loops,?_⟩
  rintro ⟨p,chosen,compatible⟩
  exact chosen ▸ perm_uses_allowed p compatible v

def AtMostOneOther (edge : α → α → Prop) : Prop :=
  ∀ v x y, x ≠ v → y ≠ v → Allowed edge v x → Allowed edge v y → x = y

theorem step_bijective [Fintype α] {edge : α → α → Prop} (loops : ∀ v, edge v v)
    (step : α → α) (accepted : ∀ v, Allowed edge v (step v))
    (covers : ∀ v w, Allowed edge v w → w = v ∨ w = step v) : Function.Bijective step := by
  classical
  have onto : Function.Surjective step := by
    intro v
    by_cases fixed : step v = v
    · exact ⟨v,fixed⟩
    obtain ⟨p,forward,valid⟩ := allowed_extends loops (accepted v)
    let pred := p.symm v
    have hit : p pred = v := p.apply_symm_apply v
    have other : v ≠ pred := by
      intro same
      have equal : p v = v := by simpa only [← same] using hit
      exact fixed (forward.symm.trans equal)
    have backward : Allowed edge pred v := hit ▸ perm_uses_allowed p valid pred
    exact ⟨pred,((covers pred v backward).resolve_left other).symm⟩
  exact ⟨Finite.injective_iff_surjective.mpr onto,onto⟩

theorem covered_permutations_are_mixes [Fintype α] {edge : α → α → Prop} {q : Perm α}
    (covers : ∀ v w, Allowed edge v w → w = v ∨ w = q v)
    {p : Perm α} (valid : ∀ v, edge v (p v)) :
    ∃ orient : α → Bool, Alternating.Consistent q orient ∧ Alternating.chosenRow id q orient = p := by
  classical
  let orient (v : α) := decide (p v ≠ v)
  have chosen : Alternating.chosenRow id q orient = p := by
    funext v
    by_cases stays : p v = v
    · simp [Alternating.chosenRow,orient,stays]
    · have moves := (covers v (p v) (perm_uses_allowed p valid v)).resolve_left stays
      have selected : orient v = true := decide_eq_true stays
      simpa [Alternating.chosenRow,selected] using moves.symm
  have oneToOne : Function.Injective (Alternating.chosenRow id q orient) := chosen.symm ▸ p.injective
  exact ⟨orient,(Alternating.injective_iff_consistent Function.injective_id q orient).mp oneToOne,chosen⟩

theorem two_match_cover_iff [Fintype α] {edge : α → α → Prop} (loops : ∀ v, edge v v) :
    AtMostOneOther edge ↔ ∃ q : Perm α, (∀ v, edge v (q v)) ∧
      ∀ p : Perm α, (∀ v, edge v (p v)) →
        ∃ orient : α → Bool, Alternating.Consistent q orient ∧ Alternating.chosenRow id q orient = p := by
  classical
  constructor
  · intro narrow
    let other (v : α) := if found : ∃ w, w ≠ v ∧ Allowed edge v w then found.choose else v
    have accepted (v : α) : Allowed edge v (other v) := by
      unfold other
      by_cases found : ∃ w, w ≠ v ∧ Allowed edge v w
      · rw [dite_eq_left found]
        exact found.choose_spec.2
      · rw [dite_eq_right found]
        exact ⟨loops v,.refl⟩
    have covers (v w : α) (yes : Allowed edge v w) : w = v ∨ w = other v := by
      by_cases stays : w = v
      · exact Or.inl stays
      have existsOther : ∃ x, x ≠ v ∧ Allowed edge v x := ⟨w,stays,yes⟩
      refine Or.inr ?_
      unfold other
      rw [dite_eq_left existsOther]
      exact narrow v w existsOther.choose stays existsOther.choose_spec.1 yes existsOther.choose_spec.2
    let q := Equiv.ofBijective other (step_bijective loops other accepted covers)
    exact ⟨q,fun v => (accepted v).1,fun _ valid => covered_permutations_are_mixes covers valid⟩
  · rintro ⟨q,_,all⟩ v x y hx hy allowedX allowedY
    have determine (w : α) (different : w ≠ v) (allowed : Allowed edge v w) : w = q v := by
      obtain ⟨p,hit,compatible⟩ := allowed_extends loops allowed
      obtain ⟨orient,_,mixed⟩ := all p compatible
      have chosen : Alternating.chosenRow id q orient v = w := (congrFun mixed v).trans hit
      cases side : orient v
      · simp [Alternating.chosenRow,side] at chosen
        exact (different chosen.symm).elim
      · simpa [Alternating.chosenRow,side] using chosen.symm
    exact (determine x hx allowedX).trans (determine y hy allowedY).symm

end CanonicalResidual.SignedChoice.CyclicSupport
