import ResidualTwoPinChoiceLocal

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin

open Cslib.Logic.PL
open Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 2600000

private theorem two_used {pins : Finset Slot} (cap : pins.card ≤ 2) {u v : Slot}
    (hu : u ∈ pins) (hv : v ∈ pins) (diff : u ≠ v) :
    ∀ w ∈ pins, w = u ∨ w = v := by
  intro w hw
  by_contra! no
  have three : ({w,u,v} : Finset Slot).card = 3 := by simp [no.1,no.2,diff]
  have sub : ({w,u,v} : Finset Slot) ⊆ pins := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have le := Finset.card_le_card sub
  omega

private def held (pins : Finset Slot) (a : Slot → Bool) (s : Slot) : Bool :=
  if s ∈ pins then a s else false

private def hBit (pins : Finset Slot) (a : Slot → Bool) (i : Nat) := held pins a (.head i)

private def tBit (pins : Finset Slot) (a : Slot → Bool) (i : Nat) :=
  if .tail i ∈ pins then a (.tail i) else hBit pins a i

private def Owner (s : Slot) (i : Nat) : Prop := s = .head i ∨ s = .tail i

private theorem owner_unique {s : Slot} {i j : Nat} (h : Owner s i) (k : Owner s j) : i = j := by
  rcases h with rfl | rfl <;> simpa [Owner] using k

private theorem tail_owner {pins : Finset Slot} {a : Slot → Bool} {i : Nat}
    (on : tBit pins a i = true) : ∃ s ∈ pins,Owner s i := by
  by_cases t : Slot.tail i ∈ pins
  · exact ⟨_,t,.inr rfl⟩
  · refine ⟨Slot.head i,?_,.inl rfl⟩
    by_contra absent
    simp [tBit,t,hBit,held,absent] at on

private theorem unit_pins {pins : Finset Slot} {a : Slot → Bool} {i : Nat}
    (h : hBit pins a i = true) (t : tBit pins a i = false) :
    Slot.head i ∈ pins ∧ Slot.tail i ∈ pins := by
  constructor
  · by_contra no
    simp [hBit,held,no] at h
  · by_contra no
    simp [tBit,no,h] at t

private theorem orig_different {v : Nat} {s : Slot} {i : Nat} (owner : Owner s i) :
    Slot.orig v ≠ s := by
  rcases owner with rfl | rfl <;> simp

private theorem free_literal {v w : Literal Nat} (diff : v.1 ≠ w.1)
    {pins : Finset Slot} (cap : pins.card ≤ 2) {key : Slot} (present : key ∈ pins)
    {i : Nat} (slot : Owner key i) :
    ∃ l : Literal Nat, (l = v ∨ l = w) ∧ Slot.orig l.1 ∉ pins := by
  by_cases hv : Slot.orig v.1 ∈ pins
  · refine ⟨w,.inr rfl,?_⟩
    intro hw
    rcases two_used cap present hv (Ne.symm (orig_different slot)) _ hw with eq | eq
    · exact orig_different slot eq
    · exact diff (Slot.orig.inj eq).symm
  · exact ⟨v,.inl rfl,hv⟩

private theorem orig_write (x : Nat → Bool) (l : Literal Nat) :
    l.eval (Function.update x l.1 l.2) = true :=
  (Literal.eval_eq_true_iff ..).mpr (Function.update_self ..)

private theorem request_solutions (f : CNF Nat) (shape : f.IsExactThreeDistinct)
    (pins : Finset Slot) (cap : pins.card ≤ 2) (a : Slot → Bool) :
    ∃ x : Nat → Bool,
      (∀ v, Slot.orig v ∈ pins → x v = a (.orig v)) ∧
      (∀ i : Fin f.length, hBit pins a i = true → tBit pins a i = false → (read f[i] 0).eval x = true) ∧
      (∀ i : Fin f.length, tBit pins a i = true →
        ((read f[i] 1).eval x || (read f[i] 2).eval x) = true) := by
  classical
  let x0 (v : Nat) := a (.orig v)
  by_cases unit : ∃ i : Fin f.length, hBit pins a i = true ∧ tBit pins a i = false
  · obtain ⟨i,h,t⟩ := unit
    obtain ⟨left,right⟩ := unit_pins h t
    have limit := two_used cap left right (by simp)
    let l := read f[i] 0
    refine ⟨Function.update x0 l.1 l.2, ?_, ?_, ?_⟩
    · intro v used
      rcases limit _ used with no | no <;> contradiction
    · intro j hj tj
      have head := (unit_pins hj tj).1
      have eq : (j : Nat) = i := owner_unique (s := .head j) (.inl rfl) (limit _ head)
      have same : j = i := Fin.ext eq
      subst j
      exact orig_write x0 l
    · intro j hj
      obtain ⟨k,hk,owner⟩ := tail_owner hj
      have eq : (j : Nat) = i := owner_unique owner (limit _ hk)
      have same : j = i := Fin.ext eq
      exact (Bool.false_ne_true (t.symm.trans (same ▸ hj))).elim
  · have noUnit (x : Nat → Bool) (i : Fin f.length) (h : hBit pins a i = true)
        (t : tBit pins a i = false) : (read f[i] 0).eval x = true :=
      (unit ⟨i,h,t⟩).elim
    by_cases someTail : ∃ i : Fin f.length,tBit pins a i = true
    · obtain ⟨i,hi⟩ := someTail
      obtain ⟨q,hq,oq⟩ := tail_owner hi
      by_cases another : ∃ j : Fin f.length, tBit pins a j = true ∧ j ≠ i
      · obtain ⟨j,hj,apart⟩ := another
        obtain ⟨r,hr,orr⟩ := tail_owner hj
        have separate : q ≠ r := by
          rintro rfl
          exact apart (Fin.ext (owner_unique orr oq))
        have limit := two_used cap hq hr separate
        let l := read f[i] 1
        have distinct := suffix_distinct (shape _ (List.getElem_mem j.isLt))
        let m := if (read f[j] 1).1 = l.1 then read f[j] 2 else read f[j] 1
        have apartNames : m.1 ≠ l.1 := by
          unfold m
          split
          · rename_i same
            exact fun eq => distinct (same.trans eq.symm)
          · assumption
        let x := Function.update (Function.update x0 l.1 l.2) m.1 m.2
        refine ⟨x,?_,noUnit x,?_⟩
        · intro v used
          exact (limit _ used).elim (orig_different oq) (orig_different orr) |>.elim
        · intro k hk
          obtain ⟨s,hs,os⟩ := tail_owner hk
          rcases limit _ hs with first | second
          · have eq : k = i := Fin.ext (owner_unique os (first.symm ▸ oq))
            subst k
            apply Bool.or_eq_true_iff.mpr
            refine .inl ((Literal.eval_eq_true_iff ..).mpr ?_)
            exact (Function.update_of_ne (Ne.symm apartNames) ..).trans (Function.update_self ..)
          · have eq : k = j := Fin.ext (owner_unique os (second.symm ▸ orr))
            subst k
            have fits : m.eval x = true := orig_write _ _
            unfold m at fits
            split at fits
            · exact Bool.or_eq_true_iff.mpr (.inr fits)
            · exact Bool.or_eq_true_iff.mpr (.inl fits)
      · obtain ⟨l,which,unused⟩ := free_literal
          (suffix_distinct (shape _ (List.getElem_mem i.isLt))) cap hq oq
        let x := Function.update x0 l.1 l.2
        refine ⟨x,?_,noUnit x,?_⟩
        · intro v used
          have off : v ≠ l.1 := fun eq => unused (show Slot.orig l.1 ∈ pins from eq ▸ used)
          exact Function.update_of_ne off ..
        · intro j hj
          have eq : j = i := by_contra (fun diff => another ⟨j,hj,diff⟩)
          subst j
          have fits : l.eval x = true := orig_write _ _
          exact Bool.or_eq_true_iff.mpr (which.elim (fun eq => .inl (eq ▸ fits)) (fun eq => .inr (eq ▸ fits)))
    · exact ⟨x0,fun _ _ => rfl,noUnit x0,fun i h => (someTail ⟨i,h⟩).elim⟩

theorem local_inactive_extension (f : CNF Nat) (shape : f.IsExactThreeDistinct)
    (pins : Finset Slot) (cap : pins.card ≤ 2) (a : Slot → Bool)
    (inactive : ¬ (Slot.left ∈ pins ∧ a .left = true ∧ Slot.right ∈ pins ∧ a .right = true)) :
    ∃ m : Slot → Bool, (localRows f).eval m = true ∧ ∀ s ∈ pins, m s = a s := by
  obtain ⟨x,agrees,units,tails⟩ := request_solutions f shape pins cap a
  let m := localAssignment (held pins a .left) (held pins a .right) x (hBit pins a) (tBit pins a)
  refine ⟨m,(localRows_eval f m).mpr ?_,?_⟩
  · intro i
    apply (gadget_eval _ _ _ _ _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · by_cases p : held pins a .left = true
      · by_cases q : held pins a .right = true
        · have needs (s : Slot) (h : held pins a s = true) : s ∈ pins ∧ a s = true := by
            by_cases used : s ∈ pins <;> simp_all [held]
          obtain ⟨u,x⟩ := needs .left p
          obtain ⟨v,y⟩ := needs .right q
          exact (inactive ⟨u,x,v,y⟩).elim
        · simp [p,Bool.eq_false_iff.mpr q]
      · simp [Bool.eq_false_iff.mpr p]
    · cases h : hBit pins a i <;> cases t : tBit pins a i <;>
        simp only [Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,Bool.or_true,Bool.or_false]
      exact units i h t
    · cases t : tBit pins a i
      · simp
      · simpa only [Bool.not_true,Bool.false_or] using tails i t
  · intro s used
    cases s with
    | left => simp [m,localAssignment,held,used]
    | right => simp [m,localAssignment,held,used]
    | orig v => exact agrees v used
    | head i => simp [m,localAssignment,hBit,held,used]
    | tail i => simp [m,localAssignment,tBit,used]

theorem local_two_pin_extension {f : CNF Nat} (shape : f.IsExactThreeDistinct) (sat : f.Satisfiable)
    (pins : Finset Slot) (cap : pins.card ≤ 2) (a : Slot → Bool) :
    ∃ m : Slot → Bool, (localRows f).eval m = true ∧ ∀ s ∈ pins, m s = a s := by
  by_cases both : Slot.left ∈ pins ∧ a .left = true ∧ Slot.right ∈ pins ∧ a .right = true
  · obtain ⟨x,works⟩ := sat
    obtain ⟨m,hold,left,right⟩ := active_local_model shape works
    refine ⟨m,hold,?_⟩
    intro s ins
    rcases two_used cap both.1 both.2.2.1 (by simp) s ins with rfl | rfl
    · exact left.trans both.2.1.symm
    · exact right.trans both.2.2.2.symm
  · exact local_inactive_extension f shape pins cap a both

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin
