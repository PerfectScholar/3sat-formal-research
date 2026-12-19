import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchange

/-! The readings of a dependent family are controlled by its surviving coordinates. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)

set_option maxHeartbeats 1200000
set_option maxRecDepth 4300

private theorem xor_read (e : Eqn) (a b : Assignment) :
    parity e (FlipNormalization.xor a b) = parity e a + parity e b := by
  change (e.vars.map (fun v => a v + b v)).sum = _
  exact List.sum_map_add

private theorem xor_kills {h : Equations} {a b : Assignment} (ma : h.Holds a) (mb : h.Holds b) :
    Kills h (FlipNormalization.xor a b) := by
  intro e he
  have left : parity e a = e.rhs := ma e he
  have right : parity e b = e.rhs := mb e he
  rw [xor_read,left,right]
  cases e.rhs <;> rfl

private def read (es : Equations) (a : Assignment) (i : Fin es.length) : Bool :=
  parity (es[i.val]) a

private theorem read_models {h es : Equations} (univ : Universal h es)
    (bits : Fin es.length → Bool) : ∃ a : Assignment,h.Holds a ∧ read es a = bits := by
  obtain ⟨a,model,value⟩ := univ (List.ofFn bits) (by simp)
  refine ⟨a,model,?_⟩
  funext i
  have left : i.val < (values es a).length := by simp [values]
  have right : i.val < (List.ofFn bits).length := by simp
  have agree := List.getElem_of_eq value left
  change (values es a)[i.val] = (List.ofFn bits)[i.val]'right at agree
  simpa [read,values] using agree

private theorem pivot_read {h es : Equations} (univ : Universal h es) (i : Fin es.length) :
    ∃ d : Assignment,Kills h d ∧ ∀ j : Fin es.length,read es d j = decide (j = i) := by
  obtain ⟨a,ma,zero⟩ := read_models univ (fun _ => false)
  obtain ⟨b,mb,one⟩ := read_models univ (fun j => decide (j = i))
  refine ⟨FlipNormalization.xor a b,xor_kills ma mb,fun j => ?_⟩
  change parity es[j.val] (FlipNormalization.xor a b) = _
  rw [xor_read,show parity es[j.val] a = false from congrFun zero j,
    show parity es[j.val] b = decide (j = i) from congrFun one j]
  cases decide (j = i) <;> rfl


/-- Deleting the selected occurrence frees its coordinate in any independent list. -/
theorem free_erase_coordinate {h es : Equations} {i : Nat} {e : Eqn}
    (univ : Universal h es) (selected : es[i]? = some e) :
    free h (es.eraseIdx i) e = true := by
  obtain ⟨room,rfl⟩ := List.getElem?_eq_some_iff.mp selected
  obtain ⟨d,ambient,coordinates⟩ := pivot_read univ ⟨i,room⟩
  apply (free_exact ..).mpr
  refine ⟨d,by simpa [read] using coordinates ⟨i,room⟩,ambient,?_⟩
  intro row held
  obtain ⟨j,ne,present⟩ := List.mem_eraseIdx_iff_getElem?.mp held
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp present
  have apart : (⟨j,bound⟩ : Fin es.length) ≠ ⟨i,room⟩ :=
    fun eq => ne (congrArg Fin.val eq)
  simpa [read,apart] using coordinates ⟨j,bound⟩

/-- In an independent list, a reading controlled by the full list and by each
    one-coordinate omission is controlled by their common surviving coordinates. -/
theorem blocked_after_omissions {h es retained : Equations} {e : Eqn}
    (univ : Universal h es) (keep : Fin es.length → Prop)
    (inRetained : ∀ i, keep i → es[i.val] ∈ retained)
    (full : free h es e = false)
    (omission : ∀ i,¬ keep i → free h (es.eraseIdx i.val) e = false) :
    free h retained e = false := by
  classical
  apply (blocked_iff h retained e).mpr
  intro a background surviving
  have clean (s : Finset (Fin es.length)) (droppable : ∀ i ∈ s,¬ keep i) :
      ∃ b : Assignment,Kills h b ∧ parity e b = parity e a ∧
        ∀ i : Fin es.length, read es b i = if i ∈ s then false else read es a i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a,background,rfl,by simp⟩
    | @insert i s notin ih =>
      obtain ⟨b,hb,eb,reads⟩ := ih (fun j hj => droppable j (Finset.mem_insert_of_mem hj))
      by_cases bit : read es b i = false
      · refine ⟨b,hb,eb,fun j => ?_⟩
        by_cases same : j = i
        · subst j; simpa using bit
        · simpa [Finset.mem_insert,same] using reads j
      · obtain ⟨d,hd,dirs⟩ := pivot_read univ i
        have dropped : Kills (es.eraseIdx i.val) d := by
          intro w hw
          obtain ⟨j,apart,slot⟩ := List.mem_eraseIdx_iff_getElem?.mp hw
          obtain ⟨room,rfl⟩ := List.getElem?_eq_some_iff.mp slot
          have ne : (⟨j,room⟩ : Fin es.length) ≠ i := fun same => apart (congrArg Fin.val same)
          simpa [read,ne] using dirs ⟨j,room⟩
        have ed : parity e d = false := (blocked_iff ..).mp
          (omission i (droppable i (Finset.mem_insert_self ..))) d hd dropped
        refine ⟨FlipNormalization.xor b d,?_,?_,?_⟩
        · intro row used
          rw [xor_read,hb row used,hd row used]
          rfl
        · rw [xor_read,ed]
          change parity e b + 0 = _
          rwa [add_zero]
        · intro j
          change parity es[j.val] (FlipNormalization.xor b d) = _
          rw [xor_read,show parity es[j.val] d = _ from dirs j]
          by_cases same : j = i
          · subst j
            have yes : parity es[i.val] b = true := Bool.eq_true_of_not_eq_false bit
            rw [yes]
            simp
            rfl
          · have old : parity es[j.val] b = _ := reads j
            rw [show decide (j = i) = false from decide_eq_false_iff_not.mpr same]
            change parity es[j.val] b + 0 = _
            rw [add_zero,old]
            simp [Finset.mem_insert,same]
  obtain ⟨b,hb,eb,reads⟩ := clean (Finset.univ.filter (fun i => ¬ keep i))
    (fun i used => (Finset.mem_filter.mp used).2)
  have killed : Kills es b := by
    intro row used
    obtain ⟨i,room,rfl⟩ := List.mem_iff_getElem.mp used
    have readBit := reads ⟨i,room⟩
    by_cases kept : keep ⟨i,room⟩
    · simpa [kept,read,surviving _ (inRetained _ kept)] using readBit
    · simpa [kept,read] using readBit
  exact eb.symm.trans ((blocked_iff h es e).mp full b hb killed)

theorem controlled_agreement {h retained : Equations} {e : Eqn} {a b : Assignment}
    (ctrl : free h retained e = false) (ha : h.Holds a) (hb : h.Holds b)
    (same : ∀ w ∈ retained,parity w a = parity w b) : parity e a = parity e b := by
  have kill : Kills retained (FlipNormalization.xor a b) := by
    intro w used
    rw [xor_read,same w used]
    cases parity w b <;> rfl
  have zero := (blocked_iff ..).mp ctrl (FlipNormalization.xor a b) (xor_kills ha hb) kill
  rw [xor_read] at zero
  have zero_imp_eq (x y : Bool) : x + y = false → x = y := by cases x <;> cases y <;> decide
  exact zero_imp_eq _ _ zero

/-- A list with every Boolean reading realizable has at most one bit per
    coordinate in any list that controls all of its readings. -/
theorem controlled_length {h retained es : Equations} (univ : Universal h es)
    (controls : ∀ e ∈ es,free h retained e = false) : es.length ≤ retained.length := by
  classical
  let model (bits : Fin es.length → Bool) : Assignment := Classical.choose (read_models univ bits)
  have fits (bits : Fin es.length → Bool) : h.Holds (model bits) ∧ read es (model bits) = bits :=
    Classical.choose_spec (read_models univ bits)
  let key (bits : Fin es.length → Bool) : Fin retained.length → Bool := read retained (model bits)
  have injective : Function.Injective key := by
    intro x y same
    have agree : ∀ w ∈ retained,parity w (model x) = parity w (model y) := by
      intro e used
      obtain ⟨i,room,rfl⟩ := List.mem_iff_getElem.mp used
      exact congrFun same ⟨i,room⟩
    funext i
    have equal := controlled_agreement (controls es[i.val] (List.getElem_mem i.isLt))
      (fits x).1 (fits y).1 agree
    exact (congrFun (fits x).2 i).symm.trans (equal.trans (congrFun (fits y).2 i))
  have size := Fintype.card_le_of_injective key injective
  have powers : (2 : Nat)^es.length ≤ 2^retained.length := by
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using size
  exact (Nat.pow_le_pow_iff_right (by decide)).mp powers

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
