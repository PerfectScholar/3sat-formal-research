import ResidualLinearRingIrreducible

/-! Expose the same ring cofactor after an actual surviving singleton. -/
namespace CanonicalResidual.LinearTwoPinMinimum.RingLift.Singleton

open Cslib.Logic.PL Finset DistinctSupports
open TrailRestriction (restrict_append list_distribute)

set_option maxHeartbeats 1100000

def fresh (f : CNF Nat) : Nat := name 0 (period f)
def anchor (f : CNF Nat) : Clause Nat := [(0,true),(1,true),(fresh f,true)]
def input (f : CNF Nat) : CNF Nat := anchor f :: lift f
def allPins (f : CNF Nat) : Clause Nat := [(0,false),(1,false),(fresh f,true)]

private theorem lift_site {f : CNF Nat} {r : Clause Nat} (listed : r ∈ lift f)
    {x : Nat} (occurs : x ∈ support r) : x < 2 ∨ ∃ v i,i < period f ∧ x = name v i := by
  rcases List.mem_append.mp listed with guard | body
  · obtain ⟨v,_,part⟩ := List.mem_flatMap.mp guard
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp part
    rw [guard_support] at occurs
    rcases Finset.mem_insert.mp occurs with rfl | left
    · exact .inl (by omega)
    · obtain ⟨j,atEnd,eq⟩ := Finset.mem_image.mp left
      rcases Finset.mem_insert.mp atEnd with atFirst | rest
      · have equal : j = i := atFirst
        subst j
        exact .inr ⟨v,i,List.mem_range.mp hi,eq.symm⟩
      · have equal : j = Ring.successor (period f) i := Finset.mem_singleton.mp rest
        subst j
        exact .inr ⟨v,_,successor_lt (List.mem_range.mp hi),eq.symm⟩
  · obtain ⟨c,i,here,rfl⟩ := payload_source body
    rw [payload_support] at occurs
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp occurs
    have index := (List.getElem?_eq_some_iff.mp here).1
    exact .inr ⟨v,2*i,by unfold period; omega,eq.symm⟩

theorem fresh_absent (f : CNF Nat) : fresh f ∉ (lift f).vars := by
  intro found
  obtain ⟨r,hr,sign,used⟩ := CNF.mem_vars.mp found
  rcases lift_site hr (support_mem.mpr ⟨(fresh f,sign),used,rfl⟩) with small | ⟨v,i,inside,eq⟩
  · exact Nat.not_lt_of_ge (name_large 0 (period f)) small
  · have same := (name_eq.mp eq).2
    omega

private theorem fresh_absent_cofactor (f : CNF Nat) : fresh f ∉ (cofactor f).vars := by
  rw [← lift_pins f]
  intro found
  have kept := CNF.vars_restrictList_subset (lift f) pins (List.mem_toFinset.mpr found)
  exact fresh_absent f (List.mem_toFinset.mp (Finset.mem_sdiff.mp kept).1)

private theorem guard_pin_bound {f : CNF Nat} {r : Clause Nat} (listed : r ∈ lift f) :
    ((support r) ∩ ({0,1} : Finset Nat)).card ≤ 1 := by
  rcases List.mem_append.mp listed with guard | body
  · obtain ⟨v,_,part⟩ := List.mem_flatMap.mp guard
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp part
    have pin : support (guardedEdge (period f) v i) ∩ ({0,1} : Finset Nat) ⊆ {i%2} := by
      intro x hx
      obtain ⟨inRow,inPins⟩ := Finset.mem_inter.mp hx
      rw [guard_support] at inRow
      rcases Finset.mem_insert.mp inRow with rfl | other
      · exact Finset.mem_singleton.mpr rfl
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp other
        have large := name_large v j
        simp at inPins
        omega
    simpa using Finset.card_le_card pin
  · obtain ⟨c,i,_,rfl⟩ := payload_source body
    have pin : support (payloadRow c i) ∩ ({0,1} : Finset Nat) ⊆ ({0} : Finset Nat) := by
      intro x hx
      obtain ⟨left,right⟩ := Finset.mem_inter.mp hx
      rw [payload_support] at left
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp left
      have large := name_large v (2*i)
      simp at right
      omega
    simpa using Finset.card_le_card pin

private theorem anchor_overlap {f : CNF Nat} {r : Clause Nat} (listed : r ∈ lift f) :
    ((support r) ∩ support (anchor f)).card ≤ 1 := by
  have sub : support r ∩ support (anchor f) ⊆ support r ∩ ({0,1} : Finset Nat) := by
    intro v hv
    obtain ⟨inside,remaining⟩ := Finset.mem_inter.mp hv
    simp [anchor,support] at remaining
    refine Finset.mem_inter.mpr ⟨inside,?_⟩
    rcases remaining with rfl | rfl | rfl
    · simp
    · simp
    · obtain ⟨l,hl,same⟩ := support_mem.mp inside
      have inVars : fresh f ∈ (lift f).vars := by
        rcases l with ⟨x,b⟩
        have eq : x = fresh f := same
        subst x
        exact CNF.mem_vars.mpr ⟨r,listed,b,hl⟩
      exact (fresh_absent f inVars).elim
  exact (Finset.card_le_card sub).trans (guard_pin_bound listed)

theorem input_linear {f : CNF Nat} (shape : TripleRows f) : HornPair.LinearThree (input f) := by
  have g := lift_linear_of_rows shape
  have large : 2 ≤ fresh f := name_large .. 
  have away0 : fresh f ≠ 0 := by omega
  have away1 : fresh f ≠ 1 := by omega
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | listed
    · have n0 : 0 ≠ fresh f := Ne.symm away0
      have n1 : 1 ≠ fresh f := Ne.symm away1
      simp [anchor,support,n0,n1]
    · exact g.1 r listed
  · intro r hr s hs distinct
    rcases List.mem_cons.mp hr with rfl | one <;> rcases List.mem_cons.mp hs with rfl | two
    · contradiction
    · rw [Finset.inter_comm]; exact anchor_overlap two
    · exact anchor_overlap one
    · exact g.2 r one s two distinct

theorem input_sat {f : CNF Nat} (shape : TripleRows f) : (input f).Satisfiable := by
  obtain ⟨a,model⟩ := lift_sat f (fun r hr empty => by
    have one := (shape r hr).1
    simp [empty] at one)
  let b := Function.update a (fresh f) true
  have same : (lift f).eval b = (lift f).eval a := CNF.eval_congr fun v used => by
    have apart : v ≠ fresh f := fun eq => fresh_absent f (eq ▸ used)
    exact Function.update_of_ne apart true a
  have paid : (anchor f).eval b = true := (Clause.eval_eq_true_iff ..).mpr
    ⟨(fresh f,true),by simp [anchor],by simp [b]⟩
  exact ⟨b,by simp [input,CNF.eval_cons,paid,same,model]⟩

theorem restrict_two (f : CNF Nat) :
    (input f).restrictList pins = [(fresh f,true)] :: cofactor f := by
  have large : 2 ≤ fresh f := name_large ..
  have single : CNF.restrictList ([anchor f] : CNF Nat) pins = [[(fresh f,true)]] := by
    simp [anchor,pins,twoPins,CNF.restrictList_cons,CNF.restrictList_nil,CNF.restrict,
      Prod.mk.injEq,show fresh f ≠ 0 by omega,show fresh f ≠ 1 by omega]
  change CNF.restrictList ([anchor f] ++ lift f) pins = _
  rw [list_distribute,single,lift_pins]
  rfl

theorem restrict_all (f : CNF Nat) : (input f).restrictList (allPins f) = cofactor f := by
  change ((input f).restrictList pins).restrict (fresh f) true = _
  rw [restrict_two]
  change CNF.restrict ([[(fresh f,true)]] ++ cofactor f) (fresh f) true = _
  rw [restrict_append,CNF.restrict_eq_self_of_notMem_vars (fresh_absent_cofactor f)]
  simp [CNF.restrict]

theorem pinned_iff (f : CNF Nat) : ((input f).restrictList pins).Satisfiable ↔ f.Satisfiable := by
  rw [restrict_two,← cofactor_sat f]
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨a,(Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_cons] using yes)).2⟩
  · rintro ⟨a,yes⟩
    let b := Function.update a (fresh f) true
    have same : (cofactor f).eval b = (cofactor f).eval a := CNF.eval_congr fun v used => by
      have apart : v ≠ fresh f := fun eq => fresh_absent_cofactor f (eq ▸ used)
      exact Function.update_of_ne apart true a
    have pays : (Clause.eval b [(fresh f,true)]) = true := by
      simp [b,Clause.eval_cons,Clause.eval_nil,Literal.eval]
    exact ⟨b,by simp [CNF.eval_cons,pays,same,yes]⟩

end CanonicalResidual.LinearTwoPinMinimum.RingLift.Singleton
