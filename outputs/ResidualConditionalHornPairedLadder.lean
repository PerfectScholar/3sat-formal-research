import ResidualConditionalHornFactoredFeedback
import ResidualConditionalHornConflictLadder

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.PairedLadder

open Cslib.Logic.PL

set_option maxRecDepth 19500
set_option maxHeartbeats 3200000

def port (i : Nat) (b : Bool) : Nat := 3*i + if b then 1 else 0
def carry (i : Nat) : Nat := 3*i+2

theorem port_injective {i j : Nat} {b c : Bool} (same : port i b = port j c) :
    i = j ∧ b = c := by
  cases b <;> cases c <;> simp [port] at same ⊢ <;> omega

private theorem port_div (i : Nat) (b : Bool) : port i b / 3 = i := by
  cases b <;> simp only [port,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem port_mod (i : Nat) (b : Bool) : port i b % 3 = (if b then 1 else 0) := by
  cases b <;> simp only [port,Bool.false_eq_true,ite_false,ite_true] <;> omega

def ports (n : Nat) : Names := (List.range n).flatMap (fun i => [port i false,port i true])

theorem mem_ports {v n : Nat} : v ∈ ports n ↔ ∃ i < n,∃ b,v = port i b := by
  simp only [ports,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,rfl | rfl⟩
    · exact ⟨i,hi,false,rfl⟩
    · exact ⟨i,hi,true,rfl⟩
  · rintro ⟨i,hi,b,rfl⟩
    exact ⟨i,hi,by cases b <;> simp⟩

theorem ports_nodup (n : Nat) : (ports n).Nodup := by
  change ((List.range n).flatMap _).Nodup
  rw [List.nodup_flatMap]
  refine ⟨?_,?_⟩
  · intro i _
    have apart : port i false ≠ port i true := fun eq => Bool.false_ne_true (port_injective eq).2
    simp [apart]
  · refine List.nodup_range.imp ?_
    intro i j apart v hi hj
    have left : ∃ b,v = port i b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      exact hi.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have right : ∃ b,v = port j b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      exact hj.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨b,hb⟩ := left
    obtain ⟨c,hc⟩ := right
    exact apart (port_injective (hb.symm.trans hc)).1

theorem ports_count (n : Nat) : (ports n).length = 2*n := by
  simp [ports,List.length_flatMap,Nat.mul_comm]

def link (i : Nat) (b : Bool) : Row := [(carry i,false),(port i b,false),(carry (i+1),true)]
def links (i : Nat) : Rows := [link i false,link i true]

def source (n : Nat) : Rows :=
  [(carry 0,true)] :: ((List.range n).flatMap links ++ [[(carry n,false)]])

theorem source_horn_width (n : Nat) : (source n).IsHorn ∧ WidthThree (source n) := by
  have rows (r : Row) (used : r ∈ source n) : r.IsHorn ∧ r.length ≤ 3 := by
    rcases List.mem_cons.mp used with rfl | other
    · simp [Clause.IsHorn]
    rcases List.mem_append.mp other with middle | final
    · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp middle
      simp only [links,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl <;> simp [link,Clause.IsHorn]
    · obtain rfl := List.mem_singleton.mp final
      simp [Clause.IsHorn]
  exact ⟨fun r hr => (rows r hr).1,fun r hr => (rows r hr).2⟩

theorem source_count (n : Nat) : (source n).length = 2*n+2 := by
  have total : ((List.range n).flatMap links).length = 2*n := by
    simp [links,List.length_flatMap,Nat.mul_comm]
  simp [source,total,Nat.add_assoc]

def blank (a : Nat → Bool) (i : Nat) : Prop := a (port i false) = false ∧ a (port i true) = false

private def reach (a : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => reach a i && (a (port i false) || a (port i true))

private def lifted (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 3 = 2 then reach a (v/3) else a v

private theorem lifted_port (a : Nat → Bool) (i : Nat) (b : Bool) :
    lifted a (port i b) = a (port i b) := by
  cases b <;> simp [lifted,port_mod]

private theorem lifted_carry (a : Nat → Bool) (i : Nat) :
    lifted a (carry i) = reach a i := by
  have div : carry i / 3 = i := by unfold carry; omega
  have rem : carry i % 3 = 2 := by unfold carry; omega
  simp [lifted,div,rem]

private theorem prefix_false {a : Nat → Bool} {n : Nat} (off : ∃ i < n,blank a i) :
    reach a n = false := by
  induction n with
  | zero => obtain ⟨_,h,_⟩ := off; omega
  | succ n ih =>
    obtain ⟨i,hi,h⟩ := off
    have hle : i ≤ n := by omega
    rcases hle.lt_or_eq with earlier | rfl
    · simp [reach,ih ⟨i,earlier,h⟩]
    · simp [reach,h.1,h.2]

private theorem link_eval (a : Nat → Bool) (i : Nat) (b : Bool) :
    (link i b).eval a = true ↔
      a (carry i) = true → a (port i b) = true → a (carry (i+1)) = true := by
  cases hc : a (carry i) <;> cases hp : a (port i b) <;> cases hn : a (carry (i+1)) <;>
    simp [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,hc,hp,hn]

private theorem unit_eval (a : Nat → Bool) (v : Nat) (b : Bool) :
    Clause.eval a [(v,b)] = true ↔ a v = b := by
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem projection_exact (n : Nat) (a : Nat → Bool) :
    Extends (source n) (ports n) a ↔ ∃ i < n,blank a i := by
  constructor
  · rintro ⟨z,model,agrees⟩
    by_contra missing
    have good := (CNF.eval_eq_true_iff ..).mp model
    have step (i : Nat) (hi : i < n) (b : Bool) :
        (link i b).eval z = true := by
      apply good
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp [links]⟩
    have active (i : Nat) (hi : i ≤ n) : z (carry i) = true := by
      induction i with
      | zero => exact (unit_eval ..).mp (good _ List.mem_cons_self)
      | succ i ih =>
        have inside : i < n := by omega
        have selected : ∃ b,a (port i b) = true := by
          by_contra! no
          exact missing ⟨i,inside,Bool.eq_false_of_not_eq_true (no false),
            Bool.eq_false_of_not_eq_true (no true)⟩
        obtain ⟨b,hb⟩ := selected
        have value := agrees (port i b) (mem_ports.mpr ⟨i,inside,b,rfl⟩)
        exact (link_eval ..).mp (step i inside b) (ih (by omega)) (value.trans hb)
    have final : [(carry n,false)] ∈ source n :=
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    exact Bool.false_ne_true (((unit_eval ..).mp (good _ final)).symm.trans (active n le_rfl))
  · intro off
    refine ⟨lifted a,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r used
      rcases List.mem_cons.mp used with rfl | other
      · exact (unit_eval ..).mpr (lifted_carry a 0)
      rcases List.mem_append.mp other with middle | final
      · obtain ⟨i,_,row⟩ := List.mem_flatMap.mp middle
        have inPair : ∃ b,r = link i b := by
          simp only [links,List.mem_cons,List.not_mem_nil,or_false] at row
          exact row.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
        obtain ⟨b,rfl⟩ := inPair
        apply (link_eval ..).mpr
        simp only [lifted_carry,lifted_port,reach]
        intro prev value
        exact Bool.and_eq_true_iff.mpr ⟨prev,by cases b <;> simp [value]⟩
      · obtain rfl := List.mem_singleton.mp final
        exact (unit_eval ..).mpr ((lifted_carry a n).trans (prefix_false off))
    · intro v used
      obtain ⟨i,_,b,rfl⟩ := mem_ports.mp used
      exact lifted_port a i b

def choice (i : Nat) : Rows :=
  [[(port i false,true),(port i true,true)],[(port i false,false),(port i true,false)]]

def exterior (n : Nat) : Rows := (List.range n).flatMap choice

theorem exterior_width (n : Nat) : ∀ r ∈ exterior n,r.length ≤ 2 := by
  intro r used
  obtain ⟨i,_,row⟩ := List.mem_flatMap.mp used
  simp only [choice,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with rfl | rfl <;> exact le_rfl

theorem exterior_count (n : Nat) : (exterior n).length = 2*n := by
  simp [exterior,choice,List.length_flatMap,Nat.mul_comm]

theorem choice_eval (a : Nat → Bool) (i : Nat) :
    (choice i).eval a = true ↔ a (port i false) ≠ a (port i true) := by
  cases hf : a (port i false) <;> cases ht : a (port i true) <;>
    simp [choice,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hf,ht]

theorem exterior_eval (a : Nat → Bool) (n : Nat) :
    (exterior n).eval a = true ↔ ∀ i < n,a (port i false) ≠ a (port i true) := by
  simp [exterior,CNF.eval_flatMap_eq_true_iff,choice_eval]

def selected {n : Nat} (x : Fin n → Bool) (v : Nat) : Bool :=
  if h : v/3 < n then decide (v % 3 = if x ⟨v/3,h⟩ then 1 else 0) else false

theorem selected_port {n : Nat} (x : Fin n → Bool) (i : Fin n) (b : Bool) :
    selected x (port i.val b) = decide (x i = b) := by
  simp only [selected,port_div,port_mod,dite_eq_left i.isLt,Fin.eta]
  cases b <;> cases x i <;> simp

theorem selected_exterior {n : Nat} (x : Fin n → Bool) :
    (exterior n).eval (selected x) = true := by
  apply (exterior_eval ..).mpr
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  change selected x (port j.val false) ≠ selected x (port j.val true)
  rw [selected_port,selected_port]
  cases h : x j <;> decide +revert

#print axioms ports_nodup
#print axioms ports_count
#print axioms source_horn_width
#print axioms source_count
#print axioms projection_exact
#print axioms exterior_width
#print axioms exterior_count
#print axioms selected_exterior

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.PairedLadder
