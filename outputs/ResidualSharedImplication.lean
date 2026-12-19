import ResidualBinaryRepairLower
import Mathlib.Data.Finset.Prod

/-! Exact clause requirements and a shared intermediate variable for bipartite implications. -/
namespace CanonicalResidual.SharedImplication

open Cslib.Logic.PL

abbrev Edge := Nat × Nat
abbrev Edges := List Edge

def row (e : Edge) : Clause Nat := [(e.1,false),(e.2,true)]

def rows (es : Edges) : CNF Nat := es.map row

def Holds (es : Edges) (a : Nat → Bool) : Prop :=
  ∀ e ∈ es, a e.1 = true → a e.2 = true

def Bipartite (es : Edges) : Prop := ∀ e ∈ es, ∀ f ∈ es, e.1 ≠ f.2

theorem rows_eval (es : Edges) (a : Nat → Bool) : (rows es).eval a = true ↔ Holds es a := by
  simp only [rows,CNF.eval_eq_true_iff,List.forall_mem_map,row,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,Bool.or_false,Bool.or_eq_true,beq_iff_eq,Holds]
  constructor
  · intro h e he on
    exact (h e he).resolve_left (fun off => Bool.false_ne_true (off.symm.trans on))
  · intro h e he
    cases value : a e.1
    · exact Or.inl rfl
    · exact Or.inr (h e he value)

private def rejected (es : Edges) (e : Edge) (v : Nat) : Bool :=
  if v = e.1 then true else if v = e.2 then false else es.any fun f => f.2 == v

private theorem rejected_left {es : Edges} (apart : Bipartite es) {e f : Edge}
    (he : e ∈ es) (hf : f ∈ es) : rejected es e f.1 = true ↔ f.1 = e.1 := by
  have none : (es.any fun g => g.2 == f.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨g,hg,eq⟩ := List.any_eq_true.mp yes
    exact apart f hf g hg (beq_iff_eq.mp eq).symm
  by_cases same : f.1 = e.1 <;> simp [rejected,same,apart f hf e he,none]

private theorem rejected_right {es : Edges} (apart : Bipartite es) {e f : Edge}
    (he : e ∈ es) (hf : f ∈ es) : rejected es e f.2 = false ↔ f.2 = e.2 := by
  have hit : (es.any fun g => g.2 == f.2) = true := List.any_eq_true.mpr ⟨f,hf,by simp⟩
  by_cases same : f.2 = e.2
  · simp [rejected,same,(apart e he e he).symm]
  · simp [rejected,same,(apart e he f hf).symm,hit]

private theorem repair_left {es : Edges} (apart : Bipartite es) {e : Edge} (he : e ∈ es) :
    Holds es (Function.update (rejected es e) e.1 false) := by
  intro f hf yes
  by_cases same : f.1 = e.1
  · simp [same] at yes
  · exact (same ((rejected_left apart he hf).mp (by simpa only [Function.update_of_ne same] using yes))).elim

private theorem repair_right {es : Edges} (apart : Bipartite es) {e : Edge} (he : e ∈ es) :
    Holds es (Function.update (rejected es e) e.2 true) := by
  intro f hf _
  by_cases same : f.2 = e.2
  · simp [same]
  · rw [Function.update_of_ne same]
    exact Bool.eq_true_of_not_eq_false (fun h => same ((rejected_right apart he hf).mp h))

/-- The lower bound applies to every pointwise equivalent CNF, including clauses of greater width. -/
theorem edge_lower_bound (es : Edges) (apart : Bipartite es) (g : CNF Nat)
    (models : ∀ a : Nat → Bool, g.eval a = true ↔ Holds es a) : es.toFinset.card ≤ g.length := by
  classical
  have witness (e : Edge) (he : e ∈ es) : ∃ r ∈ g, r.eval (rejected es e) = false := by
    have fail : g.eval (rejected es e) ≠ true := fun yes =>
      Bool.false_ne_true (((rejected_right apart he he).mpr rfl).symm.trans
        ((models _).mp yes e he ((rejected_left apart he he).mpr rfl)))
    have someFailure := mt (CNF.eval_eq_true_iff (rejected es e) g).mpr fail
    obtain ⟨r,hr⟩ := not_forall.mp someFailure
    exact ⟨r,(not_imp.mp hr).1,Bool.eq_false_iff.mpr (not_imp.mp hr).2⟩
  let pick (e : Edge) : Clause Nat := if he : e ∈ es then (witness e he).choose else []
  have picked (e : Edge) (he : e ∈ es) : pick e ∈ g ∧ (pick e).eval (rejected es e) = false := by
    simpa [pick,he] using (witness e he).choose_spec
  have signs (e : Edge) (he : e ∈ es) : (e.1,false) ∈ pick e ∧ (e.2,true) ∈ pick e := by
    obtain ⟨member,bad⟩ := picked e he
    have left := BinaryBasis.required_literal bad
      ((CNF.eval_eq_true_iff ..).mp ((models _).mpr (repair_left apart he)) _ member)
      (fun v hv => Function.update_of_ne hv ..)
    have right := BinaryBasis.required_literal bad
      ((CNF.eval_eq_true_iff ..).mp ((models _).mpr (repair_right apart he)) _ member)
      (fun v hv => Function.update_of_ne hv ..)
    rw [(rejected_left apart he he).mpr rfl] at left
    rw [(rejected_right apart he he).mpr rfl] at right
    exact ⟨left,right⟩
  have distinct : (es.toFinset : Set Edge).InjOn pick := by
    intro e he f hf equal
    have eIn := List.mem_toFinset.mp he
    have fIn := List.mem_toFinset.mp hf
    obtain ⟨left,right⟩ := signs e eIn
    rw [equal] at left right
    have bad := (picked f fIn).2
    have disagree (l : Literal Nat) (hl : l ∈ pick f) : rejected es f l.1 ≠ l.2 := fun good =>
      Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,good⟩))
    apply Prod.ext
    · apply (rejected_left apart fIn eIn).mp
      exact Bool.eq_true_of_not_eq_false (disagree (e.1,false) left)
    · apply (rejected_right apart fIn eIn).mp
      exact Bool.eq_false_iff.mpr (disagree (e.2,true) right)
  exact (Finset.card_le_card_of_injOn pick
    (fun e he => List.mem_toFinset.mpr (picked e (List.mem_toFinset.mp he)).1 :
      Set.MapsTo pick es.toFinset g.toFinset) distinct).trans (List.toFinset_card_le g)

def rectangle (xs ys : List Nat) : Edges := xs.flatMap fun x => ys.map fun y => (x,y)

theorem mem_rectangle {xs ys : List Nat} {e : Edge} : e ∈ rectangle xs ys ↔ e.1 ∈ xs ∧ e.2 ∈ ys := by
  rcases e with ⟨x,y⟩
  simp [rectangle,List.mem_flatMap,List.mem_map]

theorem rectangle_size (xs ys : List Nat) : (rectangle xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [rectangle]
  | cons x xs ih =>
    change ((ys.map fun y => (x,y)) ++ rectangle xs ys).length = (xs.length + 1) * ys.length
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem rectangle_lower (xs ys : List Nat) (nx : xs.Nodup) (ny : ys.Nodup)
    (apart : ∀ x ∈ xs, x ∉ ys) (g : CNF Nat)
    (models : ∀ a : Nat → Bool, g.eval a = (rows (rectangle xs ys)).eval a) :
    xs.length * ys.length ≤ g.length := by
  have bip : Bipartite (rectangle xs ys) := fun e he f hf same =>
    apart e.1 (mem_rectangle.mp he).1 (same ▸ (mem_rectangle.mp hf).2)
  have card : (rectangle xs ys).toFinset = xs.toFinset ×ˢ ys.toFinset := by
    ext e
    simp [Finset.mem_product,mem_rectangle]
  have lower := edge_lower_bound (rectangle xs ys) bip g
    (fun a => by rw [models a,rows_eval])
  simpa only [card,Finset.card_product,List.toFinset_card_of_nodup nx,List.toFinset_card_of_nodup ny] using lower

def factorEdges (z : Nat) (xs ys : List Nat) : Edges :=
  (xs.map fun x => (x,z)) ++ (ys.map fun y => (z,y))

def factor (z : Nat) (xs ys : List Nat) : CNF Nat := rows (factorEdges z xs ys)

theorem factor_size (z : Nat) (xs ys : List Nat) :
    (factor z xs ys).length = xs.length + ys.length := by
  simp [factor,rows,factorEdges]

theorem frame_factor_exact (frame : CNF Nat) (z : Nat) (xs ys : List Nat)
    (freshX : z ∉ xs) (freshY : z ∉ ys) (freshFrame : z ∉ frame.vars) (a : Nat → Bool) :
    (frame ++ rows (rectangle xs ys)).eval a = true ↔
      ∃ b : Bool, (frame ++ factor z xs ys).eval (Function.update a z b) = true := by
  have left_ne {x} (hx : x ∈ xs) : x ≠ z := fun eq => freshX (eq ▸ hx)
  have right_ne {y} (hy : y ∈ ys) : y ≠ z := fun eq => freshY (eq ▸ hy)
  have frame_same (b : Bool) : frame.eval (Function.update a z b) = frame.eval a := by
    apply CNF.eval_congr
    intro v hv
    exact Function.update_of_ne (fun eq : v = z => freshFrame (eq ▸ hv)) b a
  simp only [factor,CNF.eval_append,Bool.and_eq_true,rows_eval,frame_same]
  constructor
  · rintro ⟨outer,edge⟩
    classical
    let b : Bool := decide (∃ x ∈ xs, a x = true)
    refine ⟨b,outer,?_⟩
    simp only [Holds,factorEdges,List.forall_mem_append,List.forall_mem_map]
    constructor
    · intro x hx yes
      rw [Function.update_of_ne (left_ne hx)] at yes
      rw [Function.update_self]
      exact decide_eq_true ⟨x,hx,yes⟩
    · intro y hy yes
      rw [Function.update_of_ne (right_ne hy)]
      have found : ∃ x ∈ xs, a x = true := of_decide_eq_true (by simpa only [Function.update_self] using yes)
      obtain ⟨x,hx,on⟩ := found
      exact edge (x,y) (mem_rectangle.mpr ⟨hx,hy⟩) on
  · rintro ⟨b,outer,edge⟩
    refine ⟨outer,?_⟩
    intro e he first
    obtain ⟨hx,hy⟩ := mem_rectangle.mp he
    have pointsTo : (e.1,z) ∈ factorEdges z xs ys := List.mem_append_left _ (List.mem_map_of_mem hx)
    have pointsFrom : (z,e.2) ∈ factorEdges z xs ys := List.mem_append_right _ (List.mem_map_of_mem hy)
    have hub := edge (e.1,z) pointsTo (by simpa only [Function.update_of_ne (left_ne hx)] using first)
    simpa only [Function.update_of_ne (right_ne hy)] using edge (z,e.2) pointsFrom hub

end CanonicalResidual.SharedImplication

#print axioms CanonicalResidual.SharedImplication.edge_lower_bound
#print axioms CanonicalResidual.SharedImplication.rectangle_lower
#print axioms CanonicalResidual.SharedImplication.frame_factor_exact
