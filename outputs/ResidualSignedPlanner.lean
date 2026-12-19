import ResidualPairPlanner

/-! Opposite tails can imply a disjunction over two different clause bodies. -/
namespace CanonicalResidual.SignedPlan

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Phase

def Hits (a : Nat → Bool) (pair : Nat × Nat) : Prop :=
  a pair.1 = true ∨ a pair.2 = true

theorem opposite_tails {f : Key} {a : Nat → Bool} {p q : Nat × Nat} {v : Nat}
    (model : Holds a f) (pos : busRow p.1 p.2 v true ∈ f)
    (neg : busRow q.1 q.2 v false ∈ f) : Hits a p ∨ Hits a q := by
  have value : ∀ x y : Nat, ∀ s : Bool, busRow x y v s ∈ f →
      Hits a (x,y) ∨ a v = s := by
    intro x y s row
    obtain ⟨l,listed,hit⟩ := model _ row
    simp only [busRow,Finset.mem_insert,Finset.mem_singleton] at listed
    rcases listed with rfl | rfl | rfl
    · exact Or.inl (Or.inl hit)
    · exact Or.inl (Or.inr hit)
    · exact Or.inr hit
  cases bit : a v
  · exact Or.inl ((value _ _ true pos).resolve_right (by simp [bit]))
  · exact Or.inr ((value _ _ false neg).resolve_right (by simp [bit]))

instance (f : Key) (a b : Nat) (s : Bool) : Decidable (SignedBroadcast f a b s) := by
  unfold SignedBroadcast
  infer_instance

def edges (f : Key) (s : Bool) : Finset (Nat × Nat) :=
  ((vars f) ×ˢ (vars f)).filter fun e => e.1 < e.2 ∧ SignedBroadcast f e.1 e.2 s

theorem edge_spec {f : Key} {s : Bool} {p : Nat × Nat} :
    p ∈ edges f s ↔ p.1 < p.2 ∧ SignedBroadcast f p.1 p.2 s := by
  simp only [edges,Finset.mem_filter,Finset.mem_product]
  exact ⟨And.right,fun h => ⟨⟨h.2.2.1,h.2.2.2.1⟩,h⟩⟩

theorem edge_budget (f : Key) (s : Bool) : (edges f s).card ≤ (vars f).card^2 := by
  simpa only [edges,Finset.card_product,pow_two] using Finset.card_filter_le
    ((vars f) ×ˢ (vars f)) (fun e => e.1 < e.2 ∧ SignedBroadcast f e.1 e.2 s)

def plan (f : Key) : Row :=
  (edges f true ∪ edges f false).biUnion fun e => {(e.1,true),(e.2,true)}

theorem mem_plan {f : Key} {l : Literal Nat} : l ∈ plan f ↔
    ∃ (s : Bool) (p : Nat × Nat), p ∈ edges f s ∧ (l = (p.1,true) ∨ l = (p.2,true)) := by
  constructor
  · intro listed
    obtain ⟨p,e,hit⟩ := Finset.mem_biUnion.mp listed
    rcases Finset.mem_union.mp e with pos | neg
    · exact ⟨true,p,pos,by simpa using hit⟩
    · exact ⟨false,p,neg,by simpa using hit⟩
  · rintro ⟨s,p,e,hit⟩
    refine Finset.mem_biUnion.mpr ⟨p,?_,by simpa using hit⟩
    cases s
    · exact Finset.mem_union_right _ e
    · exact Finset.mem_union_left _ e

private theorem common_tail {f : Key} (large : 4 < (vars f).card) (p q : Nat × Nat) :
    ∃ v ∈ vars f, v ≠ p.1 ∧ v ≠ p.2 ∧ v ≠ q.1 ∧ v ≠ q.2 := by
  classical
  by_contra absent
  let names : Finset Nat := {p.1,p.2,q.1,q.2}
  have sub : vars f ⊆ names := by
    intro v used
    by_contra outside
    simp only [names,Finset.mem_insert,Finset.mem_singleton,not_or] at outside
    exact absent ⟨v,used,outside⟩
  have atMost : names.card ≤ 4 := by
    have t : ({p.2,q.1,q.2} : Finset Nat).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ t)
  exact (not_le_of_gt large) ((Finset.card_le_card sub).trans atMost)

theorem opposite_groups {f : Key} {a : Nat → Bool} (model : Holds a f)
    (large : 4 < (vars f).card) :
    (∀ p ∈ edges f true, Hits a p) ∨ (∀ q ∈ edges f false, Hits a q) := by
  by_cases all : ∀ p ∈ edges f true, Hits a p
  · exact Or.inl all
  · push Not at all
    obtain ⟨p,pos,absent⟩ := all
    apply Or.inr
    intro q neg
    obtain ⟨v,used,pa,pb,qa,qb⟩ := common_tail large p q
    exact (opposite_tails model ((edge_spec.mp pos).2.2.2.2 v used pa pb)
      ((edge_spec.mp neg).2.2.2.2 v used qa qb)).resolve_left absent

def offer (cap : Nat) (f : Key) : Option Key :=
  let p := plan f
  if p.Nonempty then Phase.check cap f p else none

theorem offer_sound {cap : Nat} {f out : Key} (ok : offer cap f = some out) :
    (Sat out ↔ Sat f) ∧ (vars out).card < (vars f).card := by
  unfold offer at ok
  dsimp only at ok
  split at ok
  · exact Phase.check_sound ok
  · contradiction

def prepare (cap : Nat) (f : Key) : Key := Twin.fold ((offer cap f).getD f)

theorem prepare_sat (cap : Nat) (f : Key) : Sat (prepare cap f) ↔ Sat f := by
  unfold prepare
  rw [Twin.fold_sat]
  cases h : offer cap f with
  | none => rfl
  | some out => exact (offer_sound h).1

def decideWithSigned (cap : Nat) (rows : CNF Nat) : Bool :=
  (rows.all fun c => decide (c.length ≤ 3)) &&
    let initial := prepare cap (encode (Obligation.preprocess rows))
    let reduced := Phase.run cap (vars initial).card initial
    solveWithElimination (Separator.runCuts cap (vars reduced).card reduced)

theorem decideWithSigned_correct (cap : Nat) (rows : CNF Nat) :
    decideWithSigned cap rows = true ↔ rows ∈ ThreeSAT := by
  change decideWithSigned cap rows = true ↔ (∀ c ∈ rows, c.length ≤ 3) ∧ rows.Satisfiable
  simp only [decideWithSigned,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    solveWithElimination_correct,Separator.runCuts_sat,Phase.run_sat,prepare_sat,
    sat_encode,Obligation.preprocess_sat]

end CanonicalResidual.SignedPlan

#print axioms CanonicalResidual.SignedPlan.opposite_groups
#print axioms CanonicalResidual.SignedPlan.decideWithSigned_correct
