import ModThreeResidueProductBoardNative
import ModThreeResidueBoundaryAlias

/-! Upper implications can replace the full product relation when the affine
test is chosen in the right polarity. The positive and negative keys remain
separate, and each is shared across all rows using it. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance

open Cslib.Logic.PL Cslib.Complexity
open Glue (Cell accepts)

set_option maxHeartbeats 9500000
set_option maxRecDepth 23000

abbrev Plan := Bool × Cell
abbrev SignedKey := Bool × Key
abbrev Name := Nat ⊕ SignedKey
abbrev Equation := List (Name × F) × F
abbrev Input := List Equation × CNF Name

def view (positive b : Bool) : Bool := if positive then b else !b
def phase (positive : Bool) (p : F) : F := if positive then p else -p

def orientations (c : Cell) : List Plan :=
  if c.pole = 0 then [(true,c),(false,c)]
  else if c.pole = 1 then [(true,c)] else [(false,c)]

def names (p : Plan) : List SignedKey := (ports p.2).map (fun k => (p.1,k))

def table (cs : List Cell) : List SignedKey :=
  ((cs.flatMap orientations).flatMap names).dedup

def coefficient (positive : Bool) (pole : F) : F :=
  if positive then 1-2*phase positive pole else -(1-2*phase positive pole)

def right (positive : Bool) (pole : F) : F :=
  1-phase positive pole * phase positive pole

def equation (p : Plan) : Equation :=
  let c := p.2
  let t := coefficient p.1 c.pole
  ([(.inl c.x,t),(.inl c.y,t),(.inl c.z,t),
    (.inr (p.1,key c.x c.y),2),(.inr (p.1,key c.x c.z),2),(.inr (p.1,key c.y c.z),2)],
    right p.1 c.pole)

def upperClauses (k : SignedKey) : CNF Name :=
  [[(.inr k,false),(.inl k.2.1,k.1)],[(.inr k,false),(.inl k.2.2,k.1)]]

def compile (cs : List Cell) : Input :=
  ((cs.flatMap orientations).map equation,(table cs).flatMap upperClauses)

def evaluate (r : Equation) (a : Name → Bool) : F :=
  (r.1.map fun p => p.2 * bit (a p.1)).sum

def Models (q : Input) (a : Name → Bool) : Prop :=
  q.2.eval a = true ∧ ∀ r ∈ q.1,evaluate r a = r.2

def Upper (p x y : Bool) : Prop := p = true → (x && y) = true

instance (p x y : Bool) : Decidable (Upper p x y) := by
  unfold Upper
  exact inferInstance

def edge (a : Name → Bool) (s : Bool) (x y : Nat) : Bool := a (.inr (s,key x y))
def boundary (a : Name → Bool) (x : Nat) : Bool := a (.inl x)
def lift (a : Nat → Bool) : Name → Bool :=
  Sum.elim a (fun k => view k.1 (a k.2.1) && view k.1 (a k.2.2))

theorem upper_clause_exact (a : Name → Bool) (k : SignedKey) :
    (upperClauses k).eval a = true ↔
      Upper (a (.inr k)) (view k.1 (boundary a k.2.1)) (view k.1 (boundary a k.2.2)) := by
  unfold upperClauses boundary
  cases k.1 <;> cases h : a (.inr k) <;> cases h₁ : a (.inl k.2.1) <;>
    cases h₂ : a (.inl k.2.2) <;> simp [CNF.eval,Clause.eval,Literal.eval,view,Upper,h,h₁,h₂]

theorem key_upper_exact (a : Name → Bool) (s : Bool) (x y : Nat) :
    (upperClauses (s,key x y)).eval a = true ↔
      Upper (edge a s x y) (view s (boundary a x)) (view s (boundary a y)) := by
  rw [upper_clause_exact]
  unfold edge key
  split <;> simp [Upper,Bool.and_comm]

def Quadratic (p : F) (x y z u v w : Bool) : Prop :=
  (1-2*p)*bit x + (1-2*p)*bit y + (1-2*p)*bit z +
    2*bit u + 2*bit v + 2*bit w = 1-p*p

instance (p : F) (x y z u v w : Bool) : Decidable (Quadratic p x y z u v w) := by
  unfold Quadratic
  exact inferInstance

theorem row_upper_nonempty :
    ∀ x y z u v w : Bool,Upper u x y → Upper v x z → Upper w y z →
      Quadratic 0 x y z u v w → (x || y || z) = true := by
  decide +kernel

theorem row_upper_phase_one :
    ∀ x y z u v w : Bool,Upper u x y → Upper v x z → Upper w y z →
      Quadratic 1 x y z u v w → Allowed 1 x y z := by
  decide +kernel

theorem phase_view_exact :
    ∀ s : Bool,∀ p : F,∀ x y z : Bool,
      Allowed (phase s p) (view s x) (view s y) (view s z) ↔ Allowed p x y z := by
  decide +kernel

private theorem phase_zero_two_sides :
    ∀ x y z : Bool,((x || y || z) = true ∧ (!x || !y || !z) = true) ↔ Allowed 0 x y z := by
  decide +kernel

private theorem all_poles : ∀ p : F,p = 0 ∨ p = 1 ∨ p = 2 := by
  decide +kernel

private theorem scaled_sides :
    ∀ (s : Bool) (p : F) (x y z : Bool),
      coefficient s p * bit x + coefficient s p * bit y + coefficient s p * bit z =
        (1-2*phase s p)*bit (view s x) + (1-2*phase s p)*bit (view s y) +
        (1-2*phase s p)*bit (view s z) := by
  decide +kernel

theorem equation_exact (a : Name → Bool) (s : Bool) (c : Cell) :
    evaluate (equation (s,c)) a = (equation (s,c)).2 ↔
      Quadratic (phase s c.pole) (view s (boundary a c.x)) (view s (boundary a c.y))
        (view s (boundary a c.z)) (edge a s c.x c.y) (edge a s c.x c.z) (edge a s c.y c.z) := by
  have sc := scaled_sides s c.pole (boundary a c.x) (boundary a c.y) (boundary a c.z)
  unfold Quadratic
  rw [← sc]
  have reads :
      evaluate (equation (s,c)) a =
        coefficient s c.pole * bit (boundary a c.x) + coefficient s c.pole * bit (boundary a c.y) +
        coefficient s c.pole * bit (boundary a c.z) +
        2*bit (edge a s c.x c.y) + 2*bit (edge a s c.x c.z) + 2*bit (edge a s c.y c.z) := by
    simp only [evaluate,equation,boundary,edge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    ac_rfl
  rw [reads]
  rfl

private theorem plan_in {cs : List Cell} {s : Bool} {c : Cell}
    (hc : c ∈ cs) (hs : (s,c) ∈ orientations c) : (s,c) ∈ cs.flatMap orientations :=
  List.mem_flatMap.mpr ⟨c,hc,hs⟩

private theorem key_in {cs : List Cell} {s : Bool} {c : Cell}
    (plan : (s,c) ∈ cs.flatMap orientations) {k : Key} (used : k ∈ ports c) :
    (s,k) ∈ table cs := by
  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(s,c),plan,List.mem_map.mpr ⟨k,used,rfl⟩⟩)

private theorem key_model {cs : List Cell} {a : Name → Bool} (ok : Models (compile cs) a)
    (s : Bool) (x y : Nat) (hit : (s,key x y) ∈ table cs) :
    Upper (edge a s x y) (view s (boundary a x)) (view s (boundary a y)) := by
  apply (key_upper_exact a s x y).mp
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp ok.1 r (List.mem_flatMap.mpr ⟨(s,key x y),hit,hr⟩)

private theorem plan_model {cs : List Cell} {a : Name → Bool} (ok : Models (compile cs) a)
    {s : Bool} {c : Cell} (plan : (s,c) ∈ cs.flatMap orientations) :
    let x := view s (boundary a c.x)
    let y := view s (boundary a c.y)
    let z := view s (boundary a c.z)
    let u := edge a s c.x c.y
    let v := edge a s c.x c.z
    let w := edge a s c.y c.z
    Upper u x y ∧ Upper v x z ∧ Upper w y z ∧ Quadratic (phase s c.pole) x y z u v w :=
  ⟨key_model ok s c.x c.y (key_in plan (by simp [ports])),
   key_model ok s c.x c.z (key_in plan (by simp [ports])),
   key_model ok s c.y c.z (key_in plan (by simp [ports])),
   (equation_exact a s c).mp (ok.2 _ (List.mem_map.mpr ⟨(s,c),plan,rfl⟩))⟩

theorem compile_sound {cs : List Cell} {a : Name → Bool} (ok : Models (compile cs) a) :
    accepts cs (boundary a) := by
  apply (Glue.Alias.models_accepts cs (boundary a)).mp
  intro c hc
  change Allowed c.pole (boundary a c.x) (boundary a c.y) (boundary a c.z)
  rcases all_poles c.pole with p0 | p1 | p2
  · have pos := plan_model ok (plan_in hc (s := true) (by simp [orientations,p0]))
    have neg := plan_model ok (plan_in hc (s := false) (by simp [orientations,p0]))
    have x := row_upper_nonempty _ _ _ _ _ _ pos.1 pos.2.1 pos.2.2.1
      (by simpa [phase,p0] using pos.2.2.2)
    have y := row_upper_nonempty _ _ _ _ _ _ neg.1 neg.2.1 neg.2.2.1
      (by simpa [phase,p0] using neg.2.2.2)
    rw [p0]
    exact (phase_zero_two_sides _ _ _).mp ⟨by simpa [view] using x,by simpa [view] using y⟩
  · have pos := plan_model ok (plan_in hc (s := true) (by simp [orientations,p1]))
    rw [p1]
    simpa [view] using row_upper_phase_one _ _ _ _ _ _ pos.1 pos.2.1 pos.2.2.1
      (by simpa [phase,p1] using pos.2.2.2)
  · have ne0 : (2 : F) ≠ 0 := by decide +kernel
    have ne1 : (2 : F) ≠ 1 := by decide +kernel
    have neg := plan_model ok (plan_in hc (s := false) (by simp [orientations,p2,ne0,ne1]))
    apply (phase_view_exact false c.pole _ _ _).mp
    have one : phase false c.pole = 1 := by
      rw [p2]
      decide +kernel
    rw [one]
    exact row_upper_phase_one _ _ _ _ _ _ neg.1 neg.2.1 neg.2.2.1 (by simpa [one] using neg.2.2.2)

private theorem lift_upper (a : Nat → Bool) (k : SignedKey) :
    Upper (lift a (.inr k)) (view k.1 (boundary (lift a) k.2.1)) (view k.1 (boundary (lift a) k.2.2)) :=
  fun h => h

private theorem lift_edge (a : Nat → Bool) (s : Bool) (x y : Nat) :
    edge (lift a) s x y = (view s (a x) && view s (a y)) :=
  product_key (view s ∘ a) x y

theorem compile_complete {cs : List Cell} {a : Nat → Bool} (good : accepts cs a) :
    Models (compile cs) (lift a) := by
  constructor
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp hr
    exact (CNF.eval_eq_true_iff ..).mp ((upper_clause_exact (lift a) k).mpr (lift_upper a k)) r hit
  · intro r hr
    obtain ⟨⟨s,c⟩,p,rfl⟩ := List.mem_map.mp hr
    obtain ⟨d,hd,here⟩ := List.mem_flatMap.mp p
    have names : c = d := by
      by_cases h0 : d.pole = 0 <;> by_cases h1 : d.pole = 1 <;>
        simp [orientations,h0,h1] at here <;> tauto
    subst d
    have boundaryFits : Allowed c.pole (a c.x) (a c.y) (a c.z) :=
      (Glue.Alias.models_accepts cs a).mpr good c hd
    apply (equation_exact (lift a) s c).mpr
    have fits := (phase_view_exact s c.pole (a c.x) (a c.y) (a c.z)).mpr boundaryFits
    change Quadratic (phase s c.pole) (view s (a c.x)) (view s (a c.y)) (view s (a c.z))
      (edge (lift a) s c.x c.y) (edge (lift a) s c.x c.z) (edge (lift a) s c.y c.z)
    rw [lift_edge,lift_edge,lift_edge]
    exact (quadratic_accepts _ _ _ _).mpr fits

theorem can_round {cs : List Cell} {a : Name → Bool} (ok : Models (compile cs) a) :
    Models (compile cs) (lift (boundary a)) :=
  compile_complete (compile_sound ok)

theorem compile_exact (cs : List Cell) :
    (∃ a : Name → Bool,Models (compile cs) a) ↔ ∃ a : Nat → Bool,accepts cs a := by
  constructor
  · rintro ⟨a,ok⟩
    exact ⟨boundary a,compile_sound ok⟩
  · rintro ⟨a,ok⟩
    exact ⟨lift a,compile_complete ok⟩

theorem compile_size (cs : List Cell) :
    (compile cs).1.length ≤ 2*cs.length ∧
      (compile cs).2.length = 2*(table cs).length ∧
      (table cs).length ≤ 6*cs.length ∧ ∀ r ∈ (compile cs).2,r.length = 2 := by
  have plans : (cs.flatMap orientations).length ≤ 2*cs.length := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have size : (orientations c).length ≤ 2 := by
        by_cases h0 : c.pole = 0 <;> by_cases h1 : c.pole = 1 <;> simp [orientations,h0,h1]
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  have lengths : ∀ ps : List Plan,(ps.flatMap names).length = 3*ps.length := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [names,ports,ih,Nat.mul_succ]
  have binary : ∀ ks : List SignedKey,(ks.flatMap upperClauses).length = 2*ks.length := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k ks ih => simp [upperClauses,ih,Nat.mul_succ]
  have bound := (List.dedup_sublist ((cs.flatMap orientations).flatMap names)).length_le
  rw [lengths] at bound
  refine ⟨by simpa [compile] using plans,binary _,by unfold table; omega,?_⟩
  intro r hr
  obtain ⟨k,_,hit⟩ := List.mem_flatMap.mp hr
  simp only [upperClauses,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl <;> rfl

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance
