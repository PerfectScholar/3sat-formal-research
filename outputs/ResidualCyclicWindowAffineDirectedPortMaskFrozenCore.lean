import ResidualCyclicWindowAffineDirectedPortMaskNative
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction

/-! The unwanted branch forces every visible input bit. The opposite branch
still carries an arbitrary positive exact-one instance. All ordinary rows
are positive binary clauses. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 3000000
set_option maxRecDepth 17500

def pivot : Literal Nat := (0,true)

def slot (c : Clause Nat) (i : Nat) : Nat := (c.getD i (0,true)).1.succ

def parity (c : Clause Nat) : Eqn := ⟨[0,slot c 0,slot c 1,slot c 2],true⟩

def edge (x y : Nat) : Clause Nat := [(x,true),(y,true)]

def triangle (c : Clause Nat) : CNF Nat :=
  [edge (slot c 0) (slot c 1),edge (slot c 0) (slot c 2),edge (slot c 1) (slot c 2)]

def pairs (f : CNF Nat) : CNF Nat := f.flatMap triangle

def gate (v : Nat) : Clause Nat := edge 0 v.succ

def build (f : CNF Nat) : State :=
  (f.map parity,pairs f ++ f.distinctVars.map gate)

def known (v : Nat) : Bool := v != 0

def Visible (f : CNF Nat) (v : Nat) : Prop := v = 0 ∨ ∃ u ∈ f.vars, v = u.succ

def ExactPositive (f : CNF Nat) : Prop :=
  (∀ c ∈ f,c.length = 3) ∧ ∀ c ∈ f,∀ l ∈ c,l.2 = true

theorem pair_covers {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3)
    {r : Clause Nat} (used : r ∈ pairs f) :
    ∃ x ∈ f.vars,∃ y ∈ f.vars,r = edge x.succ y.succ := by
  obtain ⟨c,hc,inTriangle⟩ := List.mem_flatMap.mp used
  obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (shape c hc)
  have first : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,hc,l.2,by simp⟩
  have second : m.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,hc,m.2,by simp⟩
  have third : n.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,hc,n.2,by simp⟩
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at inTriangle
  rcases inTriangle with rfl | rfl | rfl
  · exact ⟨_,first,_,second,rfl⟩
  · exact ⟨_,first,_,third,rfl⟩
  · exact ⟨_,second,_,third,rfl⟩

theorem ordinary_shape (f : CNF Nat) :
    ∀ r ∈ (build f).2,r.length = 2 ∧ ∀ l ∈ r,l.2 = true := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · obtain ⟨c,_,one⟩ := List.mem_flatMap.mp left
    simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl | rfl | rfl <;> simp [edge]
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp right
    simp [gate,edge]

theorem affine_shape (f : CNF Nat) :
    ∀ e ∈ (build f).1,e.vars.length = 4 ∧ 0 ∈ e.vars := by
  intro e he
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
  simp [parity]

theorem thin (f : CNF Nat) : ∀ r ∈ (build f).2,r.length ≤ 2 :=
  fun r hr => (ordinary_shape f r hr).1.le

theorem edge_exact (x y : Nat) (a : Nat → Bool) :
    (edge x y).eval a = true ↔ a x = true ∨ a y = true := by
  simp [edge,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_eq_true]

theorem supported {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3)
    {v : Nat} (used : v ∈ (build f).2.vars) : Visible f v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with left | right
  · obtain ⟨x,hx,y,hy,rfl⟩ := pair_covers shape left
    simp only [edge,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h | h
    · exact Or.inr ⟨x,hx,congrArg Prod.fst h⟩
    · exact Or.inr ⟨y,hy,congrArg Prod.fst h⟩
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp right
    simp only [gate,edge,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr ⟨x,CNF.mem_distinctVars.mp hx,congrArg Prod.fst h⟩

theorem source_cube {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) (a : Nat → Bool) :
    (source (build f).2 pivot).eval a = true ↔
      a 0 = false ∧ ∀ v ∈ f.vars,a v.succ = true := by
  rw [source_model]
  change (a 0 = false ∧ (pairs f ++ f.distinctVars.map gate).eval a = true) ↔ _
  constructor
  · rintro ⟨off,body⟩
    refine ⟨off,fun v hv => ?_⟩
    have hv' := CNF.mem_distinctVars.mpr hv
    have member := List.mem_append_right (pairs f) (List.mem_map_of_mem (f := gate) hv')
    have good := (CNF.eval_eq_true_iff ..).mp body _ member
    exact ((edge_exact 0 v.succ a).mp good).resolve_left (by simp [off])
  · rintro ⟨off,all⟩
    refine ⟨off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with left | right
    · obtain ⟨x,hx,y,_,rfl⟩ := pair_covers shape left
      exact (edge_exact ..).mpr (Or.inl (all x hx))
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp right
      exact (edge_exact ..).mpr (Or.inr (all x (CNF.mem_distinctVars.mp hx)))

theorem known_board (f : CNF Nat) : (build f).1.Holds known := by
  intro e he
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
  simp [parity,AffineEquation.Holds,known,slot,Bool.add_eq_xor,Bool.zero_eq_false]

theorem source_known {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) :
    (source (build f).2 pivot).eval known = true :=
  (source_cube shape known).mpr ⟨rfl,fun v _ => by simp [known]⟩

theorem source_agrees {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) {a : Nat → Bool}
    (model : (source (build f).2 pivot).eval a = true) {v : Nat} (used : Visible f v) :
    a v = known v := by
  have facts := (source_cube shape a).mp model
  rcases used with rfl | ⟨u,hu,rfl⟩
  · exact facts.1
  · simpa [known] using facts.2 u hu

private theorem target_row {c : Clause Nat} (len : c.length = 3)
    (pos : ∀ l ∈ c,l.2 = true) {a : Nat → Bool} (on : a 0 = true) :
    (parity c).Holds a ∧ (triangle c).eval a = true ↔
      c.evalOne (fun v => !a v.succ) = true := by
  obtain ⟨⟨x,s⟩,⟨y,t⟩,⟨z,u⟩,rfl⟩ := List.length_eq_three.mp len
  have hs : s = true := pos (x,s) (by simp)
  have ht : t = true := pos (y,t) (by simp)
  have hu : u = true := pos (z,u) (by simp)
  subst s t u
  cases hx : a x.succ <;> cases hy : a y.succ <;> cases hz : a z.succ <;>
    simp [parity,triangle,slot,AffineEquation.Holds,CNF.eval_cons,edge_exact,Clause.evalOne,
      Literal.eval,Bool.add_eq_xor,Bool.zero_eq_false,on,hx,hy,hz]

theorem target_model {f : CNF Nat} (shape : ExactPositive f) {a : Nat → Bool} (on : a 0 = true) :
    ((build f).1.Holds a ∧ (build f).2.eval a = true) ↔
      f.evalOne (fun v => !a v.succ) = true := by
  have ordinary : (build f).2.eval a = true ↔ ∀ c ∈ f,(triangle c).eval a = true := by
    simp only [build,CNF.eval_append,Bool.and_eq_true,pairs,CNF.eval_flatMap_eq_true_iff,
      CNF.eval_map_eq_true_iff,gate,edge_exact,on,true_or,implies_true,and_true]
  simp only [build,AffineSystem.Holds,List.forall_mem_map,CNF.evalOne_eq_true_iff] at *
  constructor
  · rintro ⟨board,clauses⟩ c hc
    exact (target_row (shape.1 c hc) (shape.2 c hc) on).mp ⟨board c hc,ordinary.mp clauses c hc⟩
  · intro all
    have each := fun c hc => (target_row (shape.1 c hc) (shape.2 c hc) on).mpr (all c hc)
    exact ⟨fun c hc => (each c hc).1,ordinary.mpr (fun c hc => (each c hc).2)⟩

theorem target_exact {f : CNF Nat} (shape : ExactPositive f) :
    (∃ a : Nat → Bool,a 0 = true ∧ (build f).1.Holds a ∧ (build f).2.eval a = true) ↔
      f.OneSatisfiable := by
  constructor
  · rintro ⟨a,on,board,body⟩
    exact ⟨_,(target_model shape on).mp ⟨board,body⟩⟩
  · rintro ⟨a,all⟩
    let b : Nat → Bool
      | 0 => true
      | v + 1 => !a v
    have restore : (fun v => !b v.succ) = a := by
      funext v
      exact Bool.not_not (a v)
    refine ⟨b,rfl,(target_model shape (a := b) rfl).mpr ?_⟩
    rwa [restore]

theorem uniform_of_known_source {s : State} (linear : s.1.Holds known)
    (ordinary : (source s.2 pivot).eval known = true)
    (frozen : ∀ a,(source s.2 pivot).eval a = true → ∀ v ∈ s.2.vars,a v = known v) :
    Uniform s pivot ↔ ∃ a : Nat → Bool,a 0 = true ∧ s.1.Holds a ∧ s.2.eval a = true := by
  constructor
  · rintro ⟨d,flip,kern,transport⟩
    let b := PortSymmetry.translate d known
    have delta : (fun v => b v + known v) = d := by
      funext v
      unfold b PortSymmetry.translate
      cases d v <;> cases known v <;> rfl
    have law : s.1.Holds b := (PortSymmetry.Repair.Homogeneous.translated
      s.1 known b linear).mpr (by rw [delta]; exact kern)
    have on : b 0 = true := by
      change d 0 + false = true
      change d 0 = true at flip
      rw [flip]
      rfl
    exact ⟨b,on,law,transport known ordinary⟩
  · rintro ⟨b,on,law,body⟩
    let d : Nat → Bool := fun v => b v + known v
    have delta : (PortSymmetry.Repair.Homogeneous.directions s.1).Holds d :=
      (PortSymmetry.Repair.Homogeneous.translated s.1 known b linear).mp law
    have flipped : d pivot.1 = true := by change b 0 + false = true; rw [on]; rfl
    refine ⟨d,flipped,delta,fun a live => ?_⟩
    have same : s.2.eval (PortSymmetry.translate d a) = s.2.eval b := by
      apply CNF.eval_congr
      intro v used
      have knownBit := frozen a live v used
      change (b v + known v) + a v = b v
      rw [knownBit]
      cases b v <;> cases known v <;> rfl
    exact same.trans body

theorem uniform_iff_target {f : CNF Nat} (shape : ∀ c ∈ f,c.length = 3) :
    Uniform (build f) pivot ↔
      ∃ a : Nat → Bool,a 0 = true ∧ (build f).1.Holds a ∧ (build f).2.eval a = true :=
  uniform_of_known_source (known_board f) (source_known shape)
    (fun _ live _ used => source_agrees shape live (supported shape used))

theorem uniform_exact {f : CNF Nat} (shape : ExactPositive f) :
    Uniform (build f) pivot ↔ f.OneSatisfiable :=
  (uniform_iff_target shape.1).trans (target_exact shape)

#print axioms source_cube
#print axioms known_board
#print axioms target_model
#print axioms uniform_of_known_source
#print axioms uniform_iff_target
#print axioms uniform_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore
