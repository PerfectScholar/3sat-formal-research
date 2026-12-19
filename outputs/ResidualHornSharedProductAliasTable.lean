import ResidualHornSharedProductFrontierNative
import ResidualColourPaletteBoundaryGateBackboneNative

/-! A table of canonical signed classes of an affine solution set. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment AgreesOutside)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone (Datum Table lookup)
local notation "restoreTable" => CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone.restore

set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

abbrev Scope := Equations × Names

def relates (F : Equations) (x : Nat) (r : Literal Nat) : Bool :=
  AffineWidthTwo.implies (F,⟨[x,r.1],!r.2⟩)

def sameClass (F : Equations) (x y : Nat) : Bool :=
  relates F x (y,true) || relates F x (y,false)

theorem class_exact (F : Equations) (x y : Nat) : sameClass F x y = true ↔
    ∃ b : Bool, ∀ a,F.Holds a → a x + a y = b := by
  simp [sameClass,relates,AffineWidthTwo.implies_exact,AffineEquation.Holds,Bool.exists_bool,Bool.add_eq_xor]

theorem relates_exact (F : Equations) (x : Nat) (r : Literal Nat) : relates F x r = true ↔
    ∀ a,F.Holds a → a x = r.eval a := by
  rw [relates,AffineWidthTwo.implies_exact]
  apply forall_congr' fun a => imp_congr_right fun _ => ?_
  rcases r with ⟨y,s⟩
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Literal.eval]
  cases hx : a x <;> cases hy : a y <;> cases s <;> decide

theorem class_refl (F : Equations) (x : Nat) : sameClass F x x = true :=
  (class_exact ..).mpr ⟨false,fun a _ => by cases a x <;> rfl⟩

theorem class_symm {F : Equations} {x y : Nat} (h : sameClass F x y = true) : sameClass F y x = true := by
  obtain ⟨b,hb⟩ := (class_exact ..).mp h
  exact (class_exact ..).mpr ⟨b,fun a on => (add_comm (a y) (a x)).trans (hb a on)⟩

private theorem cancelMiddle (x y z : Bool) : x + z = (x + y) + (y + z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem class_trans {F : Equations} {x y z : Nat} (h : sameClass F x y = true)
    (k : sameClass F y z = true) : sameClass F x z = true := by
  obtain ⟨b,hb⟩ := (class_exact ..).mp h
  obtain ⟨c,hc⟩ := (class_exact ..).mp k
  exact (class_exact ..).mpr ⟨b+c,fun a on => (cancelMiddle ..).trans (congrArg₂ (·+·) (hb a on) (hc a on))⟩

def firstOf (q : Scope × Nat) : Option Nat := q.1.2.find? (sameClass q.1.1 q.2)

def representative (q : Scope × Nat) : Literal Nat :=
  ((firstOf q).map fun y => (y,relates q.1.1 q.2 (y,true))).getD (q.2,true)

def constant (F : Equations) (x : Nat) : Option Bool :=
  if AffineWidthTwo.implies (F,pin (x,true)) then some true
  else if AffineWidthTwo.implies (F,pin (x,false)) then some false else none

def choose (q : Scope × Nat) : Datum :=
  match constant q.1.1 q.2 with
  | some b => (some b,(q.2,true))
  | none => (none,representative q)

def table (q : Scope) : Table := q.2.map fun x => (x,choose (q,x))

def unnecessary (q : Scope × Nat) : Bool :=
  let d := choose q
  d.1.isSome || !(d.2.1 == q.2)

def hidden (q : Scope) : Names := q.2.filter fun x => unnecessary (q,x)

theorem constant_sound {F : Equations} {x : Nat} {b : Bool} (h : constant F x = some b) :
    ∀ a,F.Holds a → a x = b := by
  unfold constant at h
  split at h
  · rename_i yes
    cases h
    exact fun a on => (AffineClauseVolume.pin_holds ..).mp ((AffineWidthTwo.implies_exact ..).mp yes a on)
  · split at h
    · rename_i no
      cases h
      exact fun a on => (AffineClauseVolume.pin_holds ..).mp ((AffineWidthTwo.implies_exact ..).mp no a on)
    · contradiction

theorem constant_none {F : Equations} {x : Nat} (h : constant F x = none) (b : Bool) :
    ¬ ∀ a,F.Holds a → a x = b := by
  intro force
  have tr := (AffineWidthTwo.implies_exact F (pin (x,b))).mpr fun a on =>
    (AffineClauseVolume.pin_holds a (x,b)).mpr (force a on)
  cases b
  · by_cases yes : AffineWidthTwo.implies (F,pin (x,true)) = true <;> simp [constant,yes,tr] at h
  · simp [constant,tr] at h

private theorem none_trans {F : Equations} {x y : Nat} (nonconstant : constant F x = none)
    (same : sameClass F x y = true) : constant F y = none := by
  cases h : constant F y with
  | none => rfl
  | some b =>
    obtain ⟨c,offset⟩ := (class_exact ..).mp same
    exfalso
    apply constant_none nonconstant (c+b)
    intro a on
    have pinned := constant_sound h a on
    have law := offset a on
    rw [pinned] at law
    have xZero : a x = a x + false := by cases a x <;> rfl
    have bZero : b + false = b := by cases b <;> rfl
    exact xZero.trans ((cancelMiddle (a x) b false).trans (congrArg₂ (·+·) law bZero))

theorem representative_sound (q : Scope) (x : Nat) {a : Assignment} (on : q.1.Holds a) :
    a x = (representative (q,x)).eval a := by
  cases h : firstOf (q,x) with
  | none => simp [representative,h,Literal.eval]
  | some y =>
    have eq : sameClass q.1 x y = true := List.find?_some h
    by_cases positive : relates q.1 x (y,true) = true
    · simpa [representative,h,positive] using (relates_exact ..).mp positive a on
    · have negative : relates q.1 x (y,false) = true := by simpa [sameClass,positive] using eq
      simpa [representative,h,positive] using (relates_exact ..).mp negative a on

theorem same_first {q : Scope} {x y : Nat} (same : sameClass q.1 x y = true) :
    firstOf (q,x) = firstOf (q,y) := by
  apply List.find?_congr
  intro z _
  exact Bool.eq_iff_iff.mpr ⟨class_trans (class_symm same),class_trans same⟩

theorem representative_home {q : Scope} {x : Nat} (known : x ∈ q.2)
    (nonconstant : constant q.1 x = none) :
    let r := representative (q,x)
    r.1 ∈ q.2 ∧ r.1 ∉ hidden q := by
  cases h : firstOf (q,x) with
  | none =>
    exact False.elim (List.find?_eq_none.mp h x known (class_refl ..))
  | some y =>
    have same : sameClass q.1 x y = true := List.find?_some h
    have home : firstOf (q,y) = some y := (same_first same).symm.trans h
    refine ⟨by simpa [representative,h] using List.mem_of_find?_eq_some h,?_⟩
    rw [show (representative (q,x)).1 = y by simp [representative,h]]
    intro used
    have selected := (List.mem_filter.mp used).2
    simp [unnecessary,choose,none_trans nonconstant same,representative,home] at selected

theorem lookup_table (q : Scope) (x : Nat) :
    lookup (table q,x) = if x ∈ q.2 then choose (q,x) else (none,(x,true)) := by
  classical
  cases h : (table q).find? (fun e => e.1 == x) with
  | none =>
    have off : x ∉ q.2 := by
      intro used
      have no := List.find?_eq_none.mp h (x,choose (q,x)) (List.mem_map_of_mem used)
      simp at no
    simp [lookup,h,off]
  | some e =>
    have same : e.1 = x := beq_iff_eq.mp (List.find?_some (p := fun v : Nat × Datum => v.1 == x) h)
    obtain ⟨y,used,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    change y = x at same
    subst y
    simp [lookup,h,used]

theorem restore_agrees {q : Scope} {a w : Assignment} (on : q.1.Holds w)
    (agrees : AgreesOutside (hidden q) w a) : restoreTable (table q) a = w := by
  classical
  funext x
  unfold CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone.restore
  rw [lookup_table]
  by_cases known : x ∈ q.2
  · rw [ite_eq_left known]
    cases h : constant q.1 x with
    | some b => simpa [choose,h] using (constant_sound h w on).symm
    | none =>
      have keep := (representative_home known h).2
      have reads := agrees _ keep
      have lifted := representative_sound q x on
      rw [choose,h]
      change (representative (q,x)).eval a = w x
      rw [lifted,Literal.eval,Literal.eval,reads]
  · have keep : x ∉ hidden q := fun used => known (List.mem_filter.mp used).1
    rw [ite_eq_right known]
    change (a x == true) = w x
    simpa using (agrees x keep).symm

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient
