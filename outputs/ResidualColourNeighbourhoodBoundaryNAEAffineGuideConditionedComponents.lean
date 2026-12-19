import ResidualColourNeighbourhoodBoundaryNAEAffineGuideReducedComponentsNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board BoardSat)
open TwoTerminal (Names localRows outsideRows mem_outside)
open PhaseJoin.AffineClauseLearning (pin pin_exact)
open RankSearch (Charted append_holds cons_holds)

set_option maxRecDepth 22500
set_option maxHeartbeats 11000000

def impossible : RankSearch.Eqn := ⟨[],true⟩

theorem impossible_fails (a : Nat → Bool) : ¬ impossible.Holds a := by
  simp [impossible,AffineEquation.Holds,Bool.zero_eq_false]

def onPort (p : Lit) (r : Row) : Bool := TwoTerminal.touches [p.1] r

def canBeOn (p l : Lit) : Bool := l != (p.1,!p.2)

def rowPins (p : Lit) (r : Row) : RankSearch.System :=
  if onPort p r then
    if r.length == 1 then [impossible]
    else if r.length == 3 then
      let pool := r.filter (canBeOn p)
      if pool.length == 3 then []
      else if pool.length == 2 then pool.map pin else [impossible]
    else []
  else []

def condition (s : Board) (p : Lit) : Board :=
  (pin p :: s.2.flatMap (rowPins p) ++ s.1,outsideRows s.2 [p.1])

private theorem port_iff {p : Lit} {r : Row} :
    onPort p r = true ↔ ∃ l ∈ r,l.1 = p.1 := by
  simp [onPort,PrefixAutarky.touches_iff]

private theorem on_value {p : Lit} {a : Nat → Bool} (pinned : a p.1 = p.2) {l : Lit}
    (port : l.1 = p.1) (keeps : canBeOn p l = true) : l.eval a = true := by
  rcases p with ⟨v,b⟩
  rcases l with ⟨w,c⟩
  simp at port
  subst w
  cases b <;> cases c <;> simp_all [canBeOn,Literal.eval]

private theorem off_value {p : Lit} {a : Nat → Bool} (pinned : a p.1 = p.2) {l : Lit}
    (drops : canBeOn p l = false) : l.eval a = false := by
  have eq : l = (p.1,!p.2) := by simpa [canBeOn] using drops
  rw [eq]
  cases h : p.2 <;> simp [Literal.eval,pinned,h]

private theorem triple_translate {p : Lit} {a : Nat → Bool} (pinned : a p.1 = p.2)
    (x y z : Lit) (touch : onPort p [x,y,z] = true)
    (parity : (rowEquation [x,y,z]).Holds a) : (rowPins p [x,y,z]).Holds a ↔ Mix a [x,y,z] := by
  have even := (ternary_chart ..).mp parity
  by_cases all : canBeOn p x = true ∧ canBeOn p y = true ∧ canBeOn p z = true
  · obtain ⟨l,seen,port⟩ := port_iff.mp touch
    have on : l.eval a = true := on_value pinned port (by
      rcases (show l = x ∨ l = y ∨ l = z by simpa using seen) with rfl | rfl | rfl
      · exact all.1
      · exact all.2.1
      · exact all.2.2)
    have mixed : Mix a [x,y,z] := by
      by_contra bad
      have none := bad_ternary a x y z parity bad
      have disabled : l.eval a = false := by
        rcases (show l = x ∨ l = y ∨ l = z by simpa using seen) with rfl | rfl | rfl
        · exact none.1
        · exact none.2.1
        · exact none.2.2
      rw [on] at disabled
      contradiction
    simp [rowPins,touch,all.1,all.2.1,all.2.2,mixed,AffineSystem.Holds]
  · have offX := off_value pinned (l := x)
    have offY := off_value pinned (l := y)
    have offZ := off_value pinned (l := z)
    cases hx : canBeOn p x <;> cases hy : canBeOn p y <;> cases hz : canBeOn p z <;>
      cases ex : x.eval a <;> cases ey : y.eval a <;> cases ez : z.eval a <;>
      simp_all [rowPins,AffineSystem.Holds,pin_exact,impossible_fails,
        AffineSubsumption.mix_triple,AffineSubsumption.difference,Bool.add_eq_xor]

theorem row_pins_exact {p : Lit} {r : Row} {a : Nat → Bool} (pinned : a p.1 = p.2)
    (short : r.length ≤ 3) (parity : (rowEquation r).Holds a) :
    (rowPins p r).Holds a ↔ (onPort p r = true → Mix a r) := by
  by_cases touch : onPort p r = true
  · rw [iff_true_intro touch,true_implies]
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,r⟩⟩⟩
    · simp [port_iff] at touch
    · cases h : x.eval a <;> simp [rowPins,touch,impossible,AffineSystem.Holds,AffineEquation.Holds,
        Bool.zero_eq_false,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval] at h ⊢
    · have mix := (binary_chart ..).mp parity
      simp [rowPins,touch,AffineSystem.Holds,mix]
    · have none : r = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst r
      exact triple_translate pinned x y z touch parity
  · simp [rowPins,touch,AffineSystem.Holds]

private theorem kept_iff {s : Board} {p : Lit} {r : Row} :
    r ∈ (condition s p).2 ↔ r ∈ s.2 ∧ onPort p r ≠ true := by
  simp only [condition,mem_outside,ne_eq,port_iff,not_exists,List.mem_singleton,not_and]

theorem condition_exact {s : Board} (charted : Charted s) (width : ∀ r ∈ s.2,r.length ≤ 3)
    (p : Lit) (a : Nat → Bool) :
    FourBoundary.Affine.Joint.Holds (condition s p) a ↔ a p.1 = p.2 ∧ FourBoundary.Affine.Joint.Holds s a := by
  constructor
  · rintro ⟨affine,leftover⟩
    obtain ⟨pv,rest⟩ := (cons_holds ..).mp affine
    obtain ⟨adds,base⟩ := (append_holds ..).mp rest
    have pinned : a p.1 = p.2 := by
      have literal := (pin_exact ..).mp pv
      rcases p with ⟨v,b⟩
      cases b <;> cases q : a v <;> simp_all [Literal.eval]
    refine ⟨pinned,base,(models_iff ..).mpr (fun r used => ?_)⟩
    by_cases touch : onPort p r = true
    · have all : (rowPins p r).Holds a := fun e he => adds e (List.mem_flatMap.mpr ⟨r,used,he⟩)
      exact (row_pins_exact pinned (width r used) (base _ (charted (List.mem_map_of_mem used)))).mp all touch
    · exact (models_iff ..).mp leftover r (kept_iff.mpr ⟨used,touch⟩)
  · rintro ⟨pinned,base,raw⟩
    have pinnedEq : (pin p).Holds a := by
      apply (pin_exact ..).mpr
      rcases p with ⟨v,b⟩
      cases b <;> simp_all [Literal.eval]
    refine ⟨(cons_holds ..).mpr ⟨pinnedEq,(append_holds ..).mpr ⟨?_,base⟩⟩,
      (models_iff ..).mpr (fun r used => (models_iff ..).mp raw r (kept_iff.mp used).1)⟩
    intro e used
    obtain ⟨r,hr,generated⟩ := List.mem_flatMap.mp used
    exact (row_pins_exact pinned (width r hr) (base _ (charted (List.mem_map_of_mem hr)))).mpr
      (fun _ => (models_iff ..).mp raw r hr) e generated

theorem condition_charted {s : Board} (charted : Charted s) (p : Lit) : Charted (condition s p) := by
  intro e used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (charted (List.mem_map_of_mem (kept_iff.mp hr).1)))

theorem condition_width {s : Board} (width : ∀ r ∈ s.2,r.length ≤ 3) (p : Lit) :
    ∀ r ∈ (condition s p).2,r.length ≤ 3 :=
  fun r hr => width r (kept_iff.mp hr).1

theorem condition_erases (s : Board) (p : Lit) {v : Nat} (atPort : v = p.1) :
    v ∉ (condition s p).2.vars := by
  intro live
  obtain ⟨r,hr,b,here⟩ := CNF.mem_vars.mp live
  exact (kept_iff.mp hr).2 (port_iff.mpr ⟨(v,b),here,atPort⟩)

theorem split_sat {s : Board} (charted : Charted s) (width : ∀ r ∈ s.2,r.length ≤ 3) (v : Nat) :
    BoardSat s ↔ BoardSat (condition s (v,false)) ∨ BoardSat (condition s (v,true)) := by
  constructor
  · rintro ⟨a,holds⟩
    cases h : a v
    · exact .inl ⟨a,(condition_exact charted width _ a).mpr ⟨h,holds⟩⟩
    · exact .inr ⟨a,(condition_exact charted width _ a).mpr ⟨h,holds⟩⟩
  · rintro (⟨a,holds⟩ | ⟨a,holds⟩)
    · exact ⟨a,((condition_exact charted width _ a).mp holds).2⟩
    · exact ⟨a,((condition_exact charted width _ a).mp holds).2⟩

#print axioms row_pins_exact
#print axioms condition_exact
#print axioms condition_charted
#print axioms condition_width
#print axioms condition_erases
#print axioms split_sat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents
