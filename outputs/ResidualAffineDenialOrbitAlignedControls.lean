import ResidualAffineDenialOrbitAlignedNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open DenialRank (value_zero)

set_option maxRecDepth 15000
set_option maxHeartbeats 2700000

def base : Equations := [⟨[0,1],false⟩,⟨[0,2],false⟩,⟨[0,3],false⟩]

def pivotRow : Eqn := ⟨[0],false⟩

def caseBoard (b z w : Bool) : Equations :=
  (if z || w then ⟨[1,4],b+z⟩ else ⟨[0],b⟩) :: [⟨[4],z⟩,⟨[5],w⟩]

def phase (mixed z w : Bool) : Bool := mixed && z && w

def casesList : List (Bool × Bool) := [(false,false),(false,true),(true,false),(true,true)]

def sample (mixed : Bool) : Query :=
  (base,casesList.map fun (z,w) => caseBoard (phase mixed z w) z w)

def pulse : Assignment := fun v => decide (v ≤ 3)

def point (b z w : Bool) : Assignment :=
  fun x => if x ≤ 3 then b else if x = 4 then z else if x = 5 then w else false

private theorem link {a : Assignment} (fit : base.Holds a) : a 1 = a 0 := by
  have held := fit ⟨[0,1],false⟩ (by simp [base])
  change a 0 + (a 1 + (0 : Bool)) = false at held
  rw [add_zero] at held
  cases h0 : a 0 <;> cases h1 : a 1 <;> simp_all

private theorem caseBoard_exact {a : Assignment} (fit : base.Holds a) (b z w : Bool) :
    (caseBoard b z w).Holds a ↔ a 0 = b ∧ a 4 = z ∧ a 5 = w := by
  have pins (v : Nat) (t : Bool) : (⟨[v],t⟩ : Eqn).Holds a ↔ a v = t := by
    change a v + (0 : Bool) = t ↔ _
    rw [add_zero]
  rw [caseBoard,PairHalf.holds_cons,PairHalf.holds_cons,PairHalf.holds_cons,pins,pins]
  simp only [AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,and_true]
  by_cases mix : (z || w) = true
  · rw [ite_eq_left mix]
    constructor
    · rintro ⟨held,zBit,wBit⟩
      change a 1 + (a 4 + (0 : Bool)) = b + z at held
      rw [add_zero,link fit,zBit] at held
      exact ⟨add_right_cancel held,zBit,wBit⟩
    · rintro ⟨bBit,zBit,wBit⟩
      refine ⟨?_,zBit,wBit⟩
      change a 1 + (a 4 + (0 : Bool)) = b + z
      rw [add_zero,link fit,bBit,zBit]
  · rw [ite_eq_right mix,pins]

private theorem point_base (b z w : Bool) : base.Holds (point b z w) := by
  intro e he
  simp only [base,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> cases b <;> rfl

private theorem point_models (mixed z w : Bool) :
    (caseBoard (phase mixed z w) z w).Holds (point (phase mixed z w) z w) := by
  apply (caseBoard_exact (point_base (phase mixed z w) z w) ..).mpr
  exact ⟨rfl,rfl,rfl⟩

private theorem choose_side (mixed : Bool) {a : Assignment} (fit : base.Holds a)
    (away : a 0 ≠ phase mixed (a 4) (a 5)) : AffineCoverClosure.Holds (sample mixed) a := by
  refine ⟨fit,fun d hd hit => ?_⟩
  obtain ⟨⟨z,w⟩,_,rfl⟩ := List.mem_map.mp hd
  obtain ⟨set,eqZ,eqW⟩ := (caseBoard_exact fit ..).mp hit
  exact away (by rw [eqZ,eqW]; exact set)

theorem sample_orbit_covers (mixed : Bool) (a : Assignment) (fit : base.Holds a) :
    ∃ b : Bool, AffineCoverClosure.Holds (sample mixed) (if b then moved a pulse else a) := by
  have quiet : (zeroRows base).Holds pulse := by
    apply (zeroRows_exact ..).mpr
    intro e he
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> rfl
  by_cases hit : a 0 = phase mixed (a 4) (a 5)
  · refine ⟨true,choose_side mixed ((zeroRows_preserve quiet a).mpr fit) ?_⟩
    have z : moved a pulse 4 = a 4 := by change a 4 + (0 : Bool) = a 4; exact add_zero _
    have w : moved a pulse 5 = a 5 := by change a 5 + (0 : Bool) = a 5; exact add_zero _
    change moved a pulse 0 ≠ phase mixed (moved a pulse 4) (moved a pulse 5)
    rw [z,w,← hit]
    change a 0 + true ≠ a 0
    cases a 0 <;> decide
  · exact ⟨false,choose_side mixed fit hit⟩

/-- The mixed control has a repairing choice on every orbit, but its choice is nonlinear. -/
theorem mixed_no_affine_selector {e : Eqn} (all : ∀ d ∈ (sample true).2, entails base e d = true) :
    reading pulse e = false := by
  have accepted (z w : Bool) : e.Holds (point (phase true z w) z w) := by
    have inList : (z,w) ∈ casesList := by cases z <;> cases w <;> decide
    have member : caseBoard (phase true z w) z w ∈ (sample true).2 := List.mem_map.mpr ⟨(z,w),inList,rfl⟩
    exact (entails_exact ..).mp (all _ member) _ (point_base (phase true z w) z w) (point_models true z w)
  let c := moved (moved (point false false false) (point false false true)) (point false true false)
  have singleton (z w : Bool) : AffineSystem.Holds ([e] : Equations) (point (phase true z w) z w) := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact accepted z w
  have hc : e.Holds c := AffineWidthTwo.mix3 (singleton false false) (singleton false true)
    (singleton true false) e List.mem_cons_self
  have shift : moved c pulse = point true true true := by
    funext i
    by_cases low : i ≤ 3
    · simp [c,moved,pulse,point,low]; decide
    · by_cases four : i = 4
      · simp [c,moved,pulse,point,four]; decide
      · by_cases five : i = 5 <;> simp [c,moved,pulse,point,low,four,five] <;> decide
  have shifted : e.Holds (moved c pulse) := shift.symm ▸ accepted true true
  have before := (value_zero ..).mpr hc
  have after := (value_zero ..).mpr shifted
  rw [reading_move,before] at after
  exact (zero_add _).symm.trans after

def cascade : Query := ([],[[⟨[0],false⟩,⟨[1],true⟩],[⟨[1],false⟩]])

def cascadeProgress : List Nat :=
  let p := setup cascade
  let next := tick p (false,cascade.2)
  [cascade.2.length,next.2.length,(tick p next).2.length]

def outcome (mixed : Bool) : Bool × Nat × Bool × Option Bool :=
  let q := sample mixed
  ((AffineDenialOrbit.pick (plan q) (start q).2).isSome,
    (reducedFast q).2.length,(offer base q.2 pivotRow).isSome,run q)

/-- info: ((false, 0, true, some true), (false, 4, false, some true), [2, 1, 0]) -/
#guard_msgs in
#eval (outcome false,outcome true,cascadeProgress)

#print axioms sample_orbit_covers
#print axioms mixed_no_affine_selector

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Aligned.Controls
