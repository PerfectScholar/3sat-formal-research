import ResidualAffineObservationRankPrivateGroupFibreRankNative
import ResidualAffinePhaseMaskJointFactorsNative

/-! The independent coordinates of private directions support a component
graph that omits variables already fixed in an exterior fibre. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)
open AffineTriangularPivots (cold_exact Homogeneous zero_model xor_model)
open PrivateGroupMass (directions locked locked_exact)
open Phases (Input)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness (kernel_xor_exact)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16300

abbrev Units := List (Nat × Equations)
abbrev ReadTable := List Nat × List (List Nat)

def basis (p : Input) : List Nat := (frame p).2

def unit (F : Equations) (ns : List Nat) (j : Nat) : Equations :=
  (ns.map fun i => pin (i,i == j)) ++ F

def units (p : Input) : Units :=
  let f := frame p
  f.2.map fun j => (j,unit f.1.1 f.2 j)

def influence (u : Units) (v : Nat) : List Nat :=
  (u.filter fun q => phaseValue q.2 v).map Prod.fst

def readTable (p : Input) : ReadTable :=
  let u := units p
  let ns := p.2.distinctVars
  (ns,ns.map (influence u))

def lookup (t : ReadTable) (v : Nat) : List Nat := (t.2[t.1.idxOf v]?).getD []

def footprint (t : ReadTable) (c : Clause Nat) : List Nat := c.flatMap fun l => lookup t l.1

theorem lookup_exact {p : Input} {v : Nat} (used : v ∈ p.2.distinctVars) :
    lookup (readTable p) v = influence (units p) v := by
  simp [lookup,readTable,List.idxOf_lt_length_iff.mpr used]

private theorem homogeneous_directions (F : Equations) (outside : List Nat) :
    Homogeneous (directions F outside) := by
  intro e he
  rcases List.mem_append.mp he with cold | hom
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp cold
    rfl
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hom
    rfl

theorem direction_live (p : Input) : XORSAT.Satisfiable (frame p).1.1 :=
  ⟨_,zero_model (homogeneous_directions p.1.1 p.1.2)⟩

theorem difference_direction {p : Input} {a b : Assignment} (ha : p.1.1.Holds a)
    (hb : p.1.1.Holds b) (same : ∀ v ∈ p.1.2, b v = a v) :
    (frame p).1.1.Holds (FlipNormalization.xor a b) := by
  refine (holds_append ..).mpr ⟨(cold_exact ..).mpr ?_,(kernel_xor_exact ha b).mpr hb⟩
  intro v hv
  change (a v ^^ b v) = false
  rw [same v hv]
  cases a v <;> rfl

theorem add_direction {p : Input} {a d : Assignment} (ha : p.1.1.Holds a)
    (hd : (frame p).1.1.Holds d) :
    p.1.1.Holds (FlipNormalization.xor a d) ∧
      ∀ v ∈ p.1.2, (FlipNormalization.xor a d) v = a v := by
  obtain ⟨pins,hom⟩ := (holds_append ..).mp hd
  refine ⟨AffineTriangularPivots.xor_board ha
    (fun e he => hom ⟨e.vars,false⟩ (List.mem_map_of_mem he)),?_⟩
  intro v hv
  change (a v ^^ d v) = a v
  rw [(cold_exact ..).mp pins v hv,Bool.xor_false]

private theorem unit_exact (F : Equations) (ns : List Nat) (j : Nat) (d : Assignment) :
    (unit F ns j).Holds d ↔ F.Holds d ∧ ∀ i ∈ ns, d i = (i == j) := by
  rw [unit,holds_append,and_comm]
  simp only [AffineSystem.Holds,List.forall_mem_map,AffineClauseVolume.pin_holds]

private theorem unit_live (p : Input) (j : Nat) :
    ∃ d : Assignment, (unit (frame p).1.1 (basis p) j).Holds d := by
  obtain ⟨d,hd,reads⟩ := cutBasis_realizes (direction_live p) p.2.distinctVars (fun i => i == j)
  exact ⟨d,(unit_exact ..).mpr ⟨hd,reads⟩⟩

private theorem unit_read {p : Input} {j v : Nat} {d : Assignment}
    (hd : (unit (frame p).1.1 (basis p) j).Holds d) (used : v ∈ p.2.distinctVars) :
    phaseValue (unit (frame p).1.1 (basis p) j) v = d v := by
  apply Bool.eq_iff_iff.mpr
  rw [phaseValue,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨bit,other⟩ := (AffineClauseVolume.cons_holds ..).mp he
    obtain ⟨before,readBefore⟩ := (unit_exact ..).mp hd
    obtain ⟨after,readAfter⟩ := (unit_exact ..).mp other
    exact (cutBasis_determines before after
      (fun i hi => (readBefore i hi).trans (readAfter i hi).symm) v used).trans bit
  · intro bit
    exact ⟨d,(AffineClauseVolume.cons_holds ..).mpr ⟨bit,hd⟩⟩

private theorem influence_contains {p : Input} {j v : Nat} (hj : j ∈ basis p)
    (bit : phaseValue (unit (frame p).1.1 (basis p) j) v = true) :
    j ∈ influence (units p) v :=
  List.mem_map.mpr ⟨(j,unit (frame p).1.1 (basis p) j),
    List.mem_filter.mpr ⟨List.mem_map_of_mem hj,bit⟩,rfl⟩

private theorem influence_within {p : Input} {i v : Nat} (used : i ∈ influence (units p) v) :
    i ∈ basis p := by
  obtain ⟨record,hit,rfl⟩ := List.mem_map.mp used
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
  exact hj

private def combine (u : Nat → Assignment) (selector : Assignment) : List Nat → Assignment
  | [] => fun _ => false
  | j :: js => if selector j then FlipNormalization.xor (u j) (combine u selector js)
      else combine u selector js

private theorem combine_holds {H : Equations} (linear : Homogeneous H) {u : Nat → Assignment}
    (models : ∀ j, H.Holds (u j)) (a : Assignment) (js : List Nat) :
    H.Holds (combine u a js) := by
  induction js with
  | nil => exact zero_model linear
  | cons j js ih =>
    by_cases hit : a j = true
    · simpa only [combine,hit,ite_true] using xor_model linear (models j) ih
    · simpa only [combine,ite_eq_right hit] using ih

private theorem combine_coordinate {u : Nat → Assignment} {v : Nat}
    (oneAt : ∀ j, u j v = (v == j)) (a : Assignment) (js : List Nat) (unique : js.Nodup) :
    combine u a js v = if v ∈ js then a v else false := by
  induction js with
  | nil => simp [combine]
  | cons j js ih =>
    have fresh := (List.nodup_cons.mp unique).1
    have tail := ih (List.nodup_cons.mp unique).2
    by_cases eq : v = j
    · subst v
      rw [ite_eq_left List.mem_cons_self]
      have off : combine u a js j = false := by simpa only [ite_eq_right fresh] using tail
      cases hit : a j <;> simp [combine,hit,FlipNormalization.xor,off,oneAt]
    · have skip : u j v = false := by simp [oneAt,eq]
      have member : v ∈ j::js ↔ v ∈ js := by simp [eq]
      rw [show (if v ∈ j::js then a v else false) = (if v ∈ js then a v else false) by simp [member]]
      cases hit : a j <;> simp [combine,hit,FlipNormalization.xor,skip,tail]

private theorem combine_same {u : Nat → Assignment} {v : Nat} {a b : Assignment}
    (js : List Nat) (same : ∀ j ∈ js, u j v = true → a j = b j) :
    combine u a js v = combine u b js v := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun i hi => same i (List.mem_cons_of_mem _ hi))
    cases bit : u j v
    · cases ea : a j <;> cases eb : b j <;> simp [combine,ea,eb,FlipNormalization.xor,bit,tail]
    · have eq := same j List.mem_cons_self bit
      cases ea : a j <;> simp [combine,ea,← eq,FlipNormalization.xor,tail]

/-- A variable's private read depends only on the unit directions that change
that variable. The unit directions are found by affine consistency tests. -/
theorem determines_read {p : Input} {a b : Assignment}
    (ha : (frame p).1.1.Holds a) (hb : (frame p).1.1.Holds b)
    {v : Nat} (used : v ∈ p.2.distinctVars)
    (same : ∀ i ∈ lookup (readTable p) v, a i = b i) : a v = b v := by
  classical
  let u (j : Nat) := Classical.choose (unit_live p j)
  have unitHolds (j : Nat) := Classical.choose_spec (unit_live p j)
  have all (j : Nat) : (frame p).1.1.Holds (u j) := ((unit_exact ..).mp (unitHolds j)).1
  have on (x : Assignment) (hx : (frame p).1.1.Holds x) :
      combine u x (basis p) v = x v := by
    apply cutBasis_determines (cut := p.2.distinctVars)
      (combine_holds (homogeneous_directions p.1.1 p.1.2) all x _) hx ?_ v used
    intro i hi
    have cell := combine_coordinate (u := u) (v := i)
      (fun j => ((unit_exact ..).mp (unitHolds j)).2 i hi) x (basis p) (cutBasis_nodup ..)
    simpa only [ite_eq_left (show i ∈ basis p from hi)] using cell
  have expanded : combine u a (basis p) v = combine u b (basis p) v := by
    apply combine_same
    intro j hj bit
    have read := unit_read (unitHolds j) used
    have seen := influence_contains hj (read.trans bit)
    rw [lookup_exact used] at same
    exact same j seen
  exact (on a ha).symm.trans (expanded.trans (on b hb))

theorem footprint_within (p : Input) {c : Clause Nat} (hc : c ∈ p.2) :
    footprint (readTable p) c ⊆ basis p := by
  intro i hi
  obtain ⟨l,hl,look⟩ := List.mem_flatMap.mp hi
  have v : l.1 ∈ p.2.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,hc,l.2,hl⟩)
  rw [lookup_exact v] at look
  exact influence_within look

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Components

