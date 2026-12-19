import ResidualNAEQuadraticIteration
import ResidualCNFParityEliminationContraction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Budget

open Cslib.Logic.PL Cslib.Complexity
open Iteration (Feasible evalInteger evalInteger_exact live_hit packed_value)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold Table lookup expand table expand_model expand_satisfies)

set_option maxHeartbeats 1700000

def edgeFloor (e : Coupling) : Int := if e.1.1 == e.1.2 then e.2 else -(e.2.natAbs : Int)

def floor (es : List Coupling) : Int := (es.map edgeFloor).sum

def preferred (e : Coupling) : Bool := decide (0 < e.2)

def defect (a : Nat → Bool) (e : Coupling) : Nat :=
  if e.1.1 == e.1.2 || (edgeBit a e.1 == preferred e) then 0 else 2*e.2.natAbs

def tight (e : Energy) (r : Coupling) : Bool :=
  r.1.1 != r.1.2 && decide (e.1 - floor e.2 < (2 : Int) * r.2.natAbs)

def tightAt (slack : Int) (r : Coupling) : Bool :=
  r.1.1 != r.1.2 && decide (slack < (2 : Int) * r.2.natAbs)

def pins (e : Energy) : Pins :=
  let slack := e.1 - floor e.2
  (e.2.filter (tightAt slack)).map (fun r => (r.1,preferred r))

private theorem edge_read_eq (a : Nat → Bool) (e : Coupling) :
    intSpin (a e.1.1 == a e.1.2) e.2 = edgeFloor e + defect a e := by
  obtain ⟨⟨x,y⟩,w⟩ := e
  by_cases loop : x = y
  · subst y
    simp [intSpin,edgeFloor,defect]
  · have absCast : (w.natAbs : Int) = |w| := Int.natCast_natAbs w
    have negative (h : w < 0) : (w.natAbs : Int) = -w := by rw [absCast,abs_of_neg h]
    have nonnegative (h : 0 ≤ w) : (w.natAbs : Int) = w := by rw [absCast,abs_of_nonneg h]
    rcases lt_trichotomy w 0 with hneg | hzero | hpos
    · cases hx : a x <;> cases hy : a y <;>
        simp [intSpin,edgeFloor,defect,edgeBit,preferred,loop,hx,hy,hneg.not_gt,negative hneg] <;> omega
    · simp [intSpin,edgeFloor,defect,loop,hzero]
    · cases hx : a x <;> cases hy : a y <;>
        simp [intSpin,edgeFloor,defect,edgeBit,preferred,loop,hx,hy,hpos,nonnegative hpos.le] <;> omega

theorem score_decomposition (a : Nat → Bool) (es : List Coupling) :
    evalInteger es a = floor es + ((es.map (defect a)).sum : Int) := by
  induction es with
  | nil => simp [evalInteger,floor]
  | cons e es ih =>
    change intSpin (a e.1.1 == a e.1.2) e.2 + evalInteger es a =
      (edgeFloor e+floor es) + ((defect a e+(es.map (defect a)).sum : Nat) : Int)
    rw [edge_read_eq,ih,Int.natCast_add]
    ring

theorem floor_bound (a : Nat → Bool) (es : List Coupling) : floor es ≤ evalInteger es a := by
  rw [score_decomposition]
  omega

private theorem single_defect (a : Nat → Bool) {es : List Coupling} {r : Coupling} (hr : r ∈ es) :
    defect a r ≤ (es.map (defect a)).sum := by
  induction es with
  | nil => cases hr
  | cons x es ih =>
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · simp only [List.map_cons,List.sum_cons]
      exact (ih hr).trans (Nat.le_add_left ..)

theorem tight_forces {e : Energy} {r : Coupling} {a : Nat → Bool}
    (h : evalInteger e.2 a ≤ e.1) (hr : r ∈ e.2) (marked : tight e r = true) :
    edgeBit a r.1 = preferred r := by
  obtain ⟨off,large⟩ := Bool.and_eq_true_iff.mp marked
  have apart : r.1.1 ≠ r.1.2 := bne_iff_ne.mp off
  have charge : e.1 - floor e.2 < (2 : Int) * r.2.natAbs := of_decide_eq_true large
  by_contra wrong
  have size : defect a r = 2*r.2.natAbs := by simp [defect,apart,wrong]
  have bounded := single_defect a hr
  rw [size] at bounded
  rw [score_decomposition] at h
  omega

theorem pin_source {e : Energy} {p : (Nat × Nat) × Bool} (h : p ∈ pins e) :
    ∃ r ∈ e.2, tight e r = true ∧ p = (r.1,preferred r) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨r,(List.mem_filter.mp hr).1,(List.mem_filter.mp hr).2,rfl⟩

theorem pins_fit {e : Energy} {a : Nat → Bool} (h : energyCost a e.2 ≤ (e.1 : ℚ)) :
    (equations (pins e)).Holds a := by
  apply (pins_hold _ _).mpr
  intro p hp
  obtain ⟨r,hr,ht,rfl⟩ := pin_source hp
  exact tight_forces (by rw [← evalInteger_exact] at h; exact_mod_cast h) hr ht

theorem floor_rejects {e : Energy} (h : e.1 < floor e.2) : ¬ Feasible e := by
  rintro ⟨a,ha⟩
  rw [← evalInteger_exact] at ha
  have high := floor_bound a e.2
  have low : evalInteger e.2 a ≤ e.1 := by exact_mod_cast ha
  omega

theorem inconsistent_rejects {e : Energy} (h : XORSAT.solve (equations (pins e)) = false) :
    ¬ Feasible e := by
  rintro ⟨a,ha⟩
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,pins_fit ha⟩
  rw [h] at yes
  contradiction

def moved (ps : Table) (e : Coupling) : Term :=
  let a := lookup ps e.1.1
  let b := lookup ps e.1.2
  (edgeSupport a.1 b.1,intSpin (!(a.2 ^^ b.2)) e.2)

def install (target : Int) (ts : Terms) : Energy :=
  (target - weightAt ts [],Iteration.pairs ts)

def transport (ps : Table) (e : Energy) : Energy :=
  install e.1 (aggregate (e.2.map (moved ps)))

def normalize (e : Energy) : Energy := transport [] e

theorem edgeSupport_read (a : Nat → Bool) (x y : Nat) :
    monomial a (edgeSupport x y) = spin (a x) * spin (a y) := by
  by_cases same : x = y
  · subst y
    simp [monomial,edgeSupport,spin_sq]
  · rw [edgeSupport,ite_eq_right same]
    have h := ((List.perm_insertionSort (· ≤ ·) [x,y]).map (spin ∘ a)).prod_eq
    exact h.trans (by simp)

theorem moved_read (ps : Table) (a : Nat → Bool) (e : Coupling) :
    ((moved ps e).2 : ℚ) * monomial a (moved ps e).1 = couplingCost (expand ps a) e := by
  let u := lookup ps e.1.1
  let v := lookup ps e.1.2
  change (intSpin (!(u.2 ^^ v.2)) e.2 : ℚ) * monomial a (edgeSupport u.1 v.1) =
    (e.2 : ℚ) * (spin (a u.1 ^^ u.2) * spin (a v.1 ^^ v.2))
  rw [edgeSupport_read]
  generalize (a u.1) = x
  generalize (a v.1) = y
  generalize u.2 = p
  generalize v.2 = q
  cases x <;> cases y <;> cases p <;> cases q <;> norm_num [intSpin,spin]

theorem moved_shape (ps : Table) (e : Coupling) :
    (moved ps e).1 = [] ∨ (moved ps e).1.length = 2 := by
  change edgeSupport (lookup ps e.1.1).1 (lookup ps e.1.2).1 = [] ∨
    (edgeSupport (lookup ps e.1.1).1 (lookup ps e.1.2).1).length = 2
  by_cases same : (lookup ps e.1.1).1 = (lookup ps e.1.2).1
  · exact Or.inl (by simp [edgeSupport,same])
  · exact Or.inr (by rw [edgeSupport,ite_eq_right same,ordered,List.length_insertionSort]; rfl)

theorem moved_live {ps : Table} {e : Coupling} {v : Nat} (h : v ∈ (moved ps e).1) :
    (lookup ps e.1.1).1 ≠ (lookup ps e.1.2).1 ∧
      (v = (lookup ps e.1.1).1 ∨ v = (lookup ps e.1.2).1) := by
  let x := (lookup ps e.1.1).1
  let y := (lookup ps e.1.2).1
  change v ∈ edgeSupport x y at h
  by_cases same : x = y
  · simp [edgeSupport,same] at h
  · rw [edgeSupport,ite_eq_right same] at h
    exact ⟨same,by simpa using (List.perm_insertionSort (· ≤ ·) [x,y]).mem_iff.mp h⟩

theorem transport_exact (ps : Table) (a : Nat → Bool) (e : Energy) :
    energyCost a (transport ps e).2 ≤ ((transport ps e).1 : ℚ) ↔
      energyCost (expand ps a) e.2 ≤ (e.1 : ℚ) := by
  let ts := e.2.map (moved ps)
  have shape (t : Term) (ht : t ∈ aggregate ts) : t.1 = [] ∨ t.1.length = 2 := by
    obtain ⟨⟨r,hr,eq⟩,_⟩ := mem_aggregate ht
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    rw [← eq]
    exact moved_shape ps w
  have substituted : value a ts = energyCost (expand ps a) e.2 := by
    simp only [ts,value,energyCost,List.map_map,Function.comp_def,moved_read]
  have pack := packed_value a (aggregate ts) shape
  rw [aggregate_exact,substituted] at pack
  change energyCost a (Iteration.pairs (aggregate ts)) ≤ ((e.1 - weightAt (aggregate ts) [] : Int) : ℚ) ↔ _
  rw [Int.cast_sub]
  constructor <;> intro h <;> linarith

theorem normalize_exact (a : Nat → Bool) (e : Energy) :
    energyCost a (normalize e).2 ≤ ((normalize e).1 : ℚ) ↔ energyCost a e.2 ≤ (e.1 : ℚ) := by
  have unchanged : expand [] a = a := by funext v; simp [expand,lookup]
  simpa [normalize,unchanged] using transport_exact [] a e

theorem live_transport {ps : Table} {e : Energy} {v : Nat} (h : v ∈ liveNames (transport ps e).2) :
    ∃ r ∈ e.2, v = (lookup ps r.1.1).1 ∨ v = (lookup ps r.1.2).1 := by
  obtain ⟨r,hr,loc⟩ := live_hit.mp h
  obtain ⟨t,ht,eq,_⟩ := Iteration.pairs_origin hr
  obtain ⟨⟨s,hs,same⟩,_⟩ := mem_aggregate ht
  obtain ⟨e',used,rfl⟩ := List.mem_map.mp hs
  have inKey : v ∈ (moved ps e').1 := by rw [same,eq]; simpa using loc
  exact ⟨e',used,(moved_live inKey).2⟩

#print axioms score_decomposition
#print axioms floor_bound
#print axioms tight_forces
#print axioms inconsistent_rejects
#print axioms transport_exact
#print axioms normalize_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Budget
