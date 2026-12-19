import ResidualAffineCoverPairClosure
import ResidualAffineDisjointCover
import ResidualHornSharedProductCoordinateLift

/-! Close the affine denials before choosing coordinates or expanding their products. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineCoverLeaf (Query)
open AffineClauseVolume (deny deny_exact)
open SharedJoinHardness (Frames Joint)

set_option maxRecDepth 19000
set_option maxHeartbeats 2700000

def source (p : Frames) : Query := (p.2,p.1.map deny)

def readBack (p : Frames) (q : Query) : Frames :=
  (p.1.filter fun r => q.2.contains (deny r),q.1)

def reduce (p : Frames) : Frames := readBack p (AffineCoverPairClosure.close (source p))

private theorem safe_iff (r : Clause Nat) (a : Assignment) :
    (¬ (deny r).Holds a) ↔ r.eval a = true := by
  rw [deny_exact]
  cases r.eval a <;> simp

theorem source_exact (p : Frames) (a : Assignment) :
    AffineCoverClosure.Holds (source p) a ↔ p.1.eval a = true ∧ p.2.Holds a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun r hr => (safe_iff r a).mp (h.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)),h.1⟩
  · intro h
    refine ⟨h.2,?_⟩
    intro d hd
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    exact (safe_iff r a).mpr (h.1 r hr)

theorem read_back_exact (p : Frames) (q : Query) (pending : q.2.Sublist (source p).2)
    (a : Assignment) : (readBack p q).1.eval a = true ∧ (readBack p q).2.Holds a ↔
      AffineCoverClosure.Holds q a := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h
    refine ⟨h.2,?_⟩
    intro d hd
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp (pending.subset hd)
    have keeps : r ∈ (readBack p q).1 :=
      List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr (eq ▸ hd)⟩
    simpa only [eq] using (safe_iff r a).mpr (h.1 r keeps)
  · intro h
    refine ⟨?_,h.1⟩
    intro r hr
    exact (safe_iff r a).mp (h.2 _ (List.contains_iff_mem.mp (List.mem_filter.mp hr).2))

theorem reduce_assignment (p : Frames) (a : Assignment) :
    (reduce p).1.eval a = true ∧ (reduce p).2.Holds a ↔ p.1.eval a = true ∧ p.2.Holds a := by
  let q := source p
  exact (read_back_exact p (AffineCoverPairClosure.close q)
    (AffineCoverPairClosure.rounds_geometry q q.2.length).2 a).trans
      ((AffineCoverPairClosure.close_exact q a).trans (source_exact p a))

theorem reduce_exact (p : Frames) : Joint (reduce p) ↔ Joint p :=
  exists_congr (reduce_assignment p)

theorem retained_sublist (p : Frames) : (reduce p).1.Sublist p.1 :=
  List.filter_sublist

theorem retained_thin {p : Frames} (thin : Thin p.1) : Thin (reduce p).1 :=
  fun r hr => thin r ((retained_sublist p).subset hr)

theorem learned_inherits (p : Frames) :
    AffineCoverClosure.Within (reduce p).2 p.2 :=
  (AffineCoverPairClosure.rounds_geometry (source p) (source p).2.length).1

def makeKernel (p : Frames) : Coordinates.Kernel := Coordinates.makeKernel (reduce p)

theorem kernel_exact {p : Frames} (thin : Thin p.1) :
    Coordinates.RealModel (makeKernel p) ↔ Joint p :=
  (Coordinates.kernel_exact (retained_thin thin)).trans (reduce_exact p)

def finish (p : Frames) : Option Bool :=
  if XORSAT.solve p.2 then
    if p.1.isEmpty then some true else Coordinates.tryKernel p
  else some false

theorem finish_exact {p : Frames} {b : Bool} (hit : finish p = some b) :
    b = true ↔ Joint p := by
  by_cases live : XORSAT.solve p.2 = true
  · by_cases empty : p.1.isEmpty = true
    · have answer : true = b := by simpa [finish,live,empty] using hit
      subst b
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff p.2).mp live
      exact ⟨fun _ => ⟨a,by rw [List.isEmpty_iff.mp empty]; rfl,ha⟩,fun _ => rfl⟩
    · exact Coordinates.try_kernel_exact (by simpa [finish,live,empty] using hit)
  · have answer : false = b := by simpa [finish,live] using hit
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,_,ha⟩
    exact live ((XORSAT.solve_eq_true_iff p.2).mpr ⟨a,ha⟩)

def attempt (p : Frames) : Option Bool := finish (reduce p)

theorem attempt_exact {p : Frames} {b : Bool} (hit : attempt p = some b) :
    b = true ↔ Joint p :=
  (finish_exact hit).trans (reduce_exact p)

def solve (p : Frames) : Option Bool := (attempt p).orElse fun _ => Coordinates.solve p

theorem solve_exact {p : Frames} {b : Bool} (hit : solve p = some b) : b = true ↔ Joint p := by
  cases first : attempt p with
  | none => exact Coordinates.solve_exact (by simpa [solve,first] using hit)
  | some v =>
    have eq : v = b := by simpa [solve,first] using hit
    subst b
    exact attempt_exact first

theorem solve_extends {p : Frames} {b : Bool} (prior : Coordinates.solve p = some b) :
    solve p = some b := by
  cases first : attempt p with
  | none => simp [solve,first,prior]
  | some v =>
    have same := (attempt_exact first).trans (Coordinates.solve_exact prior).symm
    have eq : v = b := by cases v <;> cases b <;> simp_all
    simp [solve,first,eq]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored
