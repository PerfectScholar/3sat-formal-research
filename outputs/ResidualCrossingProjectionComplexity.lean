import ResidualCrossingProjection
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Native bounds for explicit crossing tails. -/
namespace CanonicalResidual.CrossingProjection

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open ComputableInPolyTime

def decideBinary (f : Instance) : Bool := TwoSAT.solve (project f)

theorem decideBinary_poly : ComputableInPolyTime decideBinary encInstance encBool :=
  TwoSAT.computableInPolyTime_solve.comp project_poly

theorem decideBinary_correct (f : Instance) (local_ : ∀ c ∈ f.1, c.length ≤ 2)
    (tails : ∀ p ∈ f.2, ∀ c ∈ p.1, ∀ d ∈ p.2, c.length + d.length ≤ 2) :
    decideBinary f = true ↔ ∃ a, Feasible f a := by
  change TwoSAT.solve (project f) = true ↔ _
  rw [TwoSAT.solve_eq_true_iff_mem, mem_TwoSAT]
  constructor
  · rintro ⟨_,a,ha⟩
    exact ⟨a,(project_iff f a).mp ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨project_width f 2 local_ tails,⟨a,(project_iff f a).mpr ha⟩⟩

private def twoAndOne (c : Clause Nat) : Port := ([c.take 2],[c.drop 2])

def fromCNF (f : CNF Nat) : Instance := ([],f.map twoAndOne)

theorem project_fromCNF (f : CNF Nat) : project (fromCNF f) = f := by
  change (f.map twoAndOne).flatMap resolve = f
  induction f with
  | nil => rfl
  | cons c f ih => simp [twoAndOne,resolve,ih,List.take_append_drop]

def TwoAndOneSAT : Set Instance :=
  {f | f.1 = [] ∧ (∀ p ∈ f.2, ∃ c d, p = ([c],[d]) ∧ c.length = 2 ∧ d.length = 1) ∧
    ∃ a, Feasible f a}

def native (f : CNF Nat) : Instance := fromCNF (SupportBlindReduction.reduceThreeSAT f)

private abbrev encClause := encList (encPair encNat encBool)

theorem fromCNF_poly : ComputableInPolyTime fromCNF encCNF encInstance := by
  have first : ComputableInPolyTime (fun c : Clause Nat => c.take 2) encClause encClause :=
    listTakeWithInput id' (const 2)
  have last : ComputableInPolyTime (fun c : Clause Nat => c.drop 2) encClause encClause :=
    listDropWithInput id' (const 2)
  have firstRow : ComputableInPolyTime (fun c : Clause Nat => [c.take 2]) encClause encCNF := by
    change ComputableInPolyTime (fun c : Clause Nat => [c.take 2]) encClause (encList encClause)
    fun_prop
  have lastRow : ComputableInPolyTime (fun c : Clause Nat => [c.drop 2]) encClause encCNF := by
    change ComputableInPolyTime (fun c : Clause Nat => [c.drop 2]) encClause (encList encClause)
    fun_prop
  exact (const ([] : CNF Nat)).prod (ComputableInPolyTime.map (firstRow.prod lastRow))

theorem native_poly : ComputableInPolyTime native encCNF encInstance :=
  fromCNF_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem native_correct (f : CNF Nat) : native f ∈ TwoAndOneSAT ↔ f ∈ ThreeSAT := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have normalized : g.Satisfiable ↔ f ∈ ThreeSAT :=
    ⟨fun yes => (SupportBlindReduction.reduceThreeSAT_correct f).mpr ⟨shape,yes⟩,
      fun yes => ((SupportBlindReduction.reduceThreeSAT_correct f).mp yes).2⟩
  have relays : ∀ p ∈ g.map twoAndOne, ∃ c d, p = ([c],[d]) ∧ c.length = 2 ∧ d.length = 1 := by
    intro p used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have length := (shape.1 r hr).1
    exact ⟨r.take 2,r.drop 2,rfl,by simp [length],by simp [length]⟩
  have equivalent : (∃ a, Feasible (fromCNF g) a) ↔ g.Satisfiable := by
    calc
      (∃ a, Feasible (fromCNF g) a) ↔ (project (fromCNF g)).Satisfiable :=
        exists_congr fun a => (project_iff (fromCNF g) a).symm
      _ ↔ g.Satisfiable := by rw [project_fromCNF]
  change ([] : CNF Nat) = [] ∧ (∀ p ∈ g.map twoAndOne, ∃ c d, p = ([c],[d]) ∧
    c.length = 2 ∧ d.length = 1) ∧ (∃ a, Feasible (fromCNF g) a) ↔ f ∈ ThreeSAT
  exact ⟨fun yes => normalized.mp (equivalent.mp yes.2.2),
    fun yes => ⟨rfl,relays,equivalent.mpr (normalized.mpr yes)⟩⟩

theorem twoAndOneSAT_npHard : NPHard encInstance TwoAndOneSAT :=
  ThreeSAT_npHard.trans ⟨native,native_poly,fun f => (native_correct f).symm⟩

end CanonicalResidual.CrossingProjection

#print axioms CanonicalResidual.CrossingProjection.decideBinary_poly
#print axioms CanonicalResidual.CrossingProjection.decideBinary_correct
#print axioms CanonicalResidual.CrossingProjection.twoAndOneSAT_npHard
