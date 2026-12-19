import ResidualColourNeighbourhoodBoundaryNAEWeightedSharedMeasure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.BudgetRelation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Dominant (anchor replace replaceLit anchor_in_original)
open Closure (names_iff)
open SharedMeasure (mass mass_sublist replacement_mass)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def rawAt (f : WeightedFormula) (v : Nat) (t : Int) : Option WeightedFormula :=
  ThresholdRelation.rawAt f v (t-debit f)

theorem raw_data (f out : WeightedFormula) (v : Nat) (t : Int) (h : rawAt f v t=some out) :
    ∃ r∈f,carries v r.1=true ∧ r.1.length=2 ∧ t-debit f<r.2 ∧
      out=replace v (anchor v r) (f.erase r) := by
  unfold rawAt at h
  cases e : ThresholdRelation.select f v (t-debit f) with
  | none => simp [ThresholdRelation.rawAt,e] at h
  | some r =>
    have tests := List.find?_some e
    have full : (carries v r.1=true ∧ r.1.length=2) ∧ t-debit f<r.2 := by
      simpa [ThresholdRelation.ready,Bool.and_eq_true] using tests
    exact ⟨r,List.mem_of_find?_eq_some e,full.1.1,full.1.2,full.2,
      by simpa [ThresholdRelation.rawAt,e] using h.symm⟩

theorem debit_erase (f : WeightedFormula) (r : WeightedRow) (rm : r∈f) (wide : r.1.length=2) :
    debit (f.erase r)=debit f := by
  have e : r.1.isEmpty=false := by
    cases h : r.1 with
    | nil => simp [h] at wide
    | cons l ls => rfl
  have perm := List.perm_cons_erase rm
  have eq := ((perm.filter (fun q : WeightedRow=>q.1.isEmpty)).map Prod.snd).sum_eq
  simpa [debit,e] using eq.symm

theorem raw_exact (f out : WeightedFormula) (v : Nat) (t : Int) (g : Good f)
    (found : rawAt f v t=some out) : FeasibleAt f t↔FeasibleAt out t := by
  obtain ⟨r,rm,hit,width,guard,rfl⟩ := raw_data f out v t found
  have perm := List.perm_cons_erase rm
  have eq : FeasibleAt f t↔FeasibleAt (r::f.erase r) t :=
    exists_congr (fun a=>by rw [cost_perm perm a])
  have gg : Good (f.erase r) := fun q qm=>g q (List.erase_subset qm)
  have lower : ∀ a,debit f≤cost (f.erase r) a := by
    intro a
    rw [←debit_erase f r rm width]
    exact debit_lower _ gg a
  exact eq.trans (ThresholdRelation.force_context v r (f.erase r) t (debit f)
    (g r rm).1 hit width lower (by omega))

theorem raw_positions (f out : WeightedFormula) (v : Nat) (t : Int) (hit : rawAt f v t=some out) :
    Opposed.positions out<Opposed.positions f := by
  obtain ⟨r,rm,_,width,_,rfl⟩ := raw_data f out v t hit
  have e := Opposed.positions_perm (List.perm_cons_erase rm)
  rw [Opposed.positions_cons,width] at e
  rw [Dominant.replace_positions]
  omega

theorem raw_length (f out : WeightedFormula) (v : Nat) (t : Int) (hit : rawAt f v t=some out) :
    out.length≤f.length := by
  obtain ⟨r,rm,_,_,_,rfl⟩ := raw_data f out v t hit
  exact (List.length_map ..).le.trans (List.erase_sublist.length_le)

theorem raw_weight (f out : WeightedFormula) (v : Nat) (t : Int) (g : Good f) (hit : rawAt f v t=some out)
    (K : Int) (upper : ∀ r∈f,r.2≤K) :
    ∀ q∈out,0≤q.2 ∧ q.2≤K := by
  obtain ⟨r,rm,_,_,_,rfl⟩ := raw_data f out v t hit
  intro q qm
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
  have sf := List.erase_subset sm
  exact ⟨(g s sf).2.2,upper s sf⟩

theorem raw_names (f out : WeightedFormula) (v x : Nat) (t : Int) (g : Good f) (hit : rawAt f v t=some out)
    (off : ¬x∈names f) : ¬x∈names out := by
  obtain ⟨r,rm,rh,width,_,rfl⟩ := raw_data f out v t hit
  have anchorMem := anchor_in_original v r (g r rm).1 rh width
  intro yes
  obtain ⟨q,qm,qhit⟩ := (names_iff _ _).mp yes
  obtain ⟨s,sm,rfl⟩ := List.mem_map.mp qm
  obtain ⟨l,lm,e⟩ := carries_exact.mp qhit
  obtain ⟨z,zm,rfl⟩ := List.mem_map.mp lm
  unfold replaceLit at e
  split at e
  · exact off ((names_iff _ _).mpr ⟨r,rm,by rw [←e]; exact anchorMem⟩)
  · exact off ((names_iff _ _).mpr ⟨s,List.erase_subset sm,carries_exact.mpr ⟨z,zm,e⟩⟩)


theorem raw_mass (f out : WeightedFormula) (v : Nat) (t : Int) (g : Good f)
    (hit : rawAt f v t=some out) : SharedMeasure.mass out≤SharedMeasure.mass f := by
  obtain ⟨r,rm,_,_,_,rfl⟩ := raw_data f out v t hit
  rw [replacement_mass]
  exact mass_sublist List.erase_sublist (fun q qm=>(g q qm).2.2)

private abbrev I := encIntBin
private abbrev N := encNat
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev Y := encPair (encPair Ws N) I

theorem raw_at_poly : ComputableInPolyTime (fun p : (WeightedFormula×Nat)×Int=>rawAt p.1.1 p.1.2 p.2)
    Y (encOption Ws) := by
  let src := fst (encPair Ws N) I
  let d := debit_poly.comp src.fst'
  exact ThresholdRelation.raw_at_poly.comp (src.prod (intBin_sub' (snd (encPair Ws N) I) d))

#print axioms raw_exact
#print axioms raw_positions
#print axioms raw_names
#print axioms raw_mass
#print axioms raw_at_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.BudgetRelation
