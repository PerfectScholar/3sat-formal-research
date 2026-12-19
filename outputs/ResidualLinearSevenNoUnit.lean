import ResidualLinearSevenNormalize
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset DistinctSupports

theorem seven_no_unit_sat {f : CNF Nat} (shape : HornPair.LinearThree f) (bound : f.length ≤ 7)
    (u v : Nat) (a b : Bool) (none : ∀ l : Literal Nat, [l] ∉ f.restrictList (twoPins u v a b)) :
    (f.restrictList (twoPins u v a b)).Satisfiable := by
  classical
  let g := f.restrictList (twoPins u v a b)
  have fewer : g.toFinset.card ≤ 7 := (List.toFinset_card_le g).trans ((CNF.length_restrictList_le ..).trans bound)
  rw [← sat_toFinset g]
  by_contra unsat
  obtain ⟨s,within,bad,fewerVars⟩ := maximum_deficit_conflict unsat
  have linear : Linear s := fun r hr t ht => cofactor_linear shape _ r (within hr) t (within ht)
  have widths (r : Clause Nat) (hr : r ∈ s) : 2 ≤ (support r).card ∧ (support r).card ≤ 3 := by
    have good := List.mem_toFinset.mp (within hr)
    have low := two_pin_nonempty shape good
    have exactSize := support_length_of_residual shape good
    refine ⟨?_,residual_at_most_three shape good⟩
    by_contra tooSmall
    have one : r.length = 1 := by omega
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
    exact none l good
  have capacity (w : Rows) (sub : w ⊆ s) := two_pin_capacity shape u v a b w (sub.trans within)
  have size : s.card = 7 := by
    have upper := (Finset.card_le_card within).trans fewer
    by_contra small
    exact bad (six_rows_sat linear widths (by omega) capacity)
  have charged := pair_charge linear widths
  have count := binary_triple_count widths
  have short := capacity s (Finset.Subset.refl _)
  have names : (alphabet s).card = 6 := by
    by_contra wrong
    have atMost5 : (alphabet s).card ≤ 5 := by omega
    have low : 3 ≤ (triples s).card := by omega
    have high := Nat.choose_le_choose 2 atMost5
    have ten : (5 : Nat).choose 2 = 10 := by decide
    rw [ten] at high
    omega
  have fifteen : (6 : Nat).choose 2 = 15 := by decide
  rw [names,fifteen] at charged
  exact bad (seven_six_names_sat linear widths size names (by omega) (by omega)
    (two_pin_binary_degree shape u v a b s within))

theorem seven_conflict_has_unit {f : CNF Nat} (shape : HornPair.LinearThree f) (bound : f.length ≤ 7)
    (u v : Nat) (a b : Bool) (unsat : ¬ (f.restrictList (twoPins u v a b)).Satisfiable) :
    ∃ l : Literal Nat, [l] ∈ f.restrictList (twoPins u v a b) := by
  by_contra no
  exact unsat (seven_no_unit_sat shape bound u v a b (fun l used => no ⟨l,used⟩))

def hasUnit (p : CNF Nat × Clause Nat) : Bool := (p.1.restrictList p.2).any fun r => r.length == 1

theorem hasUnit_exact (f : CNF Nat) (pins : Clause Nat) : hasUnit (f,pins) = true ↔
    ∃ l : Literal Nat, [l] ∈ f.restrictList pins := by
  simp only [hasUnit,List.any_eq_true,beq_iff_eq,List.length_eq_one_iff]
  constructor
  · rintro ⟨r,used,l,rfl⟩
    exact ⟨l,used⟩
  · rintro ⟨l,inF⟩
    exact ⟨[l],inF,l,rfl⟩

private theorem restrict_mono {f g : CNF Nat} (source : g ⊆ f) (p : Clause Nat) : g.restrictList p ⊆ f.restrictList p := by
  induction p generalizing f g with
  | nil => exact source
  | cons l ls ih =>
    apply ih
    intro r hr
    obtain ⟨s,old,rest⟩ := CNF.mem_restrict.mp hr
    exact CNF.mem_restrict.mpr ⟨s,source old,rest⟩

theorem skip_seven_sources {f g : CNF Nat} (shape : HornPair.LinearThree f) (source : g ⊆ f) (few : g.length ≤ 7)
    (u v : Nat) (a b : Bool) (skip : hasUnit (f,twoPins u v a b) = false) :
    (g.restrictList (twoPins u v a b)).Satisfiable := by
  apply seven_no_unit_sat ⟨fun r hr => shape.1 r (source hr),fun r hr s hs => shape.2 r (source hr) s (source hs)⟩ few
  intro l used
  have present := (hasUnit_exact f _).mpr ⟨l,restrict_mono source _ used⟩
  exact Bool.false_ne_true (skip.symm.trans present)

theorem hasUnit_poly : ComputableInPolyTime hasUnit (encPair encCNF BatchBinary.encRow) encBool := by
  let R := BatchBinary.encRow
  let L := BatchBinary.encLit
  let C := encCNF
  have singleton : ComputableInPolyTime (fun r : Clause Nat => r.length == 1) R encBool :=
    beq (length_list L) (const (encOut := encUnary) 1)
  have anyRow : ComputableInPolyTime (fun f : CNF Nat => f.any fun r => r.length == 1) C encBool :=
    anyWithInput (test := fun (_ : CNF Nat) r => r.length == 1) id' (singleton.comp (snd C R))
  exact anyRow.comp SemanticSupport.FloodClosure.restrictList_poly

end CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams
