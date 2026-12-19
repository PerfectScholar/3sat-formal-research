import ResidualSignedChoiceHallCoverageAnchorDoubleNative
import ResidualHornPairDepthOne
import ResidualPairedUnits

/-! Compare learned refutations to unit propagation, including its linear-core limit. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL
open PropagationRepair (opposite)

set_option maxHeartbeats 1400000

def UniqueRows (f : CNF Nat) : Prop := ∀ r ∈ f,r.Nodup

theorem unique_restrict {f : CNF Nat} (shape : UniqueRows f) (u : Nat) (a : Bool) :
    UniqueRows (f.restrict u a) := by
  intro r used
  obtain ⟨old,prior,_,rfl⟩ := CNF.mem_restrict.mp used
  exact (shape old prior).filter _

theorem collect_in_unit_trail {p : Frame} (shape : UniqueRows p.1) (consistent : [] ∉ p.1.unitPropagate) :
    ∀ l ∈ collect p,l ∈ p.1.unitTrail := by
  have fallsIn (n : Nat) : ∀ l ∈ (fun known => step (p,known))^[n] [],l ∈ p.1.unitTrail := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro l found
      rw [Function.iterate_succ_apply'] at found
      let known := (fun seen => step (p,seen))^[n] []
      have reason : (known.contains l || p.1.any (enables known l)) = true := (List.mem_filter.mp found).2
      rw [Bool.or_eq_true] at reason
      rcases reason with previous | new
      · exact ih _ (List.contains_iff_mem.mp previous)
      · obtain ⟨r,used,enabled⟩ := List.any_eq_true.mp new
        apply PairedUnits.consequence_in_trail consistent used (shape r used)
        intro x hx apart
        have limited := List.all_eq_true.mp (Bool.and_eq_true_iff.mp enabled).2 x hx
        rw [Bool.or_eq_true] at limited
        exact ih _ (List.contains_iff_mem.mp (limited.resolve_left (fun same => apart (beq_iff_eq.mp same))))
  exact fallsIn p.2.length

private theorem opposite_trail_impossible {f : CNF Nat} {l : Literal Nat}
    (one : l ∈ f.unitTrail) (two : opposite l ∈ f.unitTrail) : False := by
  let a := CNF.applyAssignList f.unitTrail (fun _ => false)
  have first : a l.1 = l.2 := CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars f) _ one
  have second : a l.1 = !l.2 := CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars f) _ two
  rw [first] at second
  cases sign : l.2 <;> simp [sign] at second

theorem conflict_implies_scan {p : Frame} (shape : UniqueRows p.1)
    (refuted : conflict (p.1,collect p) = true) : Probe.scan 0 p.1 = true := by
  by_contra missed
  have consistent : [] ∉ p.1.unitPropagate := fun found => missed ((Probe.emptyRow_iff _).mpr found)
  obtain ⟨r,used,cert⟩ := List.any_eq_true.mp refuted
  have off (l : Literal Nat) (inRow : l ∈ r) : opposite l ∈ p.1.unitTrail :=
    collect_in_unit_trail shape consistent _ (List.contains_iff_mem.mp (List.all_eq_true.mp cert l inRow))
  by_cases empty : r = []
  · subst r
    obtain ⟨q,present,sub⟩ := PairedUnits.restrictList_carries used p.1.unitTrail (by simp)
    have isNil : q = [] := List.length_eq_zero_iff.mp (by simpa using sub.length_le)
    rw [← CNF.unitPropagate_eq_restrictList,isNil] at present
    exact consistent present
  · obtain ⟨l,inRow⟩ := List.exists_mem_of_ne_nil _ empty
    have positive := PairedUnits.consequence_in_trail consistent used (shape r used) (l := l)
      (fun x hx _ => off x hx)
    exact opposite_trail_impossible positive (off l inRow)

theorem conflict_false_of_scan_false {p : Frame} (shape : UniqueRows p.1)
    (notRefuted : Probe.scan 0 p.1 = false) : conflict (p.1,collect p) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  have yes := conflict_implies_scan shape bad
  rw [notRefuted] at yes
  contradiction

theorem linear_phase_no_conflict {f : CNF Nat} (shape : HornPair.LinearThree f) (s : SeedPair) :
    (inspect ((f,vocabulary f),s)).2.2 = false := by
  have nodup : UniqueRows f := HornPair.linear_unique shape
  have available : UniqueRows (cofactor (f,s)) :=
    unique_restrict (unique_restrict nodup _ _) _ _
  have quiet : Probe.scan 0 (cofactor (f,s)) = false := HornPair.scans_two_pins_false shape _ _ _ _
  exact conflict_false_of_scan_false available quiet

theorem learned_empty_linear {f : CNF Nat} (shape : HornPair.LinearThree f) : learned f = [] := by
  by_contra nonempty
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨s,_,flag,_⟩ := learned_spec.mp used
  rw [linear_phase_no_conflict shape] at flag
  contradiction

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
