import ResidualLinearTwoPinSharp
import ResidualSemanticSupportFloodClosureNative

/-! Pinning two names on a linear ternary source leaves a satisfiable short subformula. -/
namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support)
open SemanticSupport.SignedSaturation (smallRows)

set_option maxHeartbeats 650000

private theorem binary_supports_sat {f k : CNF Nat} (shape : HornPair.LinearThree f)
    (u v : Nat) (a b : Bool) (sub : k ⊆ f.restrictList (twoPins u v a b))
    (each : ∀ r ∈ k,(support r).card = 2) : k.Satisfiable := by
  apply (sat_toFinset k).mp
  by_contra no
  obtain ⟨s,within,_,deficit⟩ := maximum_deficit_conflict no
  have included : s ⊆ (f.restrictList (twoPins u v a b)).toFinset := fun _ h =>
    List.mem_toFinset.mpr (sub (List.mem_toFinset.mp (within h)))
  have allBinary : binaries s = s := Finset.filter_true_of_mem (fun r hr => each r (List.mem_toFinset.mp (within hr)))
  have capacity := two_pin_capacity shape u v a b s included
  rw [allBinary] at capacity
  omega

theorem short_subset_sat {f k : CNF Nat} (shape : HornPair.LinearThree f)
    (u v : Nat) (a b : Bool) (part : k ⊆ f.restrictList (twoPins u v a b))
    (short : ∀ r ∈ k,r.length ≤ 2) : k.Satisfiable := by
  by_cases hasUnit : ∃ l : Literal Nat,[l] ∈ k
  · obtain ⟨l,unit⟩ := hasUnit
    let rest := k.restrict l.1 l.2
    have survives (r : Clause Nat) (used : r ∈ rest) :
        r ∈ f.restrictList (twoPins u v a b) ∧ (support r).card = 2 := by
      obtain ⟨source,listed,notSat,eq⟩ := CNF.mem_restrict.mp used
      have retained : r ∈ (f.restrictList (twoPins u v a b)).restrict l.1 l.2 :=
        CNF.mem_restrict.mpr ⟨source,part listed,notSat,eq⟩
      have rich := unit_leaves_width_two shape (part unit) retained
      have partSource : r.Sublist source := by rw [← eq]; exact List.filter_sublist
      have widthR : (support r).card ≤ r.length := by
        simpa only [support,List.length_map] using List.toFinset_card_le (r.map Prod.fst)
      have widthSource := short source listed
      have lengthR := partSource.length_le
      have same := partSource.eq_of_length (by omega)
      exact ⟨same.symm ▸ part listed,by omega⟩
    obtain ⟨a,model⟩ := binary_supports_sat shape u v a b (fun r h => (survives r h).1)
      (fun r h => (survives r h).2)
    exact ⟨Function.update a l.1 l.2,by rwa [← CNF.eval_restrict]⟩
  · apply binary_supports_sat shape u v a b part
    intro r used
    have supported := two_pin_nonempty shape (part used)
    have equal := support_length_of_residual shape (part used)
    have upper := short r used
    by_contra wrong
    have one : r.length = 1 := by omega
    obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp one
    exact hasUnit ⟨l,used⟩

def kept (f : CNF Nat) (pins : Clause Nat) : CNF Nat := smallRows (f.restrictList pins)

def check (p : CNF Nat × Clause Nat) : Bool := TwoSAT.solve (kept p.1 p.2)

theorem kept_binary (f : CNF Nat) (pins : Clause Nat) : LocalBinary.Binary (kept f pins) :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

theorem check_exact (f : CNF Nat) (pins : Clause Nat) : check (f,pins) = true ↔ (kept f pins).Satisfiable :=
  (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (kept_binary f pins))

theorem check_false_sound {f : CNF Nat} {pins : Clause Nat} (no : check (f,pins) = false) :
    ¬ (f.restrictList pins).Satisfiable := by
  rintro ⟨a,model⟩
  have narrow : (kept f pins).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r used =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1)
  exact Bool.false_ne_true (no.symm.trans ((check_exact f pins).mpr ⟨a,narrow⟩))

theorem two_pin_check {f : CNF Nat} (shape : HornPair.LinearThree f) (u v : Nat) (a b : Bool) :
    check (f,twoPins u v a b) = true :=
  (check_exact f _).mpr (short_subset_sat shape u v a b (fun _ used => (List.mem_filter.mp used).1) (kept_binary f _))

theorem check_at_most_two {f : CNF Nat} (shape : HornPair.LinearThree f) {pins : Clause Nat}
    (few : pins.length ≤ 2) : check (f,pins) = true := by
  rcases pins with _ | ⟨⟨u,a⟩,_ | ⟨⟨v,b⟩,_ | ⟨w,rest⟩⟩⟩
  · apply (check_exact f []).mpr
    have none : kept f [] = [] :=
      List.filter_eq_nil_iff.mpr (fun r used => by simp [(shape.1 r used).1])
    rw [none]
    exact ⟨fun _ => false,rfl⟩
  · have same : f.restrictList (twoPins u u a a) = f.restrictList [(u,a)] :=
      CNF.restrict_eq_self_of_notMem_vars (CNF.notMem_vars_restrict f u a)
    simpa only [check,kept,same] using two_pin_check shape u u a a
  · exact two_pin_check shape u v a b
  · simp at few

theorem conflict_needs_untouched {f : CNF Nat} (shape : HornPair.LinearThree f)
    {u v : Nat} {a b : Bool} (unsat : ¬ (f.restrictList (twoPins u v a b)).Satisfiable) :
    ∃ r ∈ f, (support r).card = 3 ∧ Disjoint (support r) ({u,v} : Finset Nat) := by
  have shortK : (kept f (twoPins u v a b)).Satisfiable :=
    (check_exact f _).mp (two_pin_check shape u v a b)
  have long : ∃ r ∈ f.restrictList (twoPins u v a b), 2 < r.length := by
    by_contra! allShort
    have eq : kept f (twoPins u v a b) = f.restrictList (twoPins u v a b) :=
      List.filter_eq_self.mpr (fun r hr => decide_eq_true (allShort r hr))
    exact unsat (eq ▸ shortK)
  obtain ⟨c,present,large⟩ := long
  obtain ⟨r,source,eq⟩ := restrict_view present
  have sizeC := support_length_of_residual shape present
  have full := (shape.1 r source).2
  rw [HornPair.pins_pair] at eq
  rw [← sizeC,eq,without_support] at large
  have split := Finset.card_sdiff_add_card_inter (support r) ({u,v} : Finset Nat)
  have zero : (support r ∩ {u,v}).card = 0 := by omega
  exact ⟨r,source,full,Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp zero)⟩

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

theorem kept_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => kept p.1 p.2) (encPair C R) C :=
  LocalBinary.start_poly.fst'.comp SemanticSupport.FloodClosure.restrictList_poly

theorem check_poly : ComputableInPolyTime check (encPair C R) encBool :=
  TwoSAT.computableInPolyTime_solve.comp kept_poly

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame
