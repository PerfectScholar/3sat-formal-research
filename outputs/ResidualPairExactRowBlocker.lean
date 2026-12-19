import ResidualPairRowSummary
import ResidualPairCoveredEraseNative

/-! Extract one non-tautological clause of the four-phase disjunction without storing the expansion. -/
namespace CanonicalResidual.PairExactRow

open Cslib.Logic.PL
open SignedPropagationSubstitution (tautology)
open PairProjection (Input phase localProjection)

abbrev Banks := List (CNF Nat)
abbrev Search := Banks × Clause Nat

def covered (n : Nat) (q : Search) : Bool :=
  PairCoveredErase.scan n ([],q.1,q.2)

theorem covered_iff (n : Nat) (q : Search) : covered n q = true ↔
    ∀ r ∈ JointPhaseCover.disjunction n q.1, tautology (q.2 ++ r) = true := by
  rw [covered,PairCoveredErase.scan_eq,List.all_eq_true]
  simp [CoveredPivot.pair_exact,SilentPivot.taut_iff]

def descend : Nat → Search → Clause Nat
  | 0, q => q.2
  | n+1, (banks,acc) =>
    ((banks.headD [[]]).find? (fun r => !covered n (banks.tail,acc ++ r))).elim acc
      (fun r => descend n (banks.tail,acc ++ r))

theorem descend_has_row (n : Nat) (q : Search) (open_ : covered n q = false) :
    ∃ r ∈ JointPhaseCover.disjunction n q.1, descend n q = q.2 ++ r ∧ tautology (q.2 ++ r) = false := by
  induction n generalizing q with
  | zero =>
    refine ⟨[],by simp [JointPhaseCover.disjunction],by simp [descend],?_⟩
    cases h : tautology q.2
    · simpa using h
    · exact False.elim (Bool.false_ne_true (open_.symm.trans ((covered_iff 0 q).mpr (by
        simpa [JointPhaseCover.disjunction] using h))))
  | succ n ih =>
    obtain ⟨banks,acc⟩ := q
    let test (r : Clause Nat) := !covered n (banks.tail,acc ++ r)
    cases found : (banks.headD [[]]).find? test with
    | none =>
      have yes (r : Clause Nat) (used : r ∈ banks.headD [[]]) : covered n (banks.tail,acc ++ r) = true := by
        have missed := List.find?_eq_none.mp found r used
        simpa [test] using missed
      have whole : covered (n+1) (banks,acc) = true := by
        apply (covered_iff _ _).mpr
        simp only [JointPhaseCover.disjunction,CrossingProjection.resolve]
        intro r hr
        obtain ⟨left,hl,joined⟩ := List.mem_flatMap.mp hr
        obtain ⟨right,hRight,rfl⟩ := List.mem_map.mp joined
        simpa only [List.append_assoc] using (covered_iff _ _).mp (yes left hl) right hRight
      exact False.elim (Bool.false_ne_true (open_.symm.trans whole))
    | some left =>
      have used := List.mem_of_find?_eq_some found
      have openLeft : covered n (banks.tail,acc ++ left) = false := by
        simpa [test] using List.find?_some found
      obtain ⟨right,hr,same,notTaut⟩ := ih (banks.tail,acc ++ left) openLeft
      refine ⟨left++right,List.mem_flatMap.mpr ⟨left,used,List.mem_map.mpr ⟨right,hr,rfl⟩⟩,?_,?_⟩
      · simpa only [descend,show (banks.headD [[]]).find? (fun r => !covered n (banks.tail,acc ++ r)) =
          some left from found,Option.elim_some,List.append_assoc] using same
      · simpa only [List.append_assoc] using notTaut

def blocker (p : Input) : Option (Clause Nat) :=
  let q := (JointPivot.pool p,[])
  if covered 4 q then none else some (descend 4 q)

theorem distributed_eval (p : Input) (a : Nat → Bool) :
    (JointPhaseCover.disjunction 4 (JointPivot.pool p)).eval a = true ↔ (localProjection p).eval a = true :=
  (JointPhaseCover.disjunction_eval 4 _ (by rfl) a).trans (JointPivot.pool_eval p a)

theorem blocker_none {p : Input} (none : blocker p = .none) :
    ∀ a, (localProjection p).eval a = true := by
  have yes : covered 4 (JointPivot.pool p,[]) = true := by
    cases h : covered 4 (JointPivot.pool p,[]) <;> simp [blocker,h] at none ⊢
  intro a
  apply (distributed_eval p a).mp
  exact (CNF.eval_eq_true_iff ..).mpr (fun r used =>
    (SilentPivot.tautology_iff_eval r).mp (by simpa using (covered_iff _ _).mp yes r used) a)

theorem blocker_some {p : Input} {s : Clause Nat} (found : blocker p = some s) :
    s ∈ JointPhaseCover.disjunction 4 (JointPivot.pool p) ∧ tautology s = false := by
  cases h : covered 4 (JointPivot.pool p,[])
  · have same : descend 4 (JointPivot.pool p,[]) = s := by simpa [blocker,h] using found
    obtain ⟨r,used,eq,open_⟩ := descend_has_row 4 (JointPivot.pool p,[]) h
    have sEq : s = r := by simpa using same.symm.trans eq
    exact sEq.symm ▸ ⟨used,by simpa using open_⟩
  · simp [blocker,h] at found

theorem blocker_width {p : Input} {s : Clause Nat} (found : blocker p = some s)
    (width : ∀ r ∈ p.1, r.length ≤ 3) : s.length ≤ 8 := by
  have used := (blocker_some found).1
  simp only [JointPhaseCover.disjunction,JointPivot.pool,CrossingProjection.resolve,List.headD_cons,
    List.tail_cons,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at used
  obtain ⟨c₀,h₀,_,⟨c₁,h₁,_,⟨c₂,h₂,_,⟨c₃,h₃,_,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := used
  have a₀ := PairProjection.local_phase_binary p false false width _ h₀
  have a₁ := PairProjection.local_phase_binary p false true width _ h₁
  have a₂ := PairProjection.local_phase_binary p true false width _ h₂
  have a₃ := PairProjection.local_phase_binary p true true width _ h₃
  simp only [List.length_append,List.length_nil]
  omega

end CanonicalResidual.PairExactRow
