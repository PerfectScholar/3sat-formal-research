import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairHybridCutNormalizationNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairUnitGridBipartite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair.Hybrid

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime RowAggregation

set_option maxHeartbeats 2300000

def CanonicalRows (q : Network) : Prop :=
  (q.1.map Prod.fst).Nodup ∧ (q.2.map Prod.fst).Nodup ∧
  (∀ d ∈ q.1, 0 < d.2) ∧ (∀ w ∈ q.2, w.1.1 < w.1.2 ∧ 0 < w.2)

theorem compact_canonical (q : Network) : CanonicalRows (compact q) := by
  refine ⟨(compact_keys q).1,(compact_keys q).2,?_,?_⟩
  · intro d hd
    exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hd).2)
  · intro w hw
    exact ⟨compact_no_loops q w hw,Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hw).2)⟩

private theorem next_canonical {q out : Network} (hit : next q = some out) : CanonicalRows out := by
  cases h : firstBond q with
  | none =>
    cases v : ZeroDemand.nextCenter q with
    | none => simp [next,h,v] at hit
    | some x =>
      rw [next,h,v] at hit
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact compact_canonical _
  | some p =>
    rw [next,h] at hit
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact compact_canonical _

theorem normalize_canonical (q : Network) : CanonicalRows (normalize q) := by
  have all (i : Nat) : CanonicalRows (advance^[i] (compact q)) := by
    induction i with
    | zero => exact compact_canonical q
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change CanonicalRows ((next (advance^[i] (compact q))).getD (advance^[i] (compact q)))
      cases h : next (advance^[i] (compact q)) with
      | none => exact ih
      | some out => exact next_canonical h
  exact all _

theorem fixed_zero_high_degree {q : Network} (canonical : CanonicalRows q) (fixed : Fixed q)
    {v : Nat} (seen : v ∈ names q) (zero : ∀ d ∈ q.1, d.1 ≠ v) :
    3 < (ZeroDemand.centerRows v q).length := by
  by_contra off
  have away : ∀ d ∈ ZeroDemand.centerRows v q, d.1 ≠ v := by
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have proper := (canonical.2.2.2 w (List.mem_of_mem_filter hw)).1
    have touch := (List.mem_filter.mp hw).2
    have one : w.1.1 = v ∨ w.1.2 = v := by simpa [ZeroDemand.touches] using touch
    rcases one with left | right
    · simp [ZeroDemand.neighbor,left]
      omega
    · have first : w.1.1 ≠ v := by omega
      simp [ZeroDemand.neighbor,first]
  have eligible : ZeroDemand.eligible v q = true :=
    (ZeroDemand.eligible_exact v q).mpr ⟨zero,by omega,away⟩
  have noStep := (fixed_exact q).mp fixed |>.2 v seen
  have missing : ZeroDemand.eliminate v q = none := by
    simpa only [ZeroDemand.eliminateClean,Option.map_eq_none_iff] using noStep
  have no : ZeroDemand.eligible v q = false := ZeroDemand.eliminate_no_rows.mp missing
  simp [eligible] at no

theorem fixed_no_dominant {q : Network} (fixed : Fixed q) {a b : Nat} (ha : a ∈ names q) (hb : b ∈ names q)
    (different : a ≠ b) :
    DominantCut.bond a b q.2 < DominantCut.loadAt a q.1+DominantCut.expense a b q.2 := by
  have off := (fixed_exact q).mp fixed |>.1 a ha b hb
  by_contra h
  have on := (DominantCut.gate_exact q a b).mpr ⟨ha,hb,different,by omega⟩
  simp [off] at on

def Residual (q : Network) : Prop :=
  CanonicalRows q ∧
    (∀ v ∈ names q, (∀ d ∈ q.1, d.1 ≠ v) → 3 < (ZeroDemand.centerRows v q).length) ∧
    (∀ a ∈ names q, ∀ b ∈ names q, a ≠ b →
      DominantCut.bond a b q.2 < DominantCut.loadAt a q.1+DominantCut.expense a b q.2)

theorem normalize_residual (q : Network) : Residual (normalize q) :=
  ⟨normalize_canonical q,fun _ hv hz => fixed_zero_high_degree (normalize_canonical q) (normalize_fixed q) hv hz,
    fun _ ha _ hb distinct => fixed_no_dominant (normalize_fixed q) ha hb distinct⟩

def hardResidual (x : CliqueInstance) : Network := normalize (UnitGrid.bipartiteGlobal x)

def ResidualViolation : Set Network := {q | Residual q ∧ ∃ s : Nat → Bool, violates q s}

def ResidualSafe : Set Network := {q | Residual q ∧ CutPays q.1 q.2}

theorem hard_residual_poly : ComputableInPolyTime hardResidual encCliqueInstance encNetwork :=
  normalize_poly.comp UnitGrid.bipartite_global_poly

theorem hard_residual_exact (x : CliqueInstance) : x ∈ Clique ↔ ∃ s : Nat → Bool, violates (hardResidual x) s :=
  (UnitGrid.bipartite_global_exact x).trans (normalize_exact _)

theorem residual_violation_hard : NPHard encNetwork ResidualViolation :=
  Clique_npHard.trans ⟨hardResidual,hard_residual_poly,fun x => by
    change x ∈ Clique ↔ Residual (hardResidual x) ∧ _
    rw [hard_residual_exact]
    exact (and_iff_right (normalize_residual _)).symm⟩

theorem residual_safe_hard : coNPHard encNetwork ResidualSafe := by
  apply Clique_npHard.compl.trans
  refine ⟨hardResidual,hard_residual_poly,fun x => ?_⟩
  change x ∉ Clique ↔ Residual (hardResidual x) ∧ CutPays (hardResidual x).1 (hardResidual x).2
  rw [hard_residual_exact]
  have valid : Residual (hardResidual x) := normalize_residual _
  simp only [not_exists,violates,not_lt,CutPays,valid,true_and]

theorem P_eq_NP_if_residual_cut_poly (solve : Network → Bool)
    (cost : ComputableInPolyTime solve encNetwork encBool)
    (exactly : ∀ q, Residual q → (solve q = true ↔ ∃ s : Nat → Bool, violates q s))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply Clique_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ hardResidual,cost.comp hard_residual_poly,fun x =>
    (hard_residual_exact x).trans (exactly _ (normalize_residual _)).symm⟩

#print axioms normalize_canonical
#print axioms fixed_zero_high_degree
#print axioms fixed_no_dominant
#print axioms residual_violation_hard
#print axioms residual_safe_hard
#print axioms P_eq_NP_if_residual_cut_poly

end Hybrid
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
