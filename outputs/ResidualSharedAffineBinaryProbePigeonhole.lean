import ResidualSharedAffineBinaryProbeWidth
import ResidualUnitCutWidthPigeonhole
import ResidualChainMatchingPigeonhole

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width

open Cslib.Logic.PL
open CNF (PHPExtVar pigeonholeExt mem_pigeonholeExt phpStartClause phpStopClause phpStepClause phpExtHoleClause)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls
  (pigeonhole pigeonhole_width pigeonhole_unsat)
open AffineCertificate (eligible covers gateAt rows)

set_option maxHeartbeats 720000
set_option maxRecDepth 12000

private def missingPattern {m n : Nat} (i : Fin m) (j : Fin n) (b : Bool) : Clause (PHPExtVar m n) :=
  [(.inr (i,j.castSucc),b),(.inl (i,j),false),(.inr (i,j.succ),b)]

private theorem no_original_subclause {m n : Nat} (i : Fin m) (j : Fin n) (b : Bool)
    (noStart : b = true → j.castSucc ≠ 0) (noStop : b = false → j.succ ≠ Fin.last n)
    {c : Clause (PHPExtVar m n)} (used : c ∈ pigeonholeExt m n) :
    ¬ c ⊆ missingPattern i j b := by
  intro sub
  rcases mem_pigeonholeExt.mp used with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,k,rfl⟩ | ⟨p,q,k,distinct,rfl⟩
  · have first := sub (show ((.inr (p,0),true) : Literal (PHPExtVar m n)) ∈ phpStartClause n p by
      exact List.mem_cons_self)
    have shown : ((.inr (p,0),true) : Literal (PHPExtVar m n)) ∈ missingPattern i j b := first
    simp only [missingPattern,List.mem_cons,List.not_mem_nil,or_false] at shown
    rcases shown with left | middle | right
    · have index := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst left))
      exact noStart (congrArg Prod.snd left).symm index.symm
    · exact Sum.inr_ne_inl (congrArg Prod.fst middle)
    · have index := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst right))
      exact Fin.succ_ne_zero _ index.symm
  · have last := sub (show ((.inr (p,Fin.last n),false) : Literal (PHPExtVar m n)) ∈ phpStopClause n p by
      exact List.mem_cons_self)
    have shown : ((.inr (p,Fin.last n),false) : Literal (PHPExtVar m n)) ∈ missingPattern i j b := last
    simp only [missingPattern,List.mem_cons,List.not_mem_nil,or_false] at shown
    rcases shown with left | middle | right
    · have index := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst left))
      exact Fin.castSucc_ne_last _ index.symm
    · exact Sum.inr_ne_inl (congrArg Prod.fst middle)
    · have index := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst right))
      exact noStop (congrArg Prod.snd right).symm index.symm
  · have member : ((.inl (p,k),true) : Literal (PHPExtVar m n)) ∈ missingPattern i j b :=
      sub (by simp [phpStepClause])
    simp [missingPattern] at member
  · have first : ((.inl (p,k),false) : Literal (PHPExtVar m n)) ∈ missingPattern i j b :=
      sub (by simp [phpExtHoleClause])
    have second : ((.inl (q,k),false) : Literal (PHPExtVar m n)) ∈ missingPattern i j b :=
      sub (by simp [phpExtHoleClause])
    simp only [missingPattern,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,reduceCtorEq,
      false_and,or_false,false_or,and_true,Sum.inl.injEq] at first second
    have same : p = q := first.1.trans second.1.symm
    exact (Fin.ne_of_lt distinct) same

private theorem pattern_at_gate {m n : Nat} (i : Fin m) (j : Fin n) (b : Bool) :
    (missingPattern i j b).relabel Encodable.encode ∈
      rows (gateAt ((phpStepClause i j).relabel Encodable.encode)) := by
  cases b <;> simp [missingPattern,phpStepClause,Clause.relabel,gateAt,rows,Prod.map]

private theorem pattern_not_covered {m n : Nat} (i : Fin m) (j : Fin n) (b : Bool)
    (noStart : b = true → j.castSucc ≠ 0) (noStop : b = false → j.succ ≠ Fin.last n) :
    covers (pigeonhole m n) ((missingPattern i j b).relabel Encodable.encode) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro on
  obtain ⟨_,encoded,check⟩ := List.any_eq_true.mp on
  obtain ⟨c,used,rfl⟩ := List.mem_map.mp encoded
  apply no_original_subclause i j b noStart noStop used
  intro l hl
  have copied : (Prod.map Encodable.encode id l) ∈ c.relabel Encodable.encode := List.mem_map_of_mem hl
  have yes := List.all_eq_true.mp check _ copied
  obtain ⟨k,hk,equal⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
  have sign : k.2 = l.2 := congrArg (fun p : Literal Nat => p.2) equal
  have same : k = l := Prod.ext (Encodable.encode_injective (congrArg Prod.fst equal)) sign
  rwa [same] at hk

private theorem step_ineligible {m n : Nat} (many : 2 ≤ n) (i : Fin m) (j : Fin n) :
    eligible (pigeonhole m n) ((phpStepClause i j).relabel Encodable.encode) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro yes
  have coverage := (Bool.and_eq_true_iff.mp yes).2
  by_cases last : j.succ = Fin.last n
  · have noStart : j.castSucc ≠ 0 := by
      intro first
      have zero := congrArg Fin.val first
      have endpoint := congrArg Fin.val last
      simp only [Fin.val_castSucc,Fin.val_zero,Fin.val_succ,Fin.val_last] at zero endpoint
      omega
    have missing := pattern_not_covered i j true (fun _ => noStart) (by simp)
    have found := List.all_eq_true.mp coverage _ (pattern_at_gate i j true)
    rw [missing] at found
    contradiction
  · have missing := pattern_not_covered i j false (by simp) (fun _ => last)
    have found := List.all_eq_true.mp coverage _ (pattern_at_gate i j false)
    rw [missing] at found
    contradiction

theorem pigeonhole_extract_empty {m n : Nat} (many : 2 ≤ n) :
    AffineCertificate.extract (pigeonhole m n) = [] := by
  unfold AffineCertificate.extract
  apply List.map_eq_nil_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro r used
  obtain ⟨c,source,rfl⟩ := List.mem_map.mp used
  rcases mem_pigeonholeExt.mp source with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,k,rfl⟩ | ⟨p,q,k,lt,rfl⟩
  · simp [eligible,Clause.relabel,phpStartClause]
  · simp [eligible,Clause.relabel,phpStopClause]
  · simp [step_ineligible many p k]
  · simp [eligible,Clause.relabel,phpExtHoleClause]

theorem mixed_pigeonhole_undecided {m n : Nat} (crowded : n < m) (wide : 5 < n) :
    AffineFeedback.run (pigeonhole m n) = none :=
  run_undecided_of_no_width_five (pigeonhole_width m n) (pigeonhole_extract_empty (by omega))
    (pigeonhole_unsat crowded) (fun proof => (Nat.not_le.mpr wide) (UnitCutWidth.pigeonhole_holes_le_width proof))

theorem matching_separates_mixed {m n : Nat} (crowded : n < m) (wide : 5 < n) :
    AffineFeedback.run (pigeonhole m n) = none ∧ ChainMatching.reject (pigeonhole m n) = true :=
  ⟨mixed_pigeonhole_undecided crowded wide,
    ChainMatching.extended_pigeonhole_rejects ⟨Encodable.encode,Encodable.encode_injective⟩ crowded⟩

theorem seven_pigeons_six_holes_mixed_undecided :
    ¬ (pigeonhole 7 6).Satisfiable ∧ AffineFeedback.run (pigeonhole 7 6) = none :=
  ⟨pigeonhole_unsat (by decide),mixed_pigeonhole_undecided (by decide) (by decide)⟩

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Width
