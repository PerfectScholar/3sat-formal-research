import ResidualCoveredPairClosureNative

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPairClosure.Controls

open Cslib.Logic.PL Cslib.Complexity
open TwoNameComponentQuotient (Names)
open BinaryComponentInterface (majority binary_cnf_majority)

set_option maxHeartbeats 7800000
set_option maxRecDepth 23000

def xorRows (a b c : Nat) : CNF Nat :=
  [[(a,true),(b,true),(c,false)],[(a,true),(b,false),(c,true)],
   [(a,false),(b,true),(c,true)],[(a,false),(b,false),(c,false)]]

def link (u v : Nat) : CNF Nat := [[(u,false),(v,true)],[(u,true),(v,false)]]

def other (shared : Bool) : Nat := if shared then 0 else 3

def source (shared : Bool) : CNF Nat :=
  xorRows 0 1 10 ++ xorRows (other shared) 2 11 ++ link 10 11

def ends : Ends := (10,11)

def exampleCut : Names := pinnedExcept (source true) ends

private theorem xor_eval (u v w : Nat) (a : Nat → Bool) :
    (xorRows u v w).eval a = true ↔ Bool.xor (a u) (a v) = a w := by
  cases hu : a u <;> cases hv : a v <;> cases hw : a w <;>
    simp [xorRows,CNF.eval,Clause.eval,Literal.eval,hu,hv,hw,Bool.xor]

private theorem link_eval (u v : Nat) (a : Nat → Bool) :
    (link u v).eval a = true ↔ a u = a v := by
  cases hu : a u <;> cases hv : a v <;>
    simp [link,CNF.eval,Clause.eval,Literal.eval,hu,hv]

private theorem source_eval (shared : Bool) (a : Nat → Bool) :
    (source shared).eval a = true ↔
      Bool.xor (a 0) (a 1) = a 10 ∧ Bool.xor (a (other shared)) (a 2) = a 11 ∧ a 10 = a 11 := by
  simp only [source,CNF.eval_append,Bool.and_eq_true,xor_eval,link_eval]
  tauto

theorem pair_relation (shared : Bool) (a : Nat → Bool) :
    CoveredPairProjection.Projected (source shared,ends) a ↔
      Bool.xor (a 0) (a 1) = Bool.xor (a (other shared)) (a 2) := by
  have off1 : other shared ≠ 10 := by cases shared <;> decide
  have off2 : other shared ≠ 11 := by cases shared <;> decide
  constructor
  · rintro ⟨w,agree,model⟩
    obtain ⟨left,right,eq⟩ := (source_eval shared w).mp model
    have a0 := agree 0 (by simp [ends]) (by simp [ends])
    have a1 := agree 1 (by simp [ends]) (by simp [ends])
    have a2 := agree 2 (by simp [ends]) (by simp [ends])
    have a3 := agree (other shared) off1 off2
    rw [← a0,← a1,← a2,← a3,left,right,eq]
  · intro same
    let w (v : Nat) : Bool := if v = 10 ∨ v = 11 then Bool.xor (a 0) (a 1) else a v
    refine ⟨w,fun v left right => ?_,(source_eval shared w).mpr ?_⟩
    · simp [w,ends] at left right ⊢
      simp [left,right]
    · simpa [w,off1,off2] using same.symm

theorem shared_cancels (a : Nat → Bool) :
    CoveredPairProjection.Projected (source true,ends) a ↔ a 1 = a 2 := by
  rw [pair_relation]
  cases h : a 0 <;> simp [other,h,Bool.xor]

private theorem outside_empty (shared : Bool) :
    PairProjection.outsideRows (source shared,ends) = [] := by cases shared <;> decide +kernel

theorem shared_pair_admits : ∃ g, CoveredPairProjection.probe (source true,ends) = some g ∧
    ∀ r ∈ g,r.length ≤ 2 := by
  have wide : ∀ r ∈ source true,r.length ≤ 3 := by simp [source,xorRows,link]
  have thin : ∀ r ∈ link 1 2,r.length ≤ 2 := by simp [link]
  have exact_ (a : Nat → Bool) : (link 1 2).eval a = true ↔
      (CoveredPairProjection.frame (source true,ends)).eval a = true ∧
        (PairProjection.localProjection (source true,ends)).eval a = true := by
    simp only [CoveredPairProjection.frame,outside_empty,List.filter_nil,CNF.eval_nil,true_and]
    have raw : PairProjection.project (source true,ends) =
        PairProjection.localProjection (source true,ends) := by simp [PairProjection.project,outside_empty]
    rw [← raw,PairProjection.project_exact]
    exact (link_eval 1 2 a).trans (shared_cancels a).symm
  have ok := (CoveredPairProjection.semantic_complete wide).mpr ⟨link 1 2,thin,exact_⟩
  have outside : ∀ r ∈ PairProjection.outsideRows (source true,ends),r.length ≤ 2 := by simp [outside_empty]
  cases h : CoveredPairProjection.fast (source true,ends) with
  | some g =>
    have hit : CoveredPairProjection.probe (source true,ends) = some g := by simp [CoveredPairProjection.probe,h]
    exact ⟨g,hit,CoveredPairProjection.binary_output hit outside⟩
  | none =>
    cases k : CoveredPairProjection.semantic (source true,ends) with
    | none => simp [k] at ok
    | some g =>
      have hit : CoveredPairProjection.probe (source true,ends) = some g := by simp [CoveredPairProjection.probe,h,k]
      exact ⟨g,hit,CoveredPairProjection.binary_output hit outside⟩

private def zero : Nat → Bool := fun _ => false
private def marks (u v : Nat) (w : Nat) : Bool := w == u || w == v

private def SingleRel (v : Nat) (a : Nat → Bool) : Prop :=
  (ContextualBinaryPivot.frame (source true,v)).eval a = true ∧
    ∃ b : Bool,(BoundedPivot.phase (source true,v) b).eval a = true

private theorem rejects_single {v : Nat} {a b c : Nat → Bool}
    (fast : CoveredPhaseInterface.fast (source true,v) = none)
    (ha : SingleRel v a) (hb : SingleRel v b) (hc : SingleRel v c)
    (no : ¬ SingleRel v (majority a b c)) :
    CoveredPhaseInterface.probe (source true,v) = none := by
  cases h : ContextualBinaryPivot.summary (source true,v) with
  | none => simp [CoveredPhaseInterface.probe,fast,CoveredPhaseInterface.semantic,BinaryCoverProfile.summary_eq,h]
  | some g =>
    have exact_ (x : Nat → Bool) : g.eval x = true ↔ SingleRel v x :=
      (JointPhaseHull.checked_exact h x).trans (ContextualBinaryPivot.phases_eval _ x)
    have majorityModel := binary_cnf_majority (ContextualBinaryPivot.summary_shape h)
      ((exact_ _).mpr ha) ((exact_ _).mpr hb) ((exact_ _).mpr hc)
    exact (no ((exact_ _).mp majorityModel)).elim

theorem both_singles_stall :
    CoveredPhaseInterface.probe (source true,10) = none ∧
    CoveredPhaseInterface.probe (source true,11) = none := by
  constructor
  · apply rejects_single (a := zero) (b := marks 0 1) (c := marks 0 11)
    · decide +kernel
    all_goals unfold SingleRel; rw [Bool.exists_bool]; decide +kernel
  · apply rejects_single (a := zero) (b := marks 0 2) (c := marks 0 10)
    · decide +kernel
    all_goals unfold SingleRel; rw [Bool.exists_bool]; decide +kernel

theorem no_cancellation_declines : CoveredPairProjection.probe (source false,ends) = none := by
  cases hit : CoveredPairProjection.probe (source false,ends) with
  | none => rfl
  | some g =>
    have narrow := CoveredPairProjection.binary_output hit (by simp [outside_empty])
    have exact_ := (CoveredPairProjection.probe_exact hit).1
    have extend (a : Nat → Bool) := (exact_ a).trans (pair_relation false a)
    have a := (extend zero).mpr (by decide +kernel)
    have b := (extend (marks 0 1)).mpr (by decide +kernel)
    have c := (extend (marks 0 2)).mpr (by decide +kernel)
    have model := (extend _).mp (binary_cnf_majority narrow a b c)
    have no : ¬ (Bool.xor ((majority zero (marks 0 1) (marks 0 2)) 0)
      ((majority zero (marks 0 1) (marks 0 2)) 1) =
      Bool.xor ((majority zero (marks 0 1) (marks 0 2)) (other false))
      ((majority zero (marks 0 1) (marks 0 2)) 2)) := by decide +kernel
    exact (no model).elim

private theorem scope_eq : exampleCut = [0,1,2] := by decide +kernel
private theorem vars_eq : (source true).distinctVars = [0,1,10,2,11] := by decide +kernel

private theorem old_pick : CoveredPhaseInterface.pick (source true,exampleCut) = none := by
  simp [CoveredPhaseInterface.pick,vars_eq,scope_eq,CoveredPhaseInterface.offer,
    both_singles_stall.1,both_singles_stall.2]

private theorem only_ends {v : Nat} (live : v ∈ (source true).vars) (off : v ∉ exampleCut) :
    v = 10 ∨ v = 11 := by
  have inList := CNF.mem_distinctVars.mpr live
  rw [vars_eq] at inList
  rw [scope_eq] at off
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inList off
  tauto

theorem shared_zero_table :
    ∃ g, prepare 0 (source true,exampleCut) = some g := by
  obtain ⟨g,hg,thin⟩ := shared_pair_admits
  have used : ends ∈ pairs (source true) := by decide +kernel
  have chosen := pick_of_unique (q := (source true,exampleCut)) used
    (by decide +kernel) (by decide +kernel) (by
      intro t ht left right
      obtain ⟨v,w⟩ := t
      obtain ⟨hv,hw,order⟩ := pairs_mem.mp ht
      rcases only_ends hv left with rfl | rfl <;> rcases only_ends hw right with rfl | rfl
      all_goals first | rfl | exact (False.elim (by omega))) hg
  have simple : (source true).Nodup := by decide +kernel
  have firstBinary : ∀ r ∈ step exampleCut (source true).dedup,r.length ≤ 2 := by
    rw [List.dedup_eq_self.mpr simple,step,old_pick,chosen,Option.elim_none,Option.elim_some]
    exact fun r hr => thin r (List.mem_dedup.mp hr)
  have finalBinary := binary_after_first (q := (source true,exampleCut)) (by decide +kernel) firstBinary
  have gate : CoveredPhaseInterface.narrow (close (source true,exampleCut)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (finalBinary r hr))
  exact ⟨close (source true,exampleCut),by simp [prepare,CoveredPhaseInterface.finish,gate]⟩

theorem old_cut_declines : CoveredPhaseInterface.prepare 0 (source true,exampleCut) = none := by
  have simple : (source true).Nodup := by decide +kernel
  have fixed : CoveredPhaseInterface.step exampleCut (source true) = source true := by
    simp [CoveredPhaseInterface.step,old_pick,List.dedup_eq_self.mpr simple]
  have oldClose : CoveredPhaseInterface.close (source true,exampleCut) = source true := by
    rw [CoveredPhaseInterface.close,List.dedup_eq_self.mpr simple,Function.iterate_fixed fixed]
  have wide : CoveredPhaseInterface.narrow (source true) = false := by decide +kernel
  have declined : PrivatePivotBinaryInterface.prepare 0 (source true,exampleCut) = none := by decide +kernel
  simp [CoveredPhaseInterface.prepare,CoveredPhaseInterface.finish,oldClose,wide,declined]

theorem shared_solved : solveWith 0 (source true) = some true := by
  obtain ⟨g,hg⟩ := shared_zero_table
  have seen : exampleCut ∈ candidates (source true) := pins_except_mem (p := ends) (by decide +kernel)
  have yes : (source true).Satisfiable := ⟨zero,by decide +kernel⟩
  have hit := solve_with_admits seen hg
  rw [(prepare_exact hg).mpr yes] at hit
  exact hit

def repeated : CNF Nat :=
  [[(10,true),(11,true),(0,true)],[(10,true),(11,false),(0,true)],
   [(10,false),(11,true),(0,true)],[(10,false),(11,false),(0,true)]]

theorem repeated_arms_share :
    (JointPivot.pool (repeated,ends)).length = 4 ∧
      (CoveredPairProjection.arms (repeated,ends)).length = 1 ∧
      CoveredPairProjection.fast (repeated,ends) = some [[(0,true)]] := by decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPairClosure.Controls
