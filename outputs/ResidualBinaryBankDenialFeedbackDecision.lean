import ResidualBinaryBankDenialFeedback

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

def banks (entries : List Entry) (p : Input) : Banks := TernaryTriples.withFrame (learned entries p.2) p

abbrev ownBanks (p : Input) := banks (cache p.1) p

theorem ownBanks_size (p : Input) : (ownBanks p).length ≤ 4 := by
  simp [ownBanks,banks,TernaryTriples.withFrame,JointPivot.pool]

theorem ownBanks_width {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3) :
    ∀ g ∈ ownBanks p,∀ r ∈ g,r.length ≤ 2 := by
  intro g used r row
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
  exact (List.mem_append.mp row).elim (learned_width p r) (localBank_width wide hb r)

theorem ownBanks_refines (p : Input) (a : Nat → Bool) :
    Models (ownBanks p) a ↔ Models (ScopedDenial.ownBanks p) a ∧ (learned (cache p.1) p.2).eval a = true := by
  rw [ownBanks,banks,TernaryTriples.withFrame_model,ScopedDenial.ownBanks,ScopedDenial.banks,
    TernaryTriples.withFrame_model]
  exact ⟨fun ⟨new,localModel⟩ => ⟨⟨(CNF.eval_eq_true_iff ..).mpr fun q h =>
    (CNF.eval_eq_true_iff ..).mp new q (learned_covers h),localModel⟩,new⟩,
    fun ⟨⟨_,localModel⟩,new⟩ => ⟨new,localModel⟩⟩

theorem recognition_extends {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (old : exactCheck (ScopedDenial.ownBanks p) = true) : exactCheck (ownBanks p) = true := by
  have closed := (exactCheck_iff_majority (ScopedDenial.ownBanks_size p) (ScopedDenial.ownBanks_width wide)).mp old
  apply (exactCheck_iff_majority (ownBanks_size p) (ownBanks_width wide)).mpr
  intro a b c ha hb hc
  obtain ⟨oldA,fa⟩ := (ownBanks_refines p a).mp ha
  obtain ⟨oldB,fb⟩ := (ownBanks_refines p b).mp hb
  obtain ⟨oldC,fc⟩ := (ownBanks_refines p c).mp hc
  exact (ownBanks_refines p _).mpr ⟨closed a b c oldA oldB oldC,
    BinaryCoreSummary.widthTwo_majority _ (learned_width p) a b c fa fb fc⟩

def projectWith (entries : List Entry) (p : Input) : Option (CNF Nat) :=
  (summary (banks entries p)).map (finish p)

def decideWith (entries : List Entry) (p : Input) : Option Bool :=
  (projectWith entries p).bind TwoTerminal.finishBinary

theorem projection_exact {p : Input} {out : CNF Nat}
    (wide : ∀ r ∈ p.1,r.length ≤ 3) (hit : projectWith (cache p.1) p = some out) (a : Nat → Bool) :
    out.eval a = true ↔ (PairProjection.project p).eval a = true := by
  obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨thin,meaning,_⟩ := summary_exact (ownBanks_size p) (ownBanks_width wide) chosen
  rw [finish_exact thin a,meaning a,ownBanks,banks,TernaryTriples.withFrame_model,PairProjection.project,
    CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨⟨_,localModel⟩,outer⟩ => ⟨outer,localModel⟩,
    fun ⟨outer,localModel⟩ => ⟨⟨learned_sound outer,localModel⟩,outer⟩⟩

theorem project_sat {p : Input} {out : CNF Nat} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : projectWith (cache p.1) p = some out) : out.Satisfiable ↔ p.1.Satisfiable :=
  (exists_congr (projection_exact wide hit)).trans (PairProjection.project_sat p)

theorem decideWith_sound {p : Input} {b : Bool} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    (hit : decideWith (cache p.1) p = some b) : b = true ↔ p.1.Satisfiable := by
  obtain ⟨out,projected,chosen⟩ := Option.bind_eq_some_iff.mp hit
  exact (TwoTerminal.finishBinary_sound chosen).trans (project_sat wide projected)

theorem no_decision_of_unsat_with_bank_model {p : Input} (shape : p.1.IsExactThreeDistinct)
    (unsat : ¬p.1.Satisfiable) (witness : ∃ a, Models (ownBanks p) a) :
    decideWith (cache p.1) p = none := by
  cases answer : decideWith (cache p.1) p with
  | none => rfl
  | some b =>
    have wide : ∀ r ∈ p.1,r.length ≤ 3 := fun r hr => (shape r hr).1.le
    obtain ⟨out,projected,terminal⟩ := Option.bind_eq_some_iff.mp answer
    have preserve := project_sat wide projected
    obtain ⟨g,chosen,rfl⟩ := Option.map_eq_some_iff.mp projected
    have binary := (TernaryPairs.finishBinary_available (finish p g)).mp (by rw [terminal]; rfl)
    have empty : kept p g = [] := by
      by_contra keepSome
      obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ keepSome
      have old : r ∈ p.1 := (List.mem_filter.mp (List.mem_filter.mp used).1).1
      have limit := binary r (List.mem_dedup.mpr (List.mem_append_right _ used))
      have length := (shape r old).1
      omega
    obtain ⟨a,model⟩ := witness
    have yes := (summary_exact (ownBanks_size p) (ownBanks_width wide) chosen).2.1 a |>.mpr model
    apply (unsat (preserve.mp ⟨a,?_⟩)).elim
    unfold finish
    rw [empty,List.append_nil]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (List.mem_dedup.mp hr)

def scan (f : CNF Nat) (entries : List Entry) : Option Bool :=
  (PairUniversalErase.pairs f).findSome? fun ends => decideWith entries (f,ends)

theorem scan_sound {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {b : Bool}
    (hit : scan f (cache f) = some b) : b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,answer,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact decideWith_sound wide answer

theorem scan_covers {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) {ends : Nat × Nat} {b : Bool}
    (used : ends ∈ PairUniversalErase.pairs f) (hit : decideWith (cache f) (f,ends) = some b) :
    scan f (cache f) = some b := by
  cases answer : scan f (cache f) with
  | none =>
    unfold scan at answer
    have fails := List.findSome?_eq_none_iff.mp answer ends used
    rw [hit] at fails
    contradiction
  | some c =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((scan_sound wide answer).trans (decideWith_sound wide hit).symm))

def probe (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then scan f (cache f) else none

def solve (f : CNF Nat) : Option Bool :=
  (ScopedDenial.solve f).orElse fun _ => probe f

theorem probe_sound {f : CNF Nat} {b : Bool} (hit : probe f = some b) : b = true ↔ f.Satisfiable := by
  unfold probe at hit
  split at hit
  · next yes => exact scan_sound (fun r hr => ((EUThreeSAT.syntaxCheck_iff _).mp yes r hr).1.le) hit
  · contradiction

theorem solve_sound {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases prior : ScopedDenial.solve f with
  | none => exact probe_sound (by simpa [solve,prior] using hit)
  | some _ => exact ScopedDenial.solve_sound (by simpa [solve,prior] using hit)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : ScopedDenial.solve f = some b) : solve f = some b := by
  simp [solve,old]

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback
