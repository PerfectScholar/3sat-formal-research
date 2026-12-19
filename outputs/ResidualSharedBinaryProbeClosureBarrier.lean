import ResidualSharedBinaryProbeClosure
import ResidualBinaryBankDenialFeedbackBarrier
import ResidualBinaryBankScopedAffineControls

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Barrier

open Cslib.Logic.PL Cslib.Complexity
open GuardedPrivateEnvelope (assume assume_width pins_exact)
open GuardImplicationTable (build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 850000
set_option maxRecDepth 23000

def Touches (c r : Clause Nat) : Prop := ∃ l ∈ r, ∃ k ∈ c, l.1 = k.1

def ModelsTouched (f : CNF Nat) (c : Clause Nat) : Prop :=
  ∃ a : Nat → Bool, c.eval a = false ∧ ∀ r ∈ f, Touches c r → r.eval a = true

def LocalExtension (f : CNF Nat) : Prop :=
  ∀ c ∈ pool f, (∃ a : Nat → Bool, c.eval a = false) → ModelsTouched f c

def Universal (g : CNF Nat) : Prop := ∀ a : Nat → Bool, g.eval a = true

private theorem assume_exact {g : CNF Nat} (all : Universal g) (c : Clause Nat) (a : Nat → Bool) :
    (assume g c).eval a = true ↔ c.eval a = false := by
  constructor
  · intro on
    have units : (AffineCertificate.assumptions c).eval a = true :=
      (Bool.and_eq_true_iff.mp (show ((AffineCertificate.assumptions c).eval a && g.eval a) = true by
        simpa only [assume,CNF.eval_append] using on)).1
    apply (Clause.eval_eq_false_iff ..).mpr
    intro l used
    have present : [(l.1,!l.2)] ∈ AffineCertificate.assumptions c := List.mem_map_of_mem used
    obtain ⟨k,hk,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp units _ present)
    obtain rfl : k = (l.1,!l.2) := by simpa using hk
    exact truth
  · intro off
    simp [assume,CNF.eval_append,AffineCertificate.assumptions_false off,all a]

private theorem short_of_missing {r s : Clause Nat} (size : r.length = 3) (sub : s.Sublist r)
    {l : Literal Nat} (used : l ∈ r) (missing : l ∉ s) : s.length ≤ 2 := by
  have strict : s.length < r.length :=
    Nat.lt_of_le_of_ne sub.length_le fun same => missing (by rwa [sub.eq_of_length same])
  omega

private theorem trim_of_disjoint {g : CNF Nat} (thin : Thin g) (all : Universal g)
    {c r : Clause Nat} {a : Nat → Bool} (off : c.eval a = false)
    (shape : r.IsExactThreeDistinct) (away : ¬ Touches c r) : trim (build (assume g c)) r = r := by
  have kept (l : Literal Nat) (used : l ∈ r) :
      ProjectedPins.Shared.check (build (assume g c)) [l] = true := by
    let b := Function.update a l.1 l.2
    have stable : c.eval b = false := (Clause.eval_congr (fun k hk =>
      Function.update_of_ne (fun same => away ⟨l,used,k,hk,same.symm⟩) _ _)).trans off
    exact (pins_exact (assume_width thin c) [l]).mpr
      ⟨b,(assume_exact all c b).mpr stable,by simp [b]⟩
  rw [trim,List.filter_eq_self.mpr kept,List.dedup_eq_self.mpr (shape.2.of_map Prod.fst)]

theorem prepared_sat_iff_touched {f g : CNF Nat} {c : Clause Nat}
    (shape : f.IsExactThreeDistinct) (thin : Thin g) (all : Universal g) :
    (prepared f g c).Satisfiable ↔ ModelsTouched f c := by
  constructor
  · rintro ⟨a,model⟩
    have fit := Bool.and_eq_true_iff.mp (by simpa only [prepared,CNF.eval_append] using model :
      ((assume g c).eval a && (retained (build (assume g c)) f).eval a) = true)
    have off := (assume_exact all c a).mp fit.1
    refine ⟨a,off,?_⟩
    intro r hr touched
    apply Bool.eq_true_of_not_eq_false
    intro failed
    obtain ⟨l,hl,k,hk,name⟩ := touched
    have missing : l ∉ trim (build (assume g c)) r := by
      intro used
      obtain ⟨b,base,agrees⟩ := (pins_exact (assume_width thin c) [l]).mp (trim_member.mp used).2
      have bOff := (assume_exact all c b).mp base
      have same : a l.1 = b l.1 := by
        rw [name,(Clause.eval_eq_false_iff ..).mp off k hk,(Clause.eval_eq_false_iff ..).mp bOff k hk]
      exact Bool.false_ne_true (failed.symm.trans ((Clause.eval_eq_true_iff ..).mpr
        ⟨l,hl,same.trans (agrees l (by simp))⟩))
    have sub : (trim (build (assume g c)) r).Sublist r :=
      (List.dedup_sublist _).trans List.filter_sublist
    have short := short_of_missing (shape r hr).1 sub hl missing
    have used : trim (build (assume g c)) r ∈ retained (build (assume g c)) f :=
      List.mem_filter.mpr ⟨List.mem_map_of_mem hr,decide_eq_true short⟩
    rw [← trim_sound (assume_width thin c) r fit.1] at failed
    exact Bool.false_ne_true (failed.symm.trans ((CNF.eval_eq_true_iff ..).mp fit.2 _ used))
  · rintro ⟨a,off,near⟩
    have fit := (assume_exact all c a).mpr off
    refine ⟨a,?_⟩
    simp only [prepared,CNF.eval_append,Bool.and_eq_true_iff]
    refine ⟨fit,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro s used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    have touched : Touches c r := by
      by_contra away
      have short : (trim (build (assume g c)) r).length ≤ 2 := of_decide_eq_true (List.mem_filter.mp used).2
      rw [trim_of_disjoint thin all off (shape r hr) away,(shape r hr).1] at short
      omega
    exact (trim_sound (assume_width thin c) r fit).trans (near r hr touched)

theorem rounds_universal {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (extend : LocalExtension f) (n : Nat) : Universal (rounds f n) := by
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    have source : c ∈ step (work f) (rounds f n) := by
      simpa only [rounds,Function.iterate_succ_apply'] using used
    obtain ⟨tested,kept⟩ := List.mem_filter.mp source
    rcases Bool.or_eq_true_iff.mp kept with prior | fresh
    · exact (CNF.eval_eq_true_iff ..).mp (ih a) c (List.contains_iff_mem.mp prior)
    · apply Bool.eq_true_of_not_eq_false
      intro off
      have thin := rounds_width f n
      have model := (prepared_sat_iff_touched shape thin ih).mpr (extend c tested ⟨a,off⟩)
      have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨prepared_width thin c,model⟩
      change rejects f (rounds f n) c = true at fresh
      simp only [rejects,yes,Bool.not_true,Bool.false_eq_true] at fresh

theorem close_universal_iff {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    Universal (close f) ↔ LocalExtension f := by
  constructor
  · intro all c tested possible
    obtain ⟨a,off⟩ := possible
    have thin : Thin (close f) := rounds_width f (pool f).length
    apply (prepared_sat_iff_touched shape thin all).mp
    have yes : TwoSAT.solve (prepared f (close f) c) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro no
      have rejected : rejects f (close f) c = true := by simp [rejects,no]
      have on := (CNF.eval_eq_true_iff ..).mp (all a) c (at_fixed tested rejected)
      rw [off] at on
      contradiction
    exact ((TwoSAT.solve_eq_true_iff _).mp yes).2
  · intro extend
    exact rounds_universal shape extend _

theorem run_undecided {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (extend : LocalExtension f) (unsat : ¬ f.Satisfiable) : run f = none := by
  have thin : Thin (close f) := rounds_width f (pool f).length
  have alive : TwoSAT.solve (close f) = true := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨thin,⟨fun _ => false,rounds_universal shape extend _ _⟩⟩
  have noCertificate : (pool f).any (certifies f (close f)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro found
    obtain ⟨_,_,yes⟩ := List.any_eq_true.mp found
    exact unsat (certifies_sound thin yes)
  simp only [run,alive,Bool.not_true,Bool.false_eq_true,ite_false,noCertificate]

open CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples (remaining remaining_mem)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial
  (reduceRow reduceRow_exact fixedTrue fixedTrue_sound tests_exact)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback (denialPins denialPins_exact)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback.Barrier
  (full_denial_model width_three_distinct)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine (probe)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Controls (k33_global_probe)
open BoundedInputResolution (opposite)

private theorem restores_touched {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {c : Clause Nat} {a : Nat → Bool} (off : c.eval a = false)
    (model : CNF.eval a (f.filterMap (reduceRow c)) = true) {r : Clause Nat} (hr : r ∈ f)
    (touched : Touches c r) : r.eval a = true := by
  cases fixed : fixedTrue c r
  · obtain ⟨l,hl,k,hk,name⟩ := touched
    have same : l = k := by
      apply Prod.ext name
      have sign : l.2 = k.2 ∨ (!l.2) = k.2 := by cases l.2 <;> cases k.2 <;> decide
      rcases sign with eq | flip
      · exact eq
      · have oppositeUsed : opposite l ∈ c := (show opposite l = k from Prod.ext name flip).symm ▸ hk
        have yes : fixedTrue c r = true := List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr oppositeUsed⟩
        rw [fixed] at yes
        contradiction
    have missing : l ∉ remaining c r := fun used => (remaining_mem.mp used).2 (same.symm ▸ hk)
    have short := short_of_missing (shape r hr).1 (List.filter_sublist) hl missing
    have used : remaining c r ∈ f.filterMap (reduceRow c) :=
      List.mem_filterMap.mpr ⟨r,hr,reduceRow_exact.mpr ⟨fixed,short,rfl⟩⟩
    have surviving := (CNF.eval_eq_true_iff ..).mp model _ used
    obtain ⟨m,hm,on⟩ := (Clause.eval_eq_true_iff ..).mp surviving
    exact (Clause.eval_eq_true_iff ..).mpr ⟨m,(remaining_mem.mp hm).1,on⟩
  · exact fixedTrue_sound fixed off

theorem k33_local_extension : LocalExtension ProjectionWidth.K33Parity.cnf := by
  intro c used possible
  obtain ⟨width,names⟩ := (BinaryCoreSummary.catalog_spec _ _).mp used
  have tested := tests_exact.mpr ⟨width,fun l hl => CNF.mem_distinctVars.mp (names l hl)⟩
  obtain ⟨a,model⟩ := full_denial_model tested possible
  have fit := Bool.and_eq_true_iff.mp (by rwa [CNF.eval_append] at model :
    (CNF.eval a (ProjectionWidth.K33Parity.cnf.filterMap (reduceRow c)) && (denialPins c).eval a) = true)
  have off := (denialPins_exact c a).mp fit.2
  exact ⟨a,off,fun r hr touched => restores_touched width_three_distinct off fit.1 hr touched⟩

theorem k33_binary_undecided_affine_refutes : run ProjectionWidth.K33Parity.cnf = none ∧
    probe ProjectionWidth.K33Parity.cnf = some false :=
  ⟨run_undecided width_three_distinct k33_local_extension ProjectionWidth.K33Parity.unsatisfiable,
    k33_global_probe⟩

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Barrier
