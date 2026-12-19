import ResidualSharedBinaryProbeClosure
import ResidualAffineFrameConsequences
import ResidualAffineClauseVolume

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseLearning (pin)
open PhaseJoin.AffineClauseVolume (cons_holds)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 780000
set_option maxRecDepth 23000

abbrev System := XORSAT.System
abbrev Plan := (CNF Nat × System) × CNF Nat

def live (sys : System) (l : Literal Nat) : Bool := XORSAT.solve (pin l :: sys)

theorem live_exact (sys : System) (l : Literal Nat) :
    live sys l = true ↔ ∃ a : Nat → Bool, sys.Holds a ∧ a l.1 = l.2 := by
  simp only [live,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,cons_holds,and_comm]

def shorten (sys : System) (r : Clause Nat) : Clause Nat := (r.filter (live sys)).dedup

theorem shorten_exact {sys : System} {a : Nat → Bool} (on : sys.Holds a) (r : Clause Nat) :
    (shorten sys r).eval a = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have seen : l ∈ r := (List.mem_filter.mp (List.mem_dedup.mp used)).1
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,truth⟩
  · intro yes
    obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have fits := (live_exact sys l).mpr ⟨a,on,truth⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr (List.mem_filter.mpr ⟨used,fits⟩),truth⟩

def shortRows (sys : System) (f : CNF Nat) : CNF Nat :=
  (f.map (shorten sys)).filter fun r => decide (r.length ≤ 2)

def board (sys : System) (p : CNF Nat) : System := sys ++ AffineFrameConsequences.hull p

def extend (f p : CNF Nat) (sys : System) : CNF Nat := p ++ shortRows sys f

def test (f : CNF Nat) (sys : System) (g : CNF Nat) (c : Clause Nat) : Bool :=
  let p := prepared f g c
  let h := board sys p
  !XORSAT.solve h || !TwoSAT.solve (extend f p h)

theorem extend_width {f p : CNF Nat} {sys : System} (thin : Thin p) : Thin (extend f p sys) := by
  intro r used
  rcases List.mem_append.mp used with raw | kept
  · exact thin r raw
  · exact of_decide_eq_true (List.mem_filter.mp kept).2

theorem test_sound {f g : CNF Nat} {sys : System} {a : Nat → Bool} {c : Clause Nat}
    (thin : Thin g) (bound : g.eval a = true) (source : f.eval a = true) (affine : sys.Holds a)
    (reject : test f sys g c = true) : c.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have pins : (GuardedPrivateEnvelope.assume g c).eval a = true := by
    simp [GuardedPrivateEnvelope.assume,CNF.eval_append,AffineCertificate.assumptions_false off,bound]
  have old := prepared_forward thin c pins source
  have narrow : Thin (prepared f g c) := prepared_width thin c
  have h : (board sys (prepared f g c)).Holds a :=
    (holds_append ..).mpr ⟨affine,AffineFrameConsequences.hull_holds narrow old⟩
  have eqConsistent := (XORSAT.solve_eq_true_iff _).mpr ⟨a,h⟩
  have new : (extend f (prepared f g c) (board sys (prepared f g c))).eval a = true := by
    simp only [extend,CNF.eval_append,Bool.and_eq_true_iff]
    refine ⟨old,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    exact (shorten_exact h s).trans ((CNF.eval_eq_true_iff ..).mp source s hs)
  have binaryConsistent := (TwoSAT.solve_eq_true_iff _).mpr ⟨extend_width narrow,⟨a,new⟩⟩
  simp only [test,eqConsistent,binaryConsistent,Bool.not_true,Bool.or_self,Bool.false_eq_true] at reject

theorem test_covers_binary {f g : CNF Nat} {sys : System} {c : Clause Nat} (thin : Thin g)
    (reject : rejects f g c = true) : test f sys g c = true := by
  apply Bool.or_eq_true_iff.mpr
  right
  rw [Bool.not_eq_true']
  apply Bool.eq_false_of_not_eq_true
  intro solved
  obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp solved).2
  have prior := (Bool.and_eq_true_iff.mp (by simpa only [extend,CNF.eval_append] using model :
    ((prepared f g c).eval a && (shortRows (board sys (prepared f g c)) f).eval a) = true)).1
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨prepared_width thin c,⟨a,prior⟩⟩
  simp [rejects,yes] at reject

theorem test_refutes_row {f g : CNF Nat} {sys : System} {c r : Clause Nat} (used : r ∈ f)
    (off : ∀ l ∈ r, ∀ a : Nat → Bool, sys.Holds a → a l.1 ≠ l.2) : test f sys g c = true := by
  let p := prepared f g c
  let h := board sys p
  have empty : shorten h r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l present
    have active := List.mem_filter.mp (List.mem_dedup.mp present)
    obtain ⟨a,world,truth⟩ := (live_exact h l).mp active.2
    exact off l active.1 a ((holds_append ..).mp world).1 truth
  have present : [] ∈ extend f p h := List.mem_append_right _ (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨r,used,empty⟩,by decide⟩)
  have no : TwoSAT.solve (extend f p h) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    have contradiction_ := (CNF.eval_eq_true_iff ..).mp model [] present
    simp at contradiction_
  simp only [test,p,h,no,Bool.not_false,Bool.or_true]

def plan (f : CNF Nat) : Plan := ((f,AffineCertificate.extract f),pool f)

def step (p : Plan) (g : CNF Nat) : CNF Nat :=
  p.2.filter fun r => g.contains r || test p.1.1 p.1.2 g r

def rounds (f : CNF Nat) (n : Nat) : CNF Nat := (step (plan f))^[n] []

def close (f : CNF Nat) : CNF Nat := rounds f (pool f).length

theorem rounds_sublist (f : CNF Nat) (n : Nat) : (rounds f n).Sublist (pool f) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

theorem rounds_width (f : CNF Nat) (n : Nat) : Thin (rounds f n) :=
  fun r used => ((BinaryCoreSummary.catalog_spec _ r).mp ((rounds_sublist f n).subset used)).1

theorem rounds_sound {f : CNF Nat} {a : Nat → Bool} (on : f.eval a = true) (n : Nat) :
    (rounds f n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    have source : c ∈ step (plan f) (rounds f n) := by simpa only [rounds,Function.iterate_succ_apply'] using used
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp source).2 with old | new
    · exact (CNF.eval_eq_true_iff ..).mp ih c (List.contains_iff_mem.mp old)
    · exact test_sound (rounds_width f n) ih on (AffineCertificate.extract_holds on) new

theorem close_fixed (f : CNF Nat) : step (plan f) (close f) = close f := by
  have keeps {g : CNF Nat} (subset : g.Sublist (pool f)) : g.Sublist (step (plan f) g) := by
    apply List.sublist_filter_iff.mpr
    exact ⟨g,subset,(List.filter_eq_self.mpr (fun _ used =>
      Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used)))).symm⟩
  have reaches (n : Nat) (g : CNF Nat) (subset : g.Sublist (pool f)) (room : (pool f).length ≤ g.length+n) :
      step (plan f) ((step (plan f))^[n] g) = ((step (plan f))^[n] g) := by
    induction n generalizing g with
    | zero =>
      change step (plan f) g = g
      have retained := keeps subset
      have bounded : (step (plan f) g).length ≤ (pool f).length := List.length_filter_le ..
      exact (retained.eq_of_length (by have := retained.length_le; omega)).symm
    | succ n ih =>
      by_cases fixed : step (plan f) g = g
      · rwa [Function.iterate_fixed fixed]
      · have retained := keeps subset
        have grows := Nat.lt_of_le_of_ne retained.length_le (fun eq => fixed (retained.eq_of_length eq).symm)
        rw [Function.iterate_succ_apply]
        exact ih _ List.filter_sublist (by omega)
  exact reaches _ [] (List.nil_sublist _) (by simp)

theorem at_fixed {f : CNF Nat} {c : Clause Nat} (used : c ∈ pool f)
    (found : test f (AffineCertificate.extract f) (close f) c = true) : c ∈ close f := by
  rw [← close_fixed f]
  exact List.mem_filter.mpr ⟨used,Bool.or_eq_true_iff.mpr (.inr found)⟩

def run (f : CNF Nat) : Option Bool :=
  if !TwoSAT.solve (close f) then some false else SharedBinaryProbeClosure.run f

theorem run_exact {f : CNF Nat} {answer : Bool} (hit : run f = some answer) :
    answer = true ↔ f.Satisfiable := by
  unfold run at hit
  split at hit
  · rename_i blocked
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun no => Bool.false_ne_true no |>.elim,?_⟩
    rintro ⟨a,model⟩
    have yes : TwoSAT.solve (close f) = true := (TwoSAT.solve_eq_true_iff _).mpr
      ⟨rounds_width f _,⟨a,rounds_sound model _⟩⟩
    simp [yes] at blocked
  · exact SharedBinaryProbeClosure.run_exact hit

theorem run_refutes_empty {f : CNF Nat} (found : [] ∈ close f) : run f = some false := by
  have no : TwoSAT.solve (close f) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    have empty := (CNF.eval_eq_true_iff ..).mp model [] found
    simp at empty
  simp [run,no]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback
