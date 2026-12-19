import ResidualDualGuardedEnvelope

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block Query splitRows)
open GuardedPrivateEnvelope (assume assume_width pins_exact mustRows unavoidable_exact)
open GuardImplicationTable (Oracle build)
open GuardedPrivateBinaryPackets (narrow narrow_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 520000
set_option maxRecDepth 23000

abbrev Thin (g : CNF Nat) := ∀ r ∈ g,r.length ≤ 2
abbrev Work := CNF Nat × CNF Nat

def trim (o : Oracle) (r : Clause Nat) : Clause Nat :=
  (r.filter fun l => ProjectedPins.Shared.check o [l]).dedup

def retained (o : Oracle) (f : CNF Nat) : CNF Nat :=
  (f.map (trim o)).filter fun r => decide (r.length ≤ 2)

theorem trim_member {o : Oracle} {r : Clause Nat} {l : Literal Nat} :
    l ∈ trim o r ↔ l ∈ r ∧ ProjectedPins.Shared.check o [l] = true := by
  simp [trim]

theorem retained_width (o : Oracle) (f : CNF Nat) : Thin (retained o f) :=
  fun _ used => of_decide_eq_true (List.mem_filter.mp used).2

theorem trim_sound {g : CNF Nat} (thin : Thin g) (r : Clause Nat)
    {x : Assignment} (on : g.eval x = true) : (trim (build g) r).eval x = r.eval x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(trim_member.mp used).1,truth⟩
  · intro yes
    obtain ⟨l,used,truth⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have possible_ := (pins_exact thin [l]).mpr ⟨x,on,by simpa using truth⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,trim_member.mpr ⟨used,possible_⟩,truth⟩

def prepared (f g : CNF Nat) (c : Clause Nat) : CNF Nat :=
  let base := assume g c
  base ++ retained (build base) f

theorem prepared_width {f g : CNF Nat} (thin : Thin g) (c : Clause Nat) :
    Thin (prepared f g c) :=
  fun r used => (List.mem_append.mp used).elim (assume_width thin c r) (retained_width _ _ r)

private theorem two_sat {g : CNF Nat} (thin : Thin g) : TwoSAT.solve g = true ↔ g.Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right thin]

theorem prepared_forward {f g : CNF Nat} (thin : Thin g) (c : Clause Nat)
    {a : Assignment} (seed : (assume g c).eval a = true) (model : f.eval a = true) :
    (prepared f g c).eval a = true := by
  simp only [prepared,CNF.eval_append,Bool.and_eq_true_iff]
  refine ⟨seed,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨s,seen,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  exact (trim_sound (assume_width thin c) s seed).trans ((CNF.eval_eq_true_iff ..).mp model s seen)

def rejects (f g : CNF Nat) (c : Clause Nat) : Bool := !TwoSAT.solve (prepared f g c)

theorem rejects_sound {f g : CNF Nat} {c : Clause Nat} (thin : Thin g)
    {a : Assignment} (bound : g.eval a = true) (model : f.eval a = true)
    (no : rejects f g c = true) : c.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro off
  have pin : (assume g c).eval a = true := by
    simp [assume,CNF.eval_append,AffineCertificate.assumptions_false off,bound]
  have yes := (two_sat (prepared_width thin c)).mpr ⟨a,prepared_forward thin c pin model⟩
  simp [rejects,yes] at no

def certifies (f g : CNF Nat) (c : Clause Nat) : Bool :=
  let p := prepared f g c
  TwoSAT.solve p && BinaryExactClosurePackets.check f p

theorem certifies_sound {f g : CNF Nat} {c : Clause Nat} (thin : Thin g)
    (yes : certifies f g c = true) : f.Satisfiable := by
  obtain ⟨sat,check⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨a,model⟩ := (two_sat (prepared_width thin c)).mp sat
  exact ⟨a,(BinaryExactClosurePackets.check_exact (prepared_width thin c)).mp check a model⟩

def pool (f : CNF Nat) : CNF Nat := BinaryCoreSummary.catalog f.distinctVars
def work (f : CNF Nat) : Work := (f,pool f)

def step (p : Work) (g : CNF Nat) : CNF Nat :=
  p.2.filter fun r => g.contains r || rejects p.1 g r

theorem step_sublist (p : Work) (g : CNF Nat) : (step p g).Sublist p.2 := List.filter_sublist

theorem step_retains {p : Work} {g : CNF Nat} (sub : g.Sublist p.2) : g.Sublist (step p g) := by
  apply List.sublist_filter_iff.mpr
  exact ⟨g,sub,(List.filter_eq_self.mpr (fun _ used =>
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used)))).symm⟩

def rounds (f : CNF Nat) (n : Nat) : CNF Nat := (step (work f))^[n] []
def close (f : CNF Nat) : CNF Nat := rounds f (pool f).length

theorem rounds_sublist (f : CNF Nat) (n : Nat) : (rounds f n).Sublist (pool f) := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    unfold rounds
    rw [Function.iterate_succ_apply']
    exact step_sublist ..

theorem rounds_nested (f : CNF Nat) (n k : Nat) : (rounds f n).Sublist (rounds f (n+k)) := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    have preserved := step_retains (p := work f) (rounds_sublist f (n+k))
    have next : rounds f (n+(k+1)) = step (work f) (rounds f (n+k)) := by
      simp only [rounds,Nat.add_succ,Function.iterate_succ_apply']
    rw [next]
    exact ih.trans preserved

theorem rounds_width (f : CNF Nat) (n : Nat) : Thin (rounds f n) :=
  fun _ used => ((BinaryCoreSummary.catalog_spec _ _).mp ((rounds_sublist f n).subset used)).1

theorem rounds_sound {f : CNF Nat} {a : Assignment} (model : f.eval a = true) (n : Nat) :
    (rounds f n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have source : r ∈ step (work f) (rounds f n) := by
      simpa only [rounds,Function.iterate_succ_apply'] using used
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp source).2 with prior | fresh
    · exact (CNF.eval_eq_true_iff ..).mp ih r (List.contains_iff_mem.mp prior)
    · exact rejects_sound (rounds_width f n) ih model fresh

theorem close_fixed (f : CNF Nat) : step (work f) (close f) = close f := by
  have reaches (n : Nat) (old : CNF Nat) (sub : old.Sublist (pool f))
      (room : (pool f).length ≤ old.length+n) :
      step (work f) ((step (work f))^[n] old) = ((step (work f))^[n] old) := by
    induction n generalizing old with
    | zero =>
      change step (work f) old = old
      have included := step_retains (p := work f) sub
      have capped : (step (work f) old).length ≤ (pool f).length := (step_sublist ..).length_le
      have grows := included.length_le
      exact (included.eq_of_length (by omega)).symm
    | succ n ih =>
      by_cases fixed : step (work f) old = old
      · rwa [Function.iterate_fixed fixed]
      · have included := step_retains (p := work f) sub
        have rises : old.length < (step (work f) old).length :=
          Nat.lt_of_le_of_ne included.length_le (fun eq => fixed (included.eq_of_length eq).symm)
        rw [Function.iterate_succ_apply]
        exact ih _ (step_sublist ..) (by omega)
  exact reaches _ [] (List.nil_sublist _) (by simp)

theorem at_fixed {f : CNF Nat} {r : Clause Nat} (used : r ∈ pool f)
    (yes : rejects f (close f) r = true) : r ∈ close f := by
  rw [← close_fixed f]
  exact List.mem_filter.mpr ⟨used,by simp [work,yes]⟩

def run (f : CNF Nat) : Option Bool :=
  let g := close f
  if !TwoSAT.solve g then some false
  else if (pool f).any (certifies f g) then some true else none

theorem run_exact {f : CNF Nat} {ans : Bool} (hit : run f = some ans) : ans = true ↔ f.Satisfiable := by
  have width := rounds_width f (pool f).length
  simp only [run] at hit
  split at hit
  · rename_i dead
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨a,model⟩
    have possible_ : TwoSAT.solve (close f) = true := (two_sat width).mpr
      ⟨a,rounds_sound model (pool f).length⟩
    rw [possible_] at dead
    cases dead
  · split at hit
    · rename_i found
      obtain rfl := (Option.some.inj hit).symm
      obtain ⟨_,_,yes⟩ := List.any_eq_true.mp found
      exact ⟨fun _ => certifies_sound width yes,fun _ => rfl⟩
    · contradiction

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (run f).orElse fun _ => DualGuardedEnvelope.solveWith cap f

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {ans : Bool} (hit : solveWith cap f = some ans) :
    ans = true ↔ f.Satisfiable := by
  cases got : run f with
  | none => exact DualGuardedEnvelope.solve_with_exact (by simpa [solveWith,got] using hit)
  | some a =>
    have eq : a = ans := by simpa [solveWith,got] using hit
    exact eq ▸ run_exact got

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure
