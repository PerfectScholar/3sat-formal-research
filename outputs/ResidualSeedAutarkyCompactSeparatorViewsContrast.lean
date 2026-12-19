import ResidualSeedAutarkyCompactSeparatorViewsBarrier

namespace CanonicalResidual.SeedAutarky.Compact.SeparatorProjection.Controls

open Cslib.Logic.PL
open ConditionalHornPairs.Regional (Parts)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso renaming regions -> sourceRegions
open CanonicalResidual.PinSummary.ExteriorScope
open GuardedCoreProjection (Projects)
open TwoTerminal (Names localRows)

set_option maxRecDepth 18000
set_option maxHeartbeats 5200000

def independentGuards : Parts :=
  ([[(0,true),(1,false)],[(4,true),(2,false)],[(4,false),(3,false)],[(1,false),(5,true)],
    [(0,true),(6,false)],[(9,true),(7,false)],[(9,false),(8,false)],[(6,false),(10,true)]],
   [[(1,false),(2,true),(3,true)],[(6,false),(7,true),(8,true)]])

def independentFormula : CNF Nat := independentGuards.1 ++ independentGuards.2

private def mask (xs : Names) (v : Nat) := xs.contains v
private def neutral := mask [0]
private def leftFirst := mask [0,1,2,4,5]
private def leftSecond := mask [0,1,3,5]
private def rightFirst := mask [0,6,7,9,10]
private def rightSecond := mask [0,6,8,10]
private def left := [1,2,3]
private def right := [6,7,8]

private theorem no_extension {s : Names} (x y z : Nat) (a : Nat → Bool)
    (row : [(x,false),(y,true),(z,true)] ∈ localRows independentGuards.2 s)
    (xIn : x ∈ boundary independentGuards.1.distinctVars s)
    (yIn : y ∈ boundary independentGuards.1.distinctVars s)
    (zIn : z ∈ boundary independentGuards.1.distinctVars s)
    (xOn : a x = true) (yOff : a y = false) (zOff : a z = false) :
    ¬ Projects (localRows independentGuards.2 s) (boundary independentGuards.1.distinctVars s) a := by
  rintro ⟨b,model,agrees⟩
  have checked := (CNF.eval_eq_true_iff ..).mp model _ row
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,agrees x xIn,agrees y yIn,agrees z zIn,xOn,yOff,zOff] at checked

private theorem cases_three {a b c : Nat → Bool} (P : (Nat → Bool) → Prop)
    (ha : P a) (hb : P b) (hc : P c) (d : Nat → Bool) (hd : d ∈ [a,b,c]) : P d := by
  rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hd : d = a ∨ d = b ∨ d = c) with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc

private theorem left_pins (v : Nat) (allowed : v = 0 ∨ 5 < v) :
    ∀ a ∈ [neutral,leftFirst,leftSecond],
      independentGuards.1.eval a = true ∧ Literal.eval a (v,v == 0) = true := by
  have safe (ns : Names) (h : ∀ n ∈ ns,n ≤ 5) (root : 0 ∈ ns) :
      Literal.eval (mask ns) (v,v == 0) = true := by
    rcases allowed with rfl | above
    · simp [Literal.eval,mask,root]
    · have absent : v ∉ ns := fun seen => (Nat.not_le.mpr above) (h v seen)
      have off : mask ns v = false := Bool.eq_false_iff.mpr fun on => absent (List.contains_iff_mem.mp on)
      simp [Literal.eval,off,show v ≠ 0 by omega]
  exact cases_three _ ⟨by decide +kernel,safe [0] (by simp) (by decide)⟩
    ⟨by decide +kernel,safe [0,1,2,4,5] (by simp) (by decide)⟩
    ⟨by decide +kernel,safe [0,1,3,5] (by simp) (by decide)⟩

private theorem right_pins (v : Nat) (nonzero : v ≠ 0) (allowed : v ≤ 5) :
    ∀ a ∈ [neutral,rightFirst,rightSecond],
      independentGuards.1.eval a = true ∧ Literal.eval a (v,v == 0) = true := by
  have safe (ns : Names) (h : ∀ n ∈ ns,n = 0 ∨ 5 < n) :
      Literal.eval (mask ns) (v,v == 0) = true := by
    have absent : v ∉ ns := fun seen => (h v seen).elim nonzero (Nat.not_lt.mpr allowed)
    have off : mask ns v = false := Bool.eq_false_iff.mpr fun on => absent (List.contains_iff_mem.mp on)
    simp [Literal.eval,off,nonzero]
  exact cases_three _ ⟨by decide +kernel,safe [0] (by simp)⟩
    ⟨by decide +kernel,safe [0,6,7,9,10] (by simp)⟩
    ⟨by decide +kernel,safe [0,6,8,10] (by simp)⟩

private theorem left_barrier {ms : List GuardedRegions.Menu}
    (cache : GuardedRegions.cache independentGuards = some ms) (v : Nat) (allowed : v = 0 ∨ 5 < v)
    (binary : ∀ r ∈ independentGuards.1,r.length ≤ 2) :
    GuardedRegions.branch (independentGuards.1,GuardImplicationTable.build independentGuards.1)
      ms (v,v == 0) = none := by
  refine branch_none_of_majority cache binary (s := left) (by decide +kernel) _
    neutral leftFirst leftSecond (left_pins v allowed) ?_ ?_
  · exact cases_three _ ⟨neutral,by decide +kernel,fun _ _ => rfl⟩
      ⟨leftFirst,by decide +kernel,fun _ _ => rfl⟩
      ⟨leftSecond,by decide +kernel,fun _ _ => rfl⟩
  · exact no_extension 1 2 3 _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

private theorem right_barrier {ms : List GuardedRegions.Menu}
    (cache : GuardedRegions.cache independentGuards = some ms) (v : Nat) (nonzero : v ≠ 0) (allowed : v ≤ 5)
    (binary : ∀ r ∈ independentGuards.1,r.length ≤ 2) :
    GuardedRegions.branch (independentGuards.1,GuardImplicationTable.build independentGuards.1)
      ms (v,v == 0) = none := by
  refine branch_none_of_majority cache binary (s := right) (by decide +kernel) _
    neutral rightFirst rightSecond (right_pins v nonzero allowed) ?_ ?_
  · exact cases_three _ ⟨neutral,by decide +kernel,fun _ _ => rfl⟩
      ⟨rightFirst,by decide +kernel,fun _ _ => rfl⟩
      ⟨rightSecond,by decide +kernel,fun _ _ => rfl⟩
  · exact no_extension 6 7 8 _ (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl

theorem single_global_guard_rejects : GuardedRegions.attempt independentGuards = none := by
  have binary : ∀ r ∈ independentGuards.1,r.length ≤ 2 := by
    intro r hr
    exact of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : independentGuards.1.all (fun r => decide (r.length ≤ 2)) = true) r hr)
  unfold GuardedRegions.attempt
  cases cached : GuardedRegions.cache independentGuards with
  | none => rfl
  | some ms =>
    simp only [Option.bind_some]
    apply List.findSome?_eq_none_iff.mpr
    intro v _
    have failure :
        GuardedRegions.branch (independentGuards.1,GuardImplicationTable.build independentGuards.1)
          ms (v,v == 0) = none := by
      by_cases high : 5 < v
      · exact left_barrier cached v (Or.inr high) binary
      · by_cases zero : v = 0
        · exact left_barrier cached v (Or.inl zero) binary
        · exact right_barrier cached v zero (by omega) binary
    unfold GuardedRegions.both
    cases sign : (v == 0)
    · simp only [sign] at failure
      rw [failure]
      rfl
    · simp only [sign] at failure
      rw [failure]
      cases GuardedRegions.branch
        (independentGuards.1,GuardImplicationTable.build independentGuards.1) ms (v,false) <;> rfl

theorem shared_cut_effect :
    (∃ a : Nat → Bool,Fits (independentFormula,0) true a ∧ a 1 = true ∧ a 6 = true) ∧
    ¬ (∃ a : Nat → Bool,Fits (independentFormula,0) false a ∧ a 1 = true) := by
  constructor
  · let a := mask [0,1,3,5,6,8,10]
    exact ⟨a,⟨by decide +kernel,rfl⟩,rfl,rfl⟩
  · rintro ⟨a,⟨model,root⟩,one⟩
    have row : [(0,true),(1,false)] ∈ independentFormula := by decide +kernel
    have checked := (CNF.eval_eq_true_iff ..).mp model _ row
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,show a 0 = false from root,one] at checked

#print axioms single_global_guard_rejects
#print axioms shared_cut_effect

end CanonicalResidual.SeedAutarky.Compact.SeparatorProjection.Controls
