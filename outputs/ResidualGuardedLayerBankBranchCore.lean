import ResidualGuardedLayerBankBranchBoard

/-! A deterministic one-pass shrink selects an inclusion-minimal binary
conflict. Every successful name deletion must hit its variable support. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board

open Cslib.Logic.PL Cslib.Complexity

def Binary (f : CNF Nat) : Prop := ∀ r ∈ f,r.length ≤ 2

def without (f : CNF Nat) (r : Clause Nat) : CNF Nat := f.filter (· != r)

theorem without_mem {f : CNF Nat} {r s : Clause Nat} : s ∈ without f r ↔ s ∈ f ∧ s ≠ r := by
  simp [without,List.mem_filter]

private theorem sat_mono {f g : CNF Nat} (sub : f ⊆ g) (sat : g.Satisfiable) : f.Satisfiable := by
  obtain ⟨a,valid⟩ := sat
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp valid r (sub used)⟩

def shrink (f : CNF Nat) (r : Clause Nat) : CNF Nat :=
  let next := without f r
  if TwoSAT.solve next then f else next

theorem shrink_sublist (f : CNF Nat) (r : Clause Nat) : (shrink f r).Sublist f := by
  change (if TwoSAT.solve (without f r) then f else without f r).Sublist f
  split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

private theorem shrink_binary {f : CNF Nat} (width : Binary f) (r : Clause Nat) : Binary (shrink f r) :=
  fun s used => width s ((shrink_sublist f r).subset used)

private theorem shrink_unsat {f : CNF Nat} (width : Binary f) (unsat : ¬f.Satisfiable) (r : Clause Nat) :
    ¬ (shrink f r).Satisfiable := by
  change ¬ (if TwoSAT.solve (without f r) then f else without f r).Satisfiable
  split
  · exact unsat
  · rename_i rejected
    intro possible
    have binary : Binary (without f r) := fun c hit => width c (without_mem.mp hit).1
    exact rejected ((TwoSAT.solve_eq_true_iff _).mpr ⟨binary,possible⟩)

private theorem fold_sublist (todo f : CNF Nat) : (todo.foldl shrink f).Sublist f := by
  induction todo generalizing f with
  | nil => exact List.Sublist.refl _
  | cons r rest ih => exact (ih (shrink f r)).trans (shrink_sublist f r)

private theorem fold_unsat (todo : CNF Nat) {f : CNF Nat} (width : Binary f) (unsat : ¬f.Satisfiable) :
    ¬ (todo.foldl shrink f).Satisfiable := by
  induction todo generalizing f with
  | nil => exact unsat
  | cons r rest ih => exact ih (shrink_binary width r) (shrink_unsat width unsat r)

private theorem fold_minimal {todo f : CNF Nat} {r : Clause Nat} (width : Binary f)
    (tested : r ∈ todo) (kept : r ∈ todo.foldl shrink f) : (without (todo.foldl shrink f) r).Satisfiable := by
  induction todo generalizing f with
  | nil => exact (List.not_mem_nil tested).elim
  | cons c rest ih =>
    rcases List.mem_cons.mp tested with equal | more
    · subst c
      by_cases yes : TwoSAT.solve (without f r) = true
      · have reduced : (without f r).Satisfiable := ((TwoSAT.solve_eq_true_iff _).mp yes).2
        apply sat_mono _ reduced
        intro s here
        obtain ⟨hit,apart⟩ := without_mem.mp here
        exact without_mem.mpr ⟨(fold_sublist (r::rest) f).subset hit,apart⟩
      · have no : r ∈ without f r := (fold_sublist rest (without f r)).subset (by simpa [shrink,yes] using kept)
        exact ((without_mem.mp no).2 rfl).elim
    · exact ih (shrink_binary width c) more kept

def core (f : CNF Nat) : CNF Nat := f.foldl shrink f

theorem core_sublist (f : CNF Nat) : (core f).Sublist f := fold_sublist f f

theorem core_unsat {f : CNF Nat} (width : Binary f) (unsat : ¬f.Satisfiable) : ¬ (core f).Satisfiable :=
  fold_unsat f width unsat

theorem core_minimal {f : CNF Nat} {r : Clause Nat} (width : Binary f) (kept : r ∈ core f) :
    (without (core f) r).Satisfiable := fold_minimal width ((core_sublist f).subset kept) kept

theorem conflict_must_hit {f g : CNF Nat} {xs : Names} (sub : g ⊆ f) (conflict : ¬g.Satisfiable)
    (fixed : (exclude f xs).Satisfiable) : ∃ v ∈ g.distinctVars,v ∈ xs := by
  by_contra! miss
  apply conflict
  refine sat_mono ?_ fixed
  intro r hr
  refine exclude_mem.mpr ⟨sub hr,?_⟩
  intro l hit
  exact miss l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hit⟩))

theorem core_must_hit {f : CNF Nat} {xs : Names} (width : Binary f) (conflict : ¬f.Satisfiable)
    (fixed : (exclude f xs).Satisfiable) : ∃ v ∈ (core f).distinctVars,v ∈ xs :=
  conflict_must_hit (core_sublist f).subset (core_unsat width conflict) fixed

theorem two_disjoint_conflicts {f g h : CNF Nat} {xs : Names} (first : g ⊆ f) (second : h ⊆ f)
    (badG : ¬g.Satisfiable) (badH : ¬h.Satisfiable)
    (disjoint : Disjoint g.vars.toFinset h.vars.toFinset) (ready : (exclude f xs).Satisfiable) : 2 ≤ xs.length := by
  obtain ⟨v,vg,vx⟩ := conflict_must_hit first badG ready
  obtain ⟨w,wh,wx⟩ := conflict_must_hit second badH ready
  have apart : v ≠ w := by
    intro eq
    subst w
    exact Finset.disjoint_left.mp disjoint (List.mem_toFinset.mpr (CNF.mem_distinctVars.mp vg))
      (List.mem_toFinset.mpr (CNF.mem_distinctVars.mp wh))
  have both : ({v,w} : Finset Nat) ⊆ xs.toFinset := by
    intro x hit
    rcases Finset.mem_insert.mp hit with rfl | other
    · exact List.mem_toFinset.mpr vx
    · obtain rfl := Finset.mem_singleton.mp other
      exact List.mem_toFinset.mpr wx
  have count := Finset.card_le_card both
  rw [Finset.card_pair apart] at count
  exact count.trans (List.toFinset_card_le xs)

def remaining (xs taken : Names) : Names := xs.filter (fun v => !taken.contains v)

theorem remaining_shorter {xs taken : Names} {v : Nat} (used : v ∈ xs) (hit : v ∈ taken) :
    (remaining xs taken).length < xs.length := by
  have sub : (remaining xs taken).Sublist xs := List.filter_sublist
  by_contra! notShorter
  have same := sub.eq_of_length (Nat.le_antisymm sub.length_le notShorter)
  have still : v ∈ remaining xs taken := same.symm ▸ used
  simp [remaining,hit] at still

theorem leftover_possible (f : CNF Nat) (xs taken : Names) (ready : (exclude f xs).Satisfiable) :
    (exclude (exclude f taken) (remaining xs taken)).Satisfiable := by
  refine sat_mono ?_ ready
  intro r used
  obtain ⟨inner,notRemaining⟩ := exclude_mem.mp used
  obtain ⟨old,notTaken⟩ := exclude_mem.mp inner
  refine exclude_mem.mpr ⟨old,?_⟩
  intro l here hit
  apply notRemaining l here
  exact List.mem_filter.mpr ⟨hit,by simp [notTaken l here]⟩

def packed : Nat → CNF Nat → Bool
  | 0,_ => true
  | k+1,f => if TwoSAT.solve f then false else packed k (exclude f (core f).distinctVars)

theorem packed_lower {k : Nat} {f : CNF Nat} {xs : Names} (width : Binary f) (found : packed k f = true)
    (ready : (exclude f xs).Satisfiable) : k ≤ xs.length := by
  induction k generalizing f xs with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases good : TwoSAT.solve f = true
    · simp [packed,good] at found
    · have unsat : ¬ f.Satisfiable := fun h => good ((TwoSAT.solve_eq_true_iff _).mpr ⟨width,h⟩)
      let names := (core f).distinctVars
      obtain ⟨v,inCore,inSet⟩ := core_must_hit width unsat ready
      have smaller : (remaining xs names).length < xs.length := remaining_shorter inSet inCore
      have tail : packed k (exclude f names) = true := by simpa [packed,good,names] using found
      have binary : Binary (exclude f names) := fun r hr => width r (exclude_subset f names hr)
      have bound := ih binary tail (leftover_possible f xs names ready)
      omega

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board
