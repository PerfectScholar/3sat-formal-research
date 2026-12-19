import ResidualScopeGuardWitnessPropagationPrivateSplitJointUnit
import ResidualScopeGuardFactorDecision

/-! Factor the current residual before testing local pivots.  The depth is
charged along each branch; distinct components do not share a pivot budget. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts

open Cslib.Logic.PL

abbrev Solver := CNF Nat → Option Bool

def Sound (probe : Solver) : Prop :=
  ∀ {f b}, probe f = some b → (b = true ↔ f.Satisfiable)

def base (f : CNF Nat) : Option Bool :=
  (Unit.finish f).orElse (fun _ => GuardFactor.finish f)

def branchAnswer (p : Option Bool × Option Bool) : Option Bool :=
  if (p.1 == some true) || (p.2 == some true) then some true
  else if (p.1 == some false) && (p.2 == some false) then some false else none

def cut (probe : Solver) (f : CNF Nat) (v : Nat) : Option Bool :=
  branchAnswer (probe (f.restrict v false),probe (f.restrict v true))

def choose (rs : List (Option Bool)) : Option Bool :=
  (rs.find? Option.isSome).join

def alternatives (probe : Solver) (f : CNF Nat) : List (Option Bool) :=
  f.distinctVars.map (cut probe f)

def localCheck (probe : Solver) (f : CNF Nat) : Option Bool :=
  (base f).orElse (fun _ => choose (alternatives probe f))

def factor (probe : Solver) (f : CNF Nat) : Option Bool :=
  GuardFactor.collect ((GuardFactor.visibleBlocks f.unitPropagate).map
    fun b => probe (GuardFactor.slice b))

def solve : Nat → Solver
  | 0 => factor base
  | k+1 => factor (localCheck (solve k))

theorem base_exact : Sound base := by
  intro f b got
  cases h : Unit.finish f with
  | none => exact GuardFactor.finish_exact (by simpa [base,h] using got)
  | some bit => exact Unit.finish_exact (by simpa [base,h] using got)

private theorem branchAnswer_exact {l r : Option Bool} {L R : Prop} {b : Bool}
    (hl : ∀ x, l = some x → (x = true ↔ L))
    (hr : ∀ x, r = some x → (x = true ↔ R))
    (got : branchAnswer (l,r) = some b) : b = true ↔ L ∨ R := by
  rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;>
    simp_all [branchAnswer]

theorem cut_exact {probe : Solver} (sound : Sound probe) {f v b}
    (got : cut probe f v = some b) : b = true ↔ f.Satisfiable :=
  (branchAnswer_exact (fun _ => sound) (fun _ => sound) got).trans
    (CNF.satisfiable_iff_restrict f v).symm

private theorem choose_mem {rs : List (Option Bool)} {b : Bool} (got : choose rs = some b) :
    some b ∈ rs := by
  cases h : rs.find? Option.isSome with
  | none => simp [choose,h] at got
  | some a =>
    have eq : a = some b := by simpa [choose,h] using got
    exact eq ▸ List.mem_of_find?_eq_some h

private theorem choose_ready {rs : List (Option Bool)} {b : Bool} (used : some b ∈ rs) :
    (choose rs).isSome = true := by
  cases h : rs.find? Option.isSome with
  | none => simpa using (List.find?_eq_none.mp h) (some b) used
  | some a =>
    have yes : a.isSome = true := List.find?_some h
    simpa [choose,h] using yes

theorem local_exact {probe : Solver} (sound : Sound probe) : Sound (localCheck probe) := by
  intro f b got
  cases h : base f with
  | none =>
    have entry := choose_mem (by simpa [localCheck,h] using got)
    obtain ⟨v,_,cutGot⟩ := List.mem_map.mp (show some b ∈ alternatives probe f from entry)
    exact cut_exact sound cutGot
  | some bit => exact base_exact (by simpa [localCheck,h] using got)

theorem factor_exact {probe : Solver} (sound : Sound probe) : Sound (factor probe) := by
  intro f bit got
  let rs := (GuardFactor.visibleBlocks f.unitPropagate).map fun b => probe (GuardFactor.slice b)
  have equiv : f.Satisfiable ↔
      ∀ b ∈ GuardFactor.visibleBlocks f.unitPropagate, (GuardFactor.slice b).Satisfiable :=
    (CNF.satisfiable_unitPropagate_iff f).symm.trans (GuardFactor.visible_sat_iff f.unitPropagate)
  by_cases no : rs.any (· == some false) = true
  · have eq : false = bit := by simpa [factor,GuardFactor.collect,rs,no] using got
    obtain ⟨o,listed,bad⟩ := List.any_eq_true.mp no
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp listed
    have missing : ¬ f.Satisfiable := by
      intro yes
      exact Bool.false_ne_true ((sound (beq_iff_eq.mp bad)).mpr (equiv.mp yes b used))
    simp [← eq,missing]
  · by_cases yes : rs.all (· == some true) = true
    · have eq : true = bit := by simpa [factor,GuardFactor.collect,rs,no,yes] using got
      have model : f.Satisfiable := equiv.mpr fun b used =>
        (sound (beq_iff_eq.mp (List.all_eq_true.mp yes _ (List.mem_map_of_mem used)))).mp rfl
      simp [← eq,model]
    · simp [factor,GuardFactor.collect,rs,no,yes] at got

theorem factor_ready {probe : Solver} {f : CNF Nat}
    (ready : ∀ b ∈ GuardFactor.visibleBlocks f.unitPropagate,
      (probe (GuardFactor.slice b)).isSome = true) : (factor probe f).isSome = true := by
  let rs := (GuardFactor.visibleBlocks f.unitPropagate).map fun b => probe (GuardFactor.slice b)
  by_cases no : rs.any (· == some false) = true
  · simp [factor,GuardFactor.collect,rs,no]
  · have all : rs.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro r listed
      obtain ⟨b,used,rfl⟩ := List.mem_map.mp listed
      have hit := ready b used
      cases h : probe (GuardFactor.slice b) with
      | none => simp [h] at hit
      | some bit =>
        cases bit with
        | false =>
          exact (no (List.any_eq_true.mpr ⟨_,List.mem_map_of_mem used,by simp [h]⟩)).elim
        | true => simp
    simp [factor,GuardFactor.collect,rs,no,all]

theorem solve_exact (k : Nat) : Sound (solve k) := by
  induction k with
  | zero => exact factor_exact base_exact
  | succ k ih => exact factor_exact (local_exact ih)

private theorem cut_ready {probe : Solver} {f : CNF Nat} {v : Nat}
    (lo : (probe (f.restrict v false)).isSome = true)
    (hi : (probe (f.restrict v true)).isSome = true) :
    (cut probe f v).isSome = true := by
  cases l : probe (f.restrict v false) with
  | none => simp [l] at lo
  | some lbit =>
    cases r : probe (f.restrict v true) with
    | none => simp [r] at hi
    | some rbit => cases lbit <;> cases rbit <;> simp [cut,branchAnswer,l,r]

theorem solve_succ_ready {k : Nat} {f : CNF Nat}
    (ready : ∀ b ∈ GuardFactor.visibleBlocks f.unitPropagate,
      let g := GuardFactor.slice b
      (base g).isSome = true ∨ ∃ v ∈ g.distinctVars,
        (solve k (g.restrict v false)).isSome = true ∧
        (solve k (g.restrict v true)).isSome = true) :
    (solve (k+1) f).isSome = true := by
  apply factor_ready
  intro b used
  let g := GuardFactor.slice b
  change (localCheck (solve k) g).isSome = true
  obtain direct | ⟨v,occurs,lo,hi⟩ := ready b used
  · cases h : base g with
    | none => simp [g,h] at direct
    | some bit => simp [localCheck,h]
  · cases h : base g with
    | some bit => simp [localCheck,h]
    | none =>
      have hit : (cut (solve k) g v).isSome = true := cut_ready lo hi
      cases hcut : cut (solve k) g v with
      | none => rw [hcut] at hit; contradiction
      | some bit =>
        have entry : some bit ∈ alternatives (solve k) g := List.mem_map.mpr ⟨v,occurs,hcut⟩
        simpa [localCheck,h] using choose_ready entry

theorem alternatives_length (probe : Solver) (f : CNF Nat) :
    (alternatives probe f).length = f.distinctVars.length := List.length_map _

theorem round_cofactor_count (probe : Solver) (f : CNF Nat) :
    ((GuardFactor.visibleBlocks f.unitPropagate).map fun b =>
      2 * (alternatives probe (GuardFactor.slice b)).length).sum =
    2 * ((GuardFactor.visibleBlocks f.unitPropagate).map fun b =>
      (GuardFactor.slice b).distinctVars.length).sum := by
  simp only [alternatives_length, List.sum_map_mul_left]

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
