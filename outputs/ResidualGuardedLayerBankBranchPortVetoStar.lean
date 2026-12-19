import ResidualScopeGuardStarConsequencesNative
import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsOracle

/-! A signed star shares one opposing binary cofactor across its unit and pair queries. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star

open Cslib.Logic.PL
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
  (pinOK pinOK_exact)

set_option maxHeartbeats 1200000

abbrev SignedStar := Literal Nat × CNF Nat
abbrev Report := Literal Nat × Oracle

def star (f : CNF Nat) (l : Literal Nat) : CNF Nat :=
  (LocalBinary.start f).2.filter (·.contains l)

def guards (f : CNF Nat) : Clause Nat := (LocalBinary.start f).2.flatten.dedup

def phase (b : CNF Nat) (s : SignedStar) : CNF Nat :=
  b ++ CommonPivot.branch s.2 s.1.1 (!s.1.2)

def report (b : CNF Nat) (s : SignedStar) : Report :=
  (s.1,GuardImplicationTable.build (phase b s))

def read (p : Report) (r : Clause Nat) : Bool :=
  if r.length = 1 then r.headD (0,false) == p.1 && p.2.1
  else if r.length = 2 then r.headD (0,false) == p.1 && !pinOK (p.2,[(r.getD 1 (0,false)).negate])
  else false

def Anchored (l : Literal Nat) (r : Clause Nat) : Prop :=
  r = [l] ∨ ∃ t, r = [l,t]

theorem star_subset (f : CNF Nat) (l : Literal Nat) : star f l ⊆ f :=
  fun _ used => (List.mem_filter.mp (List.mem_filter.mp used).1).1

theorem star_common (f : CNF Nat) (l : Literal Nat) : CommonPivot.common (star f l) l.1 = true := by
  apply (CommonPivot.common_iff ..).mpr
  intro r used
  exact ⟨l,List.contains_iff_mem.mp (List.mem_filter.mp used).2,rfl⟩

theorem phase_binary {b f : CNF Nat} (narrow : LocalBinary.Binary b)
    (small : ∀ r ∈ f, r.length ≤ 3) (l : Literal Nat) : LocalBinary.Binary (phase b (l,star f l)) := by
  intro r used
  exact (List.mem_append.mp used).elim (narrow r)
    (CommonPivot.branch_binary (star_common f l) (fun c hc => small c (star_subset f l hc)) (!l.2) r)

theorem phase_eval (b : CNF Nat) (s : SignedStar) (a : Nat → Bool) :
    (phase b s).eval a = true ↔ b.eval a = true ∧ a s.1.1 = !s.1.2 ∧ s.2.eval a = true := by
  rw [phase,CNF.eval_append,Bool.and_eq_true,CommonPivot.branch_eval]

private theorem onOrOff (a : Nat → Bool) (l : Literal Nat) : a l.1 = l.2 ∨ a l.1 = !l.2 := by
  cases h : a l.1 <;> cases s : l.2 <;> simp

private theorem phase_on_false {a : Nat → Bool} {l : Literal Nat} (off : a l.1 = !l.2) :
    l.eval a = false := by
  have different : a l.1 ≠ l.2 := by cases z : l.2 <;> simp_all
  exact Bool.eq_false_iff.mpr (fun eq => different ((Literal.eval_eq_true_iff ..).mp eq))

private theorem pin_false {a : Nat → Bool} {l : Literal Nat} :
    Literal.eval a l.negate = true ↔ l.eval a = false := by
  obtain ⟨v,b⟩ := l
  cases z : a v <;> cases b <;> simp [Literal.eval,Std.Sat.Literal.negate,z]

theorem unit_exact (b : CNF Nat) (s : SignedStar) (narrow : LocalBinary.Binary (phase b s)) :
    (report b s).2.1 = true ↔ ∀ a, b.eval a = true → s.2.eval a = true → Clause.eval a [s.1] = true := by
  change (GuardImplicationTable.build (phase b s)).1 = true ↔ _
  have conflict : (GuardImplicationTable.build (phase b s)).1 = true ↔ ¬ (phase b s).Satisfiable :=
    GuardImplicationTable.conflict_exact narrow
  rw [conflict]
  constructor
  · intro no a core localModel
    rcases onOrOff a s.1 with on | off
    · simp [Clause.eval_cons,Clause.eval_nil,(Literal.eval_eq_true_iff ..).mpr on]
    · exact (no ⟨a,(phase_eval b s a).mpr ⟨core,off,localModel⟩⟩).elim
  · rintro entails ⟨a,yes⟩
    obtain ⟨core,off,localModel⟩ := (phase_eval b s a).mp yes
    simpa [Clause.eval_cons,Clause.eval_nil,phase_on_false off] using entails a core localModel

theorem pair_exact (b : CNF Nat) (s : SignedStar) (narrow : LocalBinary.Binary (phase b s))
    (t : Literal Nat) : (!pinOK ((report b s).2,[t.negate])) = true ↔
      ∀ a, b.eval a = true → s.2.eval a = true → Clause.eval a [s.1,t] = true := by
  change (!pinOK (GuardImplicationTable.build (phase b s),[t.negate])) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  change ¬ (pinOK (GuardImplicationTable.build (phase b s),[t.negate]) = true) ↔ _
  rw [pinOK_exact narrow]
  constructor
  · intro no a core localModel
    rcases onOrOff a s.1 with on | off
    · simp [Clause.eval_cons,Clause.eval_nil,(Literal.eval_eq_true_iff ..).mpr on]
    · cases sign : t.eval a
      · apply False.elim
        apply no
        refine ⟨a,(phase_eval b s a).mpr ⟨core,off,localModel⟩,?_⟩
        intro l used
        obtain rfl := List.mem_singleton.mp used
        exact (pin_false (a := a) (l := t)).mpr sign
      · simp [Clause.eval_cons,Clause.eval_nil,sign]
  · rintro entails ⟨a,model,pin⟩
    obtain ⟨core,off,localModel⟩ := (phase_eval b s a).mp model
    have target : t.eval a = false := pin_false.mp (pin t.negate List.mem_cons_self)
    simpa [Clause.eval_cons,Clause.eval_nil,phase_on_false off,target] using entails a core localModel

theorem read_exact (b : CNF Nat) (s : SignedStar) (narrow : LocalBinary.Binary (phase b s))
    (r : Clause Nat) : read (report b s) r = true ↔
      Anchored s.1 r ∧ ∀ a, b.eval a = true → s.2.eval a = true → r.eval a = true := by
  rcases r with _ | ⟨l,_ | ⟨t,_ | ⟨u,rest⟩⟩⟩
  · simp [read,Anchored]
  · change ((l == s.1) && (report b s).2.1) = true ↔ _
    have single : Anchored s.1 [l] ↔ l = s.1 := by simp [Anchored]
    rw [Bool.and_eq_true,beq_iff_eq,single]
    refine and_congr_right ?_
    intro eq
    subst l
    exact unit_exact b s narrow
  · change ((l == s.1) && (!pinOK ((report b s).2,[t.negate]))) = true ↔ _
    have pair : Anchored s.1 [l,t] ↔ l = s.1 := by
      constructor
      · rintro (bad | ⟨x,eq⟩)
        · cases bad
        · exact (List.cons.inj eq).1
      · intro eq
        subst l
        exact Or.inr ⟨t,rfl⟩
    rw [Bool.and_eq_true,beq_iff_eq,pair]
    refine and_congr_right ?_
    intro eq
    subst l
    exact pair_exact b s narrow t
  · simp [read,Anchored]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star
