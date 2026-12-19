import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFocusNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed

open Cslib.Logic.PL Cslib.Complexity
open Realization.Recovery.Unordered (matchesRow matchesRow_exact)

set_option maxHeartbeats 1400000
set_option maxRecDepth 4900

def SameSupport (c d : Clause Nat) : Prop := c ⊆ d ∧ d ⊆ c

def UniqueSupports (f : CNF Nat) : Prop :=
  f.Nodup ∧ ∀ c ∈ f,∀ d ∈ f,SameSupport c d → c = d

theorem SameSupport.symm {c d : Clause Nat} (same : SameSupport c d) : SameSupport d c :=
  ⟨same.2,same.1⟩

theorem SameSupport.trans {c d e : Clause Nat} (left : SameSupport c d) (right : SameSupport d e) :
    SameSupport c e := ⟨fun _ h => right.1 (left.1 h),fun _ h => left.2 (right.2 h)⟩

private theorem support_eval {c d : Clause Nat} (same : SameSupport c d) (a : Nat → Bool) :
    c.eval a = d.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor <;> rintro ⟨l,used,on⟩
  · exact ⟨l,same.1 used,on⟩
  · exact ⟨l,same.2 used,on⟩

def firstSupport (f : CNF Nat) (c : Clause Nat) : Option (Clause Nat) :=
  f.find? (fun d => matchesRow (c,d))

def supportRep (f : CNF Nat) (c : Clause Nat) : Clause Nat := (firstSupport f c).getD c

def cleanSupports (f : CNF Nat) : CNF Nat := (f.map (supportRep f)).dedup

private theorem firstSupport_exists {f : CNF Nat} {c : Clause Nat} (has : c ∈ f) :
    ∃ d,firstSupport f c = some d := by
  cases found : firstSupport f c with
  | none =>
    have nope := List.find?_eq_none.mp found c has
    have yes := (matchesRow_exact c c).mpr ⟨fun _ h => h,fun _ h => h⟩
    rw [yes] at nope
    contradiction
  | some d => exact ⟨d,rfl⟩

theorem supportRep_properties {f : CNF Nat} {c : Clause Nat} (has : c ∈ f) :
    supportRep f c ∈ f ∧ SameSupport c (supportRep f c) := by
  obtain ⟨d,first⟩ := firstSupport_exists has
  have good := List.find?_some (p := fun d => matchesRow (c,d)) first
  simpa only [supportRep,first,Option.getD_some,SameSupport] using
    And.intro (List.mem_of_find?_eq_some first) ((matchesRow_exact c d).mp good)

private theorem supportRep_same {f : CNF Nat} {c d : Clause Nat} (has : c ∈ f)
    (same : SameSupport c d) : supportRep f c = supportRep f d := by
  have predicates : (fun e => matchesRow (c,e)) = fun e => matchesRow (d,e) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    rw [matchesRow_exact,matchesRow_exact]
    exact ⟨fun yes => same.symm.trans yes,fun yes => same.trans yes⟩
  have first : firstSupport f c = firstSupport f d := by simp only [firstSupport,predicates]
  obtain ⟨rep,hit⟩ := firstSupport_exists has
  rw [hit] at first
  simp only [supportRep,hit,← first,Option.getD_some]

theorem cleanSupports_unique (f : CNF Nat) : UniqueSupports (cleanSupports f) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro c hc d hd same
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hc)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hd)
  have aRel := (supportRep_properties ha).2
  have bRel := (supportRep_properties hb).2
  exact supportRep_same ha (aRel.trans (same.trans bRel.symm))

theorem cleanSupports_fixed {f : CNF Nat} (unique : UniqueSupports f) : cleanSupports f = f := by
  have reps : f.map (supportRep f) = f.map id := by
    apply List.map_congr_left
    intro c used
    obtain ⟨present,same⟩ := supportRep_properties used
    exact unique.2 _ present _ used same.symm
  simp [cleanSupports,reps,unique.1.dedup]

theorem cleanSupports_clauses (f : CNF Nat) : cleanSupports f ⊆ f := by
  intro c used
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact (supportRep_properties ha).1

theorem cleanSupports_exact (f : CNF Nat) : (cleanSupports f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    apply Exists.intro a
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    have rep : supportRep f c ∈ cleanSupports f :=
      List.mem_dedup.mpr (List.mem_map_of_mem used)
    rw [support_eval (supportRep_properties used).2]
    exact (CNF.eval_eq_true_iff ..).mp model _ rep
  · rintro ⟨a,model⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr
      (fun c used => (CNF.eval_eq_true_iff ..).mp model c (cleanSupports_clauses f used))⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange.Fixed
