import ResidualAffineAbsorption
import ResidualSharedXORTwoSATNative

/-! Test wide clauses against a mixed affine and binary frame after conditioning and projection. -/
namespace CanonicalResidual.AffineBinaryAbsorption

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable deny deny_exact)

def binary (r : Clause Nat) : Bool := decide (r.length ≤ 2)

def frame (s : State) : State := (s.1,s.2.filter binary)

def solveBinary (s : State) : Option Bool :=
  if s.2.all binary then
    let e := AffineRows.project s.1 (AffineAbsorption.hidden (s,[]))
    (AffineWidthTwo.replace e).map fun g => TwoSAT.solve (s.2 ++ AffineWidthTwo.asCNF g)
  else none

private theorem projection_sat (s : State) :
    Satisfiable (AffineAbsorption.project (s,[])) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,affine,ordinary⟩
    obtain ⟨b,agrees,original⟩ := (AffineRows.project_exact _ _ a).mp affine
    have same : s.2.eval b = s.2.eval a := CNF.eval_congr fun v hv =>
      agrees v (by simp [AffineAbsorption.hidden,hv])
    exact ⟨b,original,same.trans ordinary⟩
  · rintro ⟨a,affine,ordinary⟩
    exact ⟨a,(AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,affine⟩,ordinary⟩

theorem solveBinary_exact {s : State} {answer : Bool}
    (hit : solveBinary s = some answer) : answer = true ↔ Satisfiable s := by
  by_cases all : s.2.all binary = true
  · let e := AffineRows.project s.1 (AffineAbsorption.hidden (s,[]))
    change (if s.2.all binary then (AffineWidthTwo.replace e).map _ else none) = some answer at hit
    rw [ite_eq_left all] at hit
    cases packed : AffineWidthTwo.replace e with
    | none => simp [packed] at hit
    | some g =>
      have eq : TwoSAT.solve (s.2 ++ AffineWidthTwo.asCNF g) = answer := by simpa [packed] using hit
      have spec := (AffineWidthTwo.replace_spec _ _).mp packed
      have narrow : AffineWidthTwo.Narrow g := spec.1 ▸ AffineWidthTwo.consequences_narrow e
      have fit : ∀ r ∈ s.2 ++ AffineWidthTwo.asCNF g, r.length ≤ 2 := by
        intro r hr
        rcases List.mem_append.mp hr with old | new
        · exact decide_eq_true_eq.mp (List.all_eq_true.mp all r old)
        · exact AffineWidthTwo.asCNF_width g r new
      rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right fit]
      have models : (s.2 ++ AffineWidthTwo.asCNF g).Satisfiable ↔
          Satisfiable (AffineAbsorption.project (s,[])) := by
        simp only [CNF.Satisfiable,Satisfiable,AffineAbsorption.project,CNF.eval_append,
          Bool.and_eq_true,AffineWidthTwo.asCNF_exact narrow]
        exact exists_congr fun a => and_comm.trans ((spec.2 a).symm.and Iff.rfl)
      exact models.trans (projection_sat s)
  · simp [solveBinary,all] at hit

def counter (s : State) (r : Clause Nat) : State := (deny r ++ s.1,s.2)

def proves (s : State) (r : Clause Nat) : Bool := decide (solveBinary (counter s r) = some false)

private theorem counter_iff (s : State) (r : Clause Nat) :
    Satisfiable (counter s r) ↔ ∃ a, s.1.Holds a ∧ s.2.eval a = true ∧ r.eval a = false := by
  simp only [Satisfiable,counter]
  apply exists_congr
  intro a
  have both : (deny r ++ s.1).Holds a ↔ (deny r).Holds a ∧ s.1.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append]
  rw [both,deny_exact]
  tauto

theorem proves_sound {s : State} {r : Clause Nat} (proof : proves s r = true)
    {a : Nat → Bool} (affine : s.1.Holds a) (ordinary : s.2.eval a = true) : r.eval a = true := by
  have h := solveBinary_exact (decide_eq_true_eq.mp proof)
  by_contra no
  exact Bool.false_ne_true (h.mpr ((counter_iff s r).mpr ⟨a,affine,ordinary,Bool.eq_false_iff.mpr no⟩))

theorem proves_exact_when_decided {s : State} {r : Clause Nat} {b : Bool}
    (hit : solveBinary (counter s r) = some b) :
    proves s r = true ↔ ∀ a, s.1.Holds a → s.2.eval a = true → r.eval a = true := by
  refine ⟨fun h _ => proves_sound h,?_⟩
  intro forced
  have no : ¬ Satisfiable (counter s r) := fun h => by
    obtain ⟨a,e,f,opposite⟩ := (counter_iff s r).mp h
    cases (forced a e f).symm.trans opposite
  have answer : b = false := Bool.eq_false_iff.mpr (fun yes => no ((solveBinary_exact hit).mp yes))
  simp [proves,hit,answer]

def keep (s : State) (r : Clause Nat) : Bool := if binary r then true else !proves s r

def prune (s : State) : State := (s.1,s.2.filter (keep (frame s)))

theorem prune_exact (s : State) (a : Nat → Bool) (affine : s.1.Holds a) :
    (prune s).2.eval a = true ↔ s.2.eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model r hr
    have frameModel : (frame s).2.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c hc
      obtain ⟨before,narrow⟩ := List.mem_filter.mp hc
      exact model c (List.mem_filter.mpr ⟨before,by simp [keep,narrow]⟩)
    by_cases kept : keep (frame s) r = true
    · exact model r (List.mem_filter.mpr ⟨hr,kept⟩)
    · have h : proves (frame s) r = true := by
        cases check : proves (frame s) r
        · simp [keep,check] at kept
        · rfl
      exact proves_sound h affine frameModel
  · intro model r hr
    exact model r (List.mem_filter.mp hr).1

def decideCNF (f : CNF Nat) : Option Bool := solveBinary (prune (AffineAbsorption.reduce (f,[])))

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (hit : decideCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold decideCNF at hit
  rw [solveBinary_exact hit]
  have keepSAT : Satisfiable (prune (AffineAbsorption.reduce (f,[]))) ↔
      Satisfiable (AffineAbsorption.reduce (f,[])) := by
    let s := AffineAbsorption.reduce (f,[])
    change (∃ a, s.1.Holds a ∧ (prune s).2.eval a = true) ↔ ∃ a, s.1.Holds a ∧ s.2.eval a = true
    exact exists_congr fun a => and_congr_right (prune_exact s a)
  rw [keepSAT]
  simpa [Satisfiable] using AffineAbsorption.reduce_context (f,[]) [] (by
    intro v hv
    simp [CNF.mem_vars] at hv)

end CanonicalResidual.AffineBinaryAbsorption
