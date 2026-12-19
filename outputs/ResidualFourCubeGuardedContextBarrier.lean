import ResidualFourCubeGuardedContext

namespace CanonicalResidual.FourCube.Guarded

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed)
open ConsequenceClosure (signedNames_mem shortWords mem_shortWords)
open Context (Binary)

private theorem holds_agree {q : Query} {a b : Nat → Bool} (same : ∀ v ∈ scope q, a v = b v) :
    Holds q a ↔ Holds q b := by
  have name {r : Clause Nat} (hr : r ∈ source q) {l : Literal Nat} (hl : l ∈ r) :
      l.1 ∈ scope q := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  have eval (g : CNF Nat) (sub : g ⊆ source q) : g.eval a = g.eval b := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨r,hr,sign,hl⟩ := CNF.mem_vars.mp hv
    exact same v (name (sub hr) hl)
  have termsEqual : Models q.2.2 a ↔ Models q.2.2 b := by
    unfold Models
    apply exists_congr
    intro t
    apply and_congr_right
    intro ht
    change (∀ l ∈ t,a l.1 = l.2) ↔ (∀ l ∈ t,b l.1 = l.2)
    have onTerm (l : Literal Nat) (hl : l ∈ t) :=
      same l.1 (name (List.mem_append_right _ (List.mem_append_right _ ht)) hl)
    exact ⟨fun ok l hl => (onTerm l hl).symm.trans (ok l hl),
      fun ok l hl => (onTerm l hl).trans (ok l hl)⟩
  unfold Holds
  rw [eval q.1 (fun _ h => List.mem_append_left _ h),
    eval q.2.1 (fun _ h => List.mem_append_right _ (List.mem_append_left _ h)),termsEqual]

theorem summary_exact_of_majority {q : Query} (thin : Binary q.1) {cap : Nat}
    (count : q.2.1.length ≤ cap) (closed : MajorityClosed (Holds q)) (a : Nat → Bool) :
    (summary cap q).eval a = true ↔ Holds q a := by
  refine ⟨fun yes => ?_,summary_sound thin count⟩
  let bindings := (scope q).map fun v => (v,a v)
  have atName (l : Literal Nat) (used : l ∈ bindings) : l.1 ∈ scope q ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have pair : BoundaryStates.PairTests (Holds q) bindings := by
    intro pins short contained
    by_contra no
    let row : Clause Nat := pins.map Unate.flip
    have candidate : row ∈ shortWords (alphabet q) 2 := mem_shortWords.mpr ⟨by simpa [row] using short,by
      intro l hl
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
      exact signedNames_mem.mpr (atName m (contained m hm)).1⟩
    have denied (b : Nat → Bool) : Fits b pins ↔ row.eval b = false := by
      rw [← BinaryAffine.pins_miss]
      simp [row,List.map_map,Function.comp_def,BinaryAffine.flip_involutive]
    have valid (b : Nat → Bool) (live : Holds q b) : row.eval b = true := by
      cases verdict : row.eval b
      · exact (no ⟨b,live,(denied b).mpr verdict⟩).elim
      · rfl
    have kept := (CNF.eval_eq_true_iff ..).mp yes row ((summary_member thin count).mpr ⟨candidate,valid⟩)
    have miss := (denied a).mp (fun l hl => (atName l (contained l hl)).2)
    exact Bool.false_ne_true (miss.symm.trans kept)
  obtain ⟨b,hb,eq⟩ := BoundaryStates.extendFromPairTests (Holds q) closed bindings pair
  exact (holds_agree (fun v hv => eq (v,a v) (List.mem_map_of_mem hv))).mp hb

theorem decline_no_binary {q : Query} {cap : Nat} (ok : ready cap q = true) (no : synth cap q = none)
    (g : CNF Nat) (short : Binary g) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (scope q) a ↔ Holds q a := by
  intro repr
  have closed : MajorityClosed (Holds q) := fun a b c pa pb pc => (repr _).mp
    (BinaryCoreSummary.projected_majority _ _ short a b c ((repr _).mpr pa) ((repr _).mpr pb) ((repr _).mpr pc))
  obtain ⟨a,has,miss⟩ := (decline_witness ok).mp no
  obtain ⟨thin,count⟩ := (ready_exact cap q).mp ok
  exact miss ((summary_exact_of_majority thin count closed a).mp has)

end CanonicalResidual.FourCube.Guarded
