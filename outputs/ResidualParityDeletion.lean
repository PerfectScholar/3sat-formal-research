import ResidualParityOrientation

/-! Apply a propagated proposal only after checking every touched original clause. -/
namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL AutarkyWidth

def proposedValue (seen : List Mark) (v : Nat) : Bool := seen.contains (v,true)

def selected (f : CNF Nat) (seen : List Mark) : List Nat :=
  f.distinctVars.filter fun v => seen.contains (v,false) || seen.contains (v,true)

def verified (f : CNF Nat) (seen : List Mark) : Bool :=
  let domain := selected f seen
  f.all fun r => !UniformAutarky.touches domain r || r.any (fun l => seen.contains l)

def finish (f : CNF Nat) (seen : List Mark) : Option (CNF Nat) :=
  if !conflict seen && verified f seen then some (UniformAutarky.erase (selected f seen) f) else none

def tryReduce (f : CNF Nat) (p : Problem) : Option (CNF Nat) :=
  if selfConflict p then none else finish f (anchored p)

theorem value_of_mem {seen : List Mark} (valid : conflict seen = false)
    {a : Mark} (use : a ∈ seen) : proposedValue seen a.1 = a.2 := by
  obtain ⟨v,b⟩ := a
  cases b
  · cases hit : proposedValue seen v
    · rfl
    · have yes : (v,true) ∈ seen := List.contains_iff_mem.mp hit
      have bad := (conflict_iff ..).mpr ⟨v,use,yes⟩
      rw [valid] at bad
      contradiction
  · exact List.contains_iff_mem.mpr use

theorem verified_autarky {f : CNF Nat} {seen : List Mark} (valid : conflict seen = false)
    (pass : verified f seen = true) :
    Autarky f (selected f seen).toFinset (proposedValue seen) := by
  intro r hr touches
  have hit := List.all_eq_true.mp pass r hr
  have marked := (UniformAutarky.touches_iff ..).mpr touches
  have pay : r.any (fun l => seen.contains l) = true := by simpa [marked] using hit
  obtain ⟨l,hl,lit⟩ := List.any_eq_true.mp pay
  have use := List.contains_iff_mem.mp lit
  have live : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
  have picked : l.1 ∈ selected f seen := by
    refine List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr live,?_⟩
    obtain ⟨v,b⟩ := l
    cases b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr use))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr use))
  exact ⟨l,hl,List.mem_toFinset.mpr picked,value_of_mem valid use⟩

theorem finish_sound {f out : CNF Nat} {seen : List Mark} (hit : finish f seen = some out) :
    out.Sublist f ∧ (out.Satisfiable ↔ f.Satisfiable) := by
  unfold finish at hit
  split at hit
  · rename_i pass
    obtain rfl := Option.some.inj hit
    obtain ⟨valid,good⟩ := Bool.and_eq_true_iff.mp pass
    have no : conflict seen = false := by
      cases bad : conflict seen
      · rfl
      · rw [bad] at valid
        contradiction
    exact ⟨UniformAutarky.erase_sublist ..,
      UniformAutarky.erase_prescribed_sat (verified_autarky no good)⟩
  · contradiction

theorem tryReduce_sound {f out : CNF Nat} {p : Problem} (hit : tryReduce f p = some out) :
    out.Sublist f ∧ (out.Satisfiable ↔ f.Satisfiable) := by
  unfold tryReduce at hit
  split at hit
  · contradiction
  · exact finish_sound hit

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.tryReduce_sound
