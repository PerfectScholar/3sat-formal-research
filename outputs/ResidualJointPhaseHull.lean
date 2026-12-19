import ResidualJointPhaseSelection

/-! Common small clauses give an exact recognizer for binary phase disjunctions. -/
namespace CanonicalResidual.JointPhaseHull

open Cslib.Logic.PL
open JointPhaseCover (Phases covers)
open SemanticJointPivot (Binary allBinary)

def vocabulary (fs : Phases) : List (Literal Nat) := fs.flatten.flatten.dedup

def unaryRows (ls : List (Literal Nat)) : CNF Nat := [] :: ls.map fun l => [l]

def pairedRows (ls : List (Literal Nat)) : CNF Nat :=
  ls.flatMap fun l => ls.map fun r => [l,r]

def common (fs : Phases) (r : Clause Nat) : Bool :=
  fs.all fun f => JointPivot.implies (f,[r])

def units (fs : Phases) : CNF Nat := (unaryRows (vocabulary fs)).filter (common fs)

def hull (fs : Phases) : CNF Nat :=
  (unaryRows (vocabulary fs) ++ pairedRows (vocabulary fs)).filter (common fs)

def checked (fs : Phases) : Option (CNF Nat) :=
  if allBinary fs then
    if covers (units fs,fs) then some (units fs)
    else if covers (hull fs,fs) then some (hull fs)
    else none
  else none

theorem vocabulary_spec {fs : Phases} {l : Literal Nat} :
    l ∈ vocabulary fs ↔ ∃ f ∈ fs, l ∈ f.flatten := by
  simp only [vocabulary,List.mem_dedup,List.mem_flatten]
  constructor
  · rintro ⟨r,⟨f,hf,hr⟩,hl⟩
    exact ⟨f,hf,r,hr,hl⟩
  · rintro ⟨f,hf,r,hr,hl⟩
    exact ⟨r,⟨f,hf,hr⟩,hl⟩

private theorem candidate_spec {ls : List (Literal Nat)} {r : Clause Nat} :
    r ∈ unaryRows ls ++ pairedRows ls ↔ r.length ≤ 2 ∧ ∀ l ∈ r, l ∈ ls := by
  rcases r with _ | ⟨l,_ | ⟨k,_ | ⟨m,rest⟩⟩⟩ <;>
    simp [unaryRows,pairedRows,List.mem_flatMap]

theorem candidates_length (ls : List (Literal Nat)) :
    (unaryRows ls ++ pairedRows ls).length = 1 + ls.length + ls.length ^ 2 := by
  have count (xs : List (Literal Nat)) :
      (xs.flatMap fun l => ls.map fun r => [l,r]).length = xs.length * ls.length := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  rw [List.length_append,pairedRows,count,pow_two]
  simp [unaryRows,Nat.add_comm]

theorem common_spec {fs : Phases} (wide : ∀ f ∈ fs, Binary f) (r : Clause Nat) :
    common fs r = true ↔ ∀ f ∈ fs, ∀ a, f.eval a = true → r.eval a = true := by
  rw [common,List.all_eq_true]
  constructor
  · intro yes f hf a model
    simpa [CNF.eval_cons,CNF.eval_nil] using (JointPivot.implies_spec _ _ (wide f hf)).mp (yes f hf) a model
  · intro yes f hf
    apply (JointPivot.implies_spec _ _ (wide f hf)).mpr
    intro a model
    simpa [CNF.eval_cons,CNF.eval_nil] using yes f hf a model

theorem units_sublist (fs : Phases) : (units fs).Sublist (hull fs) :=
  (List.sublist_append_left _ _).filter _

theorem hull_binary {fs : Phases} : Binary (hull fs) := fun _ hr =>
  (candidate_spec.mp (List.mem_filter.mp hr).1).1

theorem hull_literals {fs : Phases} {r : Clause Nat} (hr : r ∈ hull fs)
    {l : Literal Nat} (hl : l ∈ r) : l ∈ vocabulary fs :=
  (candidate_spec.mp (List.mem_filter.mp hr).1).2 l hl

theorem hull_from_phase {fs : Phases} (wide : ∀ f ∈ fs, Binary f)
    {f : CNF Nat} (hf : f ∈ fs) {a : Nat → Bool} (yes : f.eval a = true) :
    (hull fs).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r hr => (common_spec wide r).mp (List.mem_filter.mp hr).2 f hf a yes

/-- Flipping a variable to falsify a sign absent from every phase preserves each phase model. -/
theorem trim_entailed {fs : Phases} {r : Clause Nat}
    (entails : ∀ f ∈ fs, ∀ a, f.eval a = true → r.eval a = true)
    (nonTaut : ∀ v b, (v,b) ∈ r → (v,!b) ∉ r) :
    ∀ f ∈ fs, ∀ a, f.eval a = true →
      Clause.eval a (r.filter fun l => decide (l ∈ vocabulary fs)) = true := by
  intro f hf a model
  by_contra no
  let b (v : Nat) := if (v,a v) ∈ r ∧ (v,a v) ∉ vocabulary fs then !a v else a v
  have preserved : f.eval b = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    obtain ⟨⟨v,s⟩,entry,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model row hr)
    have hs : a v = s := by simpa [Literal.eval,eq_comm] using truth
    have seen : (v,s) ∈ vocabulary fs := vocabulary_spec.mpr ⟨f,hf,List.mem_flatten.mpr ⟨row,hr,entry⟩⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),entry,by simp [b,hs,seen]⟩
  obtain ⟨⟨v,s⟩,entry,truth⟩ := (Clause.eval_eq_true_iff ..).mp (entails f hf b preserved)
  have hb : b v = s := by simpa [Literal.eval,eq_comm] using truth
  by_cases flips : (v,a v) ∈ r ∧ (v,a v) ∉ vocabulary fs
  · have changeSign : Bool.not (a v) = s := by
      change (if (v,a v) ∈ r ∧ (v,a v) ∉ vocabulary fs then !a v else a v) = s at hb
      rwa [ite_eq_left flips] at hb
    exact nonTaut v (a v) flips.1 (changeSign ▸ entry : (v,Bool.not (a v)) ∈ r)
  · have hs : a v = s := by simpa [b,flips] using hb
    have seen : (v,s) ∈ vocabulary fs := by
      by_contra absent
      exact flips (by simpa [hs] using And.intro entry absent)
    exact no ((Clause.eval_eq_true_iff ..).mpr
      ⟨(v,s),List.mem_filter.mpr ⟨entry,decide_eq_true seen⟩,hs⟩)

theorem hull_entails {fs : Phases} (wide : ∀ f ∈ fs, Binary f) {g : CNF Nat}
    (binary : Binary g) (entails : ∀ f ∈ fs, ∀ a, f.eval a = true → g.eval a = true)
    {a : Nat → Bool} (ha : (hull fs).eval a = true) : g.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  by_cases taut : ∃ v s, (v,s) ∈ r ∧ (v,!s) ∈ r
  · obtain ⟨v,s,h₁,h₂⟩ := taut
    apply (Clause.eval_eq_true_iff ..).mpr
    cases hs : a v <;> cases s
    · exact ⟨(v,false),h₁,hs⟩
    · exact ⟨(v,false),h₂,hs⟩
    · exact ⟨(v,true),h₂,hs⟩
    · exact ⟨(v,true),h₁,hs⟩
  · let kept := r.filter fun l => decide (l ∈ vocabulary fs)
    have commonEntails := trim_entailed
      (fun f hf a model => (CNF.eval_eq_true_iff ..).mp (entails f hf a model) r hr)
      (fun v b h₁ h₂ => taut ⟨v,b,h₁,h₂⟩)
    have member : kept ∈ hull fs := List.mem_filter.mpr
      ⟨candidate_spec.mpr ⟨(List.length_filter_le ..).trans (binary r hr),fun _ hl =>
        of_decide_eq_true (List.mem_filter.mp hl).2⟩,(common_spec wide kept).mpr commonEntails⟩
    obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ha kept member)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.mem_filter.mp hl).1,truth⟩

private theorem binary_gate {fs : Phases} :
    allBinary fs = true ↔ ∀ f ∈ fs, Binary f := by
  simp only [allBinary,List.all_eq_true,decide_eq_true_eq]

theorem checked_choice {fs : Phases} {g : CNF Nat} (h : checked fs = some g) :
    (∀ f ∈ fs, Binary f) ∧ (g = units fs ∨ g = hull fs) ∧ covers (g,fs) = true := by
  unfold checked at h
  split at h
  · rename_i gate
    refine ⟨binary_gate.mp gate,?_⟩
    split at h
    · cases h
      exact ⟨Or.inl rfl,by assumption⟩
    · split at h
      · cases h
        exact ⟨Or.inr rfl,by assumption⟩
      · contradiction
  · contradiction

theorem checked_sublist {fs : Phases} {g : CNF Nat} (h : checked fs = some g) :
    g.Sublist (hull fs) := by
  rcases (checked_choice h).2.1 with rfl | rfl
  · exact units_sublist fs
  · exact List.Sublist.refl _

theorem checked_exact {fs : Phases} {g : CNF Nat} (h : checked fs = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  constructor
  · exact JointPhaseCover.covers_sound (p := (g,fs)) (checked_choice h).2.2 a
  · rintro ⟨f,hf,yes⟩
    have model := hull_from_phase (checked_choice h).1 hf yes
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r ((checked_sublist h).subset hr)

theorem checked_complete {fs : Phases} (small : fs.length ≤ 4) (wide : ∀ f ∈ fs, Binary f)
    {g : CNF Nat} (binary : Binary g) (representation : ∀ a : Nat → Bool,
      g.eval a = true ↔ ∃ f ∈ fs, f.eval a = true) : (checked fs).isSome = true := by
  have coversHull := (JointPhaseCover.covers_spec _ _ small hull_binary).mpr fun a yes =>
    (representation a).mp (hull_entails wide binary (fun f hf b hm => (representation b).mpr ⟨f,hf,hm⟩) yes)
  by_cases unitCover : covers (units fs,fs) = true <;>
    simp [checked,binary_gate.mpr wide,coversHull,unitCover]

theorem checked_iff_binary {fs : Phases} (small : fs.length ≤ 4) (wide : ∀ f ∈ fs, Binary f) :
    (checked fs).isSome = true ↔ ∃ g : CNF Nat, Binary g ∧ ∀ a : Nat → Bool,
      g.eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  refine ⟨fun yes => ?_,fun ⟨_,binary,rep⟩ => checked_complete small wide binary rep⟩
  cases result : checked fs with
  | none => simp [result] at yes
  | some g =>
    exact ⟨g,fun r hr => hull_binary r ((checked_sublist result).subset hr),checked_exact result⟩

end CanonicalResidual.JointPhaseHull

#print axioms CanonicalResidual.JointPhaseHull.checked_iff_binary
#print axioms CanonicalResidual.JointPhaseHull.candidates_length
