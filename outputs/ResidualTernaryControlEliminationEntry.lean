import ResidualTernaryControlEliminationNative

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination

open Cslib.Logic.PL Cslib.Complexity
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact legalize_valid)

def groups (f : Input) : List Nat := (f.map fun r => r.2.1).dedup

def groupRows (f : Input) (g : Nat) : Input := f.filter fun r => r.2.1 == g

def blockFor (f : Input) (g : Nat) : Block :=
  (specialize (groupRows f g) (fun _ => false),specialize (groupRows f g) (fun _ => true))

def load (f : Input) : State := (Context.binary f,((groups f).map (blockFor f)).dedup)

theorem load_checked (f : Input) : CheckedInput (load f) := by
  refine ⟨Context.binary_width f,?_⟩
  intro b used
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact ⟨specialize_width (groupRows f g) (fun _ => false),specialize_width (groupRows f g) (fun _ => true)⟩

private theorem group_phase (f : Input) (g : Nat) (a : Assignment) (bit : Bool) :
    (specialize (groupRows f g) (fun _ => bit)).eval a = true ↔
      ∀ r ∈ f, r.2.1 = g → allowed (value a r.1) (bit ^^ r.2.2) = true := by
  rw [specialize_exact]
  simp only [groupRows,List.forall_mem_filter,beq_iff_eq]

theorem load_exact (f : Input) (a : Assignment) :
    Holds (load f) a ↔ (Context.binary f).eval a = true ∧ ∃ control, (specialize f control).eval a = true := by
  change (_ ∧ ∀ b ∈ ((groups f).map (blockFor f)).dedup, _) ↔ _
  simp only [List.mem_dedup,List.forall_mem_map]
  apply and_congr_right
  intro _
  constructor
  · intro all
    let choose (g : Nat) := (blockFor f g).2.eval a
    refine ⟨choose,(specialize_exact ..).mpr ?_⟩
    intro r hr
    have used : r.2.1 ∈ groups f := List.mem_dedup.mpr (List.mem_map_of_mem hr)
    have coverage := all r.2.1 used
    cases eq : choose r.2.1
    · have bad : (blockFor f r.2.1).2.eval a ≠ true := Bool.eq_false_iff.mp eq
      have old := coverage.resolve_right bad
      exact (group_phase f r.2.1 a false).mp old r hr rfl
    · exact (group_phase f r.2.1 a true).mp eq r hr rfl
  · rintro ⟨ctl,yes⟩ g _
    have together := (specialize_exact f a ctl).mp yes
    have phase : (specialize (groupRows f g) (fun _ => ctl g)).eval a = true := by
      apply (group_phase ..).mpr
      intro r hr h
      simpa only [h] using together r hr
    unfold Model blockFor
    cases h : ctl g
    · exact Or.inl (by rwa [h] at phase)
    · exact Or.inr (by rwa [h] at phase)

def prepare (f : CNF Nat) : State := load (attach (legalize f))

theorem prepare_exact (f : CNF Nat) (a : Assignment) :
    Holds (prepare f) a ↔ (legalize f).eval a = true := by
  let h := attach (legalize f)
  change Holds (load h) a ↔ _
  rw [load_exact,safe_projection h (attach_safe _),attach_eval _ (legalize_valid f)]
  refine ⟨And.right,fun yes => ⟨?_,yes⟩⟩
  apply Context.binary_entailed
  rwa [attach_eval _ (legalize_valid f)]

def choosePhase (b : Block) (bit : Bool) : CNF Nat := if bit then b.2 else b.1

def wordFormula (s : State) (w : List Bool) : CNF Nat :=
  s.1 ++ s.2.zipIdx.flatMap fun p => choosePhase p.1 (w.getD p.2 false)

private theorem word_eval (s : State) (w : List Bool) (a : Assignment) :
    (wordFormula s w).eval a = true ↔ s.1.eval a = true ∧
      ∀ p ∈ s.2.zipIdx, (choosePhase p.1 (w.getD p.2 false)).eval a = true := by
  rw [wordFormula,CNF.eval_append,Bool.and_eq_true]
  simp only [CNF.eval_eq_true_iff,List.forall_mem_flatMap]

private theorem indexed_of_mem {bs : List Block} {b : Block} (used : b ∈ bs) :
    ∃ i, (b,i) ∈ bs.zipIdx := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
  have slot : i < bs.zipIdx.length := by simpa using hi
  exact ⟨i,by simpa using List.getElem_mem slot⟩

private theorem indexed_mem {bs : List Block} {p : Block × Nat} (used : p ∈ bs.zipIdx) : p.1 ∈ bs := by
  obtain ⟨hi,read⟩ := List.mem_zipIdx' used
  exact read.symm ▸ List.getElem_mem hi

theorem word_width {s : State} (valid : CheckedInput s) (w : List Bool) : SemanticJointPivot.Binary (wordFormula s w) := by
  intro r hr
  rcases List.mem_append.mp hr with first | extra
  · exact valid.1 r first
  · obtain ⟨p,hp,local'⟩ := List.mem_flatMap.mp extra
    have widths := valid.2 p.1 (indexed_mem hp)
    cases h : w.getD p.2 false
    · exact widths.1 r (by simpa only [choosePhase,h,Bool.false_eq_true,ite_false] using local')
    · exact widths.2 r (by simpa only [choosePhase,h,ite_true] using local')

def decideWords (s : State) : Bool := (bitWords s.2.length).any fun w => TwoSAT.solve (wordFormula s w)

theorem words_exact {s : State} (valid : CheckedInput s) : decideWords s = true ↔ ∃ a, Holds s a := by
  simp only [decideWords,List.any_eq_true,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  constructor
  · rintro ⟨w,_,_,a,given⟩
    have h := (word_eval s w a).mp given
    refine ⟨a,h.1,fun b hb => ?_⟩
    obtain ⟨i,hi⟩ := indexed_of_mem hb
    have accepted := h.2 (b,i) hi
    cases bit : w.getD i false
    · exact Or.inl (by simpa only [choosePhase,bit,Bool.false_eq_true,ite_false] using accepted)
    · exact Or.inr (by simpa only [choosePhase,bit,ite_true] using accepted)
  · rintro ⟨a,base,all⟩
    let w := s.2.map (fun b => b.2.eval a)
    refine ⟨w,(mem_bitWords ..).mpr (by simp [w]),word_width valid w,a,(word_eval ..).mpr ⟨base,?_⟩⟩
    intro p hp
    obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
    have si : p.2 < w.length := by simpa [w] using hi
    have bit : w.getD p.2 false = p.1.2.eval a := by
      rw [List.getD_eq_getElem _ _ si]
      simp only [w,List.getElem_map,eq]
    rw [bit]
    cases on : p.1.2.eval a
    · have first := (all p.1 (indexed_mem hp)).resolve_right (Bool.eq_false_iff.mp on)
      simpa only [choosePhase,Bool.false_eq_true,ite_false] using first
    · exact on

def finish (k : Nat) (s : State) : Option Bool :=
  if TwoSAT.solve s.1 then
    if s.2.length ≤ k then some (decideWords s) else none
  else some false

theorem finish_exact (k : Nat) {s : State} (valid : CheckedInput s) {b : Bool}
    (found : finish k s = some b) : b = true ↔ ∃ a, Holds s a := by
  by_cases base : TwoSAT.solve s.1 = true
  · rw [finish,ite_eq_left base] at found
    by_cases fits : s.2.length ≤ k
    · rw [ite_eq_left fits] at found
      rw [← Option.some.inj found,words_exact valid]
    · rw [ite_eq_right fits] at found
      cases found
  · rw [finish,ite_eq_right base] at found
    rw [← Option.some.inj found]
    constructor
    · intro h
      cases h
    · rintro ⟨a,ha⟩
      exact (base ((TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨valid.1,a,ha.1⟩))).elim

theorem close_checked {s : State} (valid : CheckedInput s) : CheckedInput (close s) := by
  have run : Reach s (close s) := rounds_reach s s.2.length
  exact ⟨reach_binary run valid.1,fun b hb => valid.2 b ((reach_sublist run).subset hb)⟩

def attempt (k : Nat) (f : CNF Nat) : Option Bool := finish k (close (prepare f))

theorem attempt_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : attempt k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have valid : CheckedInput (prepare f) := load_checked _
  exact (finish_exact k (close_checked valid) found).trans
    ((exists_congr fun a => (reach_holds (rounds_reach (prepare f) (prepare f).2.length) a).trans
      (prepare_exact f a)).trans (legalize_exact f))

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool := (attempt k f).orElse fun _ => Context.decideCNF k f

theorem decideCNF_exact (k : Nat) (f : CNF Nat) {b : Bool} (found : decideCNF k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases h : attempt k f with
  | none => exact Context.decideCNF_exact k f (by simpa [decideCNF,h] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,h] using found
    subst c
    exact attempt_exact k f h

theorem decideCNF_retains (k : Nat) (f : CNF Nat) {b : Bool} (found : Context.decideCNF k f = some b) :
    decideCNF k f = some b := by
  cases h : attempt k f with
  | none => simpa [decideCNF,h] using found
  | some c =>
    have eq : c = b := Bool.eq_iff_iff.mpr ((attempt_exact k f h).trans (Context.decideCNF_exact k f found).symm)
    simp [decideCNF,h,eq]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination
