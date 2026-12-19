import ResidualJointPhaseHullNative
import ResidualBinaryBasis

/-! Prefer an exact binary summary when it fits the phase selector's projected clause cost. -/
namespace CanonicalResidual.JointPhaseHullPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input localRows outsideRows)

def choice (p : Input) : Option (CNF Nat) :=
  (JointPhaseHull.checked (JointPivot.pool p)).elim none fun g =>
    let basis := BinaryBasis.reduce g
    if basis.length ≤ JointPhaseSelection.cost p then some basis else none

def cost (p : Input) : Nat := (choice p).elim (JointPhaseSelection.cost p) List.length

def eligible (p : Input) : Bool := decide (cost p ≤ (localRows p).length)

def output (p : Input) : CNF Nat :=
  (choice p).elim (JointPhaseSelection.output p) fun g => outsideRows p ++ g.map List.dedup

theorem choice_spec {p : Input} {g : CNF Nat} (h : choice p = some g) :
    ∃ f, JointPhaseHull.checked (JointPivot.pool p) = some f ∧
      BinaryBasis.reduce f = g ∧ g.length ≤ JointPhaseSelection.cost p := by
  cases raw : JointPhaseHull.checked (JointPivot.pool p) with
  | none => simp [choice,raw] at h
  | some f =>
    by_cases fits : (BinaryBasis.reduce f).length ≤ JointPhaseSelection.cost p
    · have same : BinaryBasis.reduce f = g := by simpa [choice,raw,fits] using h
      exact ⟨f,rfl,same,same ▸ fits⟩
    · simp [choice,raw,fits] at h

theorem cost_le_previous (p : Input) : cost p ≤ JointPhaseSelection.cost p := by
  cases h : choice p with
  | none => simp [cost,h]
  | some g =>
    obtain ⟨_,_,_,bound⟩ := choice_spec h
    simpa [cost,h] using bound

theorem cost_le_basis {p : Input} {f : CNF Nat}
    (found : JointPhaseHull.checked (JointPivot.pool p) = some f) :
    cost p ≤ (BinaryBasis.reduce f).length := by
  by_cases fits : (BinaryBasis.reduce f).length ≤ JointPhaseSelection.cost p
  · simp [cost,choice,found,fits]
  · simpa [cost,choice,found,fits] using (Nat.le_of_lt (Nat.lt_of_not_ge fits))

theorem cost_le_unreduced {p : Input} {f : CNF Nat}
    (found : JointPhaseHull.checked (JointPivot.pool p) = some f) :
    cost p ≤ min f.length (JointPhaseSelection.cost p) :=
  le_min ((cost_le_basis found).trans (BinaryBasis.reduce_sublist f).length_le) (cost_le_previous p)

theorem accepts_previous (p : Input) (h : JointPhaseSelection.eligible p = true) : eligible p = true :=
  decide_eq_true ((cost_le_previous p).trans (of_decide_eq_true h))

theorem output_length (p : Input) : (output p).length = (outsideRows p).length + cost p := by
  cases h : choice p with
  | none => simpa [output,cost,h] using JointPhaseSelection.output_length p
  | some g => simp [output,cost,h]

theorem output_rows {p : Input} (yes : eligible p = true) : (output p).length ≤ p.1.length := by
  have partition := (List.filter_append_perm (PairProjection.touches p.2) p.1).length_eq
  change (localRows p ++ outsideRows p).length = p.1.length at partition
  rw [List.length_append] at partition
  have bound : cost p ≤ (localRows p).length := of_decide_eq_true yes
  rw [output_length]
  omega

theorem output_exact (p : Input) (a : Nat → Bool) :
    (output p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  cases h : choice p with
  | none => simpa [output,h] using JointPhaseSelection.output_exact p a
  | some g =>
    obtain ⟨f,checked,rfl,_⟩ := choice_spec h
    have clean : CNF.eval a ((BinaryBasis.reduce f).map List.dedup) = true ↔ (BinaryBasis.reduce f).eval a = true := by
      rw [CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
      simp only [Clause.eval_eq_true_iff,List.mem_dedup]
    have wide : BinaryBasis.Binary f := fun r hr =>
      JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist checked).subset hr)
    simp only [output,h,Option.elim_some]
    rw [CNF.eval_append,Bool.and_eq_true,clean,BinaryBasis.reduce_eval _ wide,JointPhaseHull.checked_exact checked,
      JointPivot.pool_eval,← Bool.and_eq_true,← CNF.eval_append]
    exact PairProjection.project_exact p a

theorem output_literals (p : Input) {l : Literal Nat} (found : l ∈ (output p).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2.1 ∧ l.1 ≠ p.2.2 := by
  cases h : choice p with
  | none =>
    exact JointPhaseSelection.output_literals p (by simpa [output,h] using found)
  | some g =>
    simp only [output,h,Option.elim_some] at found
    obtain ⟨r,hr,hit⟩ := List.mem_flatten.mp found
    rcases List.mem_append.mp hr with old | fresh
    · apply JointPhaseSelection.output_literals p
      exact List.mem_flatten.mpr ⟨r,List.mem_append_left _ old,hit⟩
    · obtain ⟨raw,member,rfl⟩ := List.mem_map.mp fresh
      obtain ⟨f,checked,rfl,_⟩ := choice_spec h
      have row := ((BinaryBasis.reduce_sublist f).trans (JointPhaseHull.checked_sublist checked)).subset member
      have name := JointPhaseHull.hull_literals row (List.mem_dedup.mp hit)
      obtain ⟨f,hf,seen⟩ := JointPhaseHull.vocabulary_spec.mp name
      exact JointPivot.pool_literals p hf seen

theorem output_row_subperm {initial : CNF Nat} {p : Input}
    (ancestry : ∀ r ∈ p.1, r.Subperm initial.flatten) :
    ∀ r ∈ output p, r.Subperm initial.flatten := by
  intro r hr
  have shape : ∃ g : CNF Nat, output p = outsideRows p ++ g.map List.dedup := by
    cases h : choice p with
    | none => exact ⟨JointPivot.emit (JointPhaseSelection.select p),by simp [output,h,JointPhaseSelection.output]⟩
    | some g => exact ⟨g,by simp [output,h]⟩
  rw [shape.choose_spec] at hr
  rcases List.mem_append.mp hr with old | fresh
  · exact ancestry r (List.mem_filter.mp old).1
  · have unique : r.Nodup := by
      obtain ⟨raw,_,rfl⟩ := List.mem_map.mp fresh
      exact List.nodup_dedup raw
    apply unique.subperm
    intro l hl
    have original := (output_literals p (List.mem_flatten.mpr ⟨r,shape.choose_spec.symm ▸ hr,hl⟩)).1
    obtain ⟨s,hs,hit⟩ := List.mem_flatten.mp original
    exact (ancestry s hs).subset hit

private abbrev encInput := PairProjection.encInput
private abbrev encRow := BatchBinary.encRow

set_option maxHeartbeats 700000 in
theorem choice_poly : ComputableInPolyTime choice encInput (encOption encCNF) := by
  let input := fst encInput encCNF
  let summary := BinaryBasis.reduce_poly.comp (snd encInput encCNF)
  let compare := unary_le' ((length_list encRow).comp summary) (JointPhaseSelection.cost_poly.comp input)
  have nonePoly : ComputableInPolyTime (fun _ : Input => (none : Option (CNF Nat))) encInput
      (encOption encCNF) := const none
  have select : ComputableInPolyTime
      (fun p : Input × CNF Nat => if (BinaryBasis.reduce p.2).length ≤ JointPhaseSelection.cost p.1
        then some (BinaryBasis.reduce p.2) else none)
      (encPair encInput encCNF) (encOption encCNF) := by
    apply (compare.ite ((optionSome encCNF).comp summary) (const none)).of_enc_eq
    intro p
    simp only [Function.comp_apply,decide_eq_true_eq]
  exact optionElimWithInput (body := fun p g =>
    if (BinaryBasis.reduce g).length ≤ JointPhaseSelection.cost p then some (BinaryBasis.reduce g) else none)
    (JointPhaseHull.checked_poly.comp JointPivot.pool_poly) nonePoly select

theorem cost_poly : ComputableInPolyTime cost encInput encUnary := by
  have size : ComputableInPolyTime (fun p : Input × CNF Nat => p.2.length)
      (encPair encInput encCNF) encUnary :=
    (length_list encRow).comp' (snd encInput encCNF)
  unfold cost
  exact optionElimWithInput (body := fun (_ : Input) (g : CNF Nat) => g.length)
    choice_poly JointPhaseSelection.cost_poly size

theorem eligible_poly : ComputableInPolyTime eligible encInput encBool :=
  unary_le' cost_poly ((length_list encRow).comp PairProjection.localRows_poly)

theorem output_poly : ComputableInPolyTime output encInput encCNF := by
  have cleaned : ComputableInPolyTime (fun g : CNF Nat => g.map List.dedup) encCNF encCNF :=
    map (AutarkyProfile.dedup_poly BatchBinary.encLit)
  exact optionElimWithInput (body := fun p g => outsideRows p ++ g.map List.dedup)
    choice_poly JointPhaseSelection.output_poly
    (listAppend' (PairProjection.outsideRows_poly.comp (fst encInput encCNF))
      (cleaned.comp (snd encInput encCNF)))

end CanonicalResidual.JointPhaseHullPivot

#print axioms CanonicalResidual.JointPhaseHullPivot.output_exact
#print axioms CanonicalResidual.JointPhaseHullPivot.output_row_subperm
#print axioms CanonicalResidual.JointPhaseHullPivot.output_poly
