import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedBoardBasisFixture

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis.OrderEffect

open SignedSharing (Form)
open Cslib.Logic.PL

set_option maxHeartbeats 600000

abbrev Row := Cslib.Logic.PL.Clause Nat

def arc (x y : Nat) : Row := [(x,false),(y,true)]

def grouped : CNF Nat := [arc 0 1,arc 1 2,arc 2 3,arc 3 4,arc 4 5,arc 5 0]

def alternating : CNF Nat := [arc 0 3,arc 3 1,arc 1 4,arc 4 2,arc 2 5,arc 5 0]

def allArcs : CNF Nat :=
  (List.range 6).flatMap fun x => ((List.range 6).filter (· != x)).map (arc x)

def before (retained : CNF Nat) : CNF Nat := allArcs.filter fun r => !retained.contains r

def ordered (retained : CNF Nat) : CNF Nat := before retained ++ retained

def uniform (a : Nat → Bool) : Prop := ∀ x ∈ List.range 6,a x = a 0

theorem arc_eval (a : Nat → Bool) (x y : Nat) :
    (arc x y).eval a = true ↔ a x = true → a y = true := by
  cases hx : a x <;> cases hy : a y <;>
    simp [arc,Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,Literal.eval,hx,hy]

private theorem allArcs_shape {r : Row} (used : r ∈ allArcs) :
    ∃ x < 6,∃ y < 6,r = arc x y := by
  obtain ⟨x,hx,present⟩ := List.mem_flatMap.mp used
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp present
  exact ⟨x,List.mem_range.mp hx,y,List.mem_range.mp (List.mem_filter.mp hy).1,rfl⟩

theorem allArcs_uniform (a : Nat → Bool) (equal : uniform a) : allArcs.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨x,hx,y,hy,rfl⟩ := allArcs_shape used
  exact (arc_eval ..).mpr (fun on => (equal y (List.mem_range.mpr hy)).trans
    ((equal x (List.mem_range.mpr hx)).symm.trans on))

private theorem uniform_six (a : Nat → Bool) : uniform a ↔
    a 1 = a 0 ∧ a 2 = a 0 ∧ a 3 = a 0 ∧ a 4 = a 0 ∧ a 5 = a 0 := by
  have numbers : List.range 6 = [0,1,2,3,4,5] := by decide
  simp [uniform,numbers]

theorem grouped_exact (a : Nat → Bool) : grouped.eval a = true ↔ uniform a := by
  rw [uniform_six]
  simp only [grouped,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true,arc_eval]
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    cases h₃ : a 3 <;> cases h₄ : a 4 <;> cases h₅ : a 5 <;>
    simp [h₀,h₁,h₂,h₃,h₄,h₅]

theorem alternating_exact (a : Nat → Bool) : alternating.eval a = true ↔ uniform a := by
  rw [uniform_six]
  simp only [alternating,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true,arc_eval]
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    cases h₃ : a 3 <;> cases h₄ : a 4 <;> cases h₅ : a 5 <;>
    simp [h₀,h₁,h₂,h₃,h₄,h₅]

private theorem trim_hd {first : Row} {tail retained : CNF Nat}
    (unique : ((first::tail) ++ retained).Nodup) :
    BinaryBasis.without ((first::tail) ++ retained) first = tail ++ retained := by
  have absent := (List.nodup_cons.mp unique).1
  change List.filter (fun q => !(q == first)) (first :: (tail ++ retained)) = _
  simp only [List.filter_cons,beq_self_eq_true,Bool.not_true,ite_false]
  exact List.filter_eq_self.mpr fun c used => by
    have other : c ≠ first := fun eq => absent (eq ▸ used)
    simp [other]

private theorem delete_prefix {pending retained : CNF Nat}
    (wide : BinaryBasis.Binary (pending ++ retained))
    (unique : (pending ++ retained).Nodup)
    (entailed : ∀ r ∈ pending, ∀ a : Nat → Bool,retained.eval a = true → r.eval a = true) :
    pending.foldl BinaryBasis.step (pending ++ retained) = retained := by
  induction pending with
  | nil => rfl
  | cons c rest ih =>
    have next : (rest ++ retained).Sublist ((c::rest) ++ retained) := .cons _ (.refl _)
    have remaining : BinaryBasis.Binary (rest ++ retained) := fun r hr => wide r (next.subset hr)
    have actual : BinaryBasis.step ((c::rest) ++ retained) c = rest ++ retained := by
      unfold BinaryBasis.step
      rw [trim_hd unique]
      have pass : JointPivot.implies (rest ++ retained,[c]) = true :=
        (JointPivot.implies_spec _ _ remaining).mpr fun a valid => by
          have model : retained.eval a = true := (Bool.and_eq_true_iff.mp
            ((CNF.eval_append ..).symm.trans valid)).2
          have lit := entailed c List.mem_cons_self a model
          simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,lit]
      rw [ite_eq_left pass]
    rw [List.foldl_cons,actual]
    exact ih remaining (next.nodup unique)
      (fun r used => entailed r (List.mem_cons_of_mem _ used))

private theorem keep_essential {checked keep : CNF Nat}
    (wide : BinaryBasis.Binary keep) (offered : checked ⊆ keep)
    (essential : ∀ r ∈ keep,∃ a : Nat → Bool,(BinaryBasis.without keep r).eval a = true ∧ r.eval a = false) :
    checked.foldl BinaryBasis.step keep = keep := by
  induction checked with
  | nil => rfl
  | cons r tail ih =>
    have stable : BinaryBasis.step keep r = keep := by
      unfold BinaryBasis.step
      apply ite_eq_right
      intro allowed
      obtain ⟨a,model,miss⟩ := essential r (offered List.mem_cons_self)
      have thin : BinaryBasis.Binary (BinaryBasis.without keep r) := fun q used =>
        wide q (BinaryBasis.mem_without.mp used).1
      have forced := (JointPivot.implies_spec _ _ thin).mp allowed a model
      simp [CNF.eval_cons,CNF.eval_nil,miss] at forced
    rw [List.foldl_cons,stable]
    exact ih (fun _ seen => offered (List.mem_cons_of_mem _ seen))

def source (r : Row) : Nat := (r.headD (0,false)).1

private theorem grouped_witness :
    ∀ c ∈ grouped,(BinaryBasis.without grouped c).eval (· == source c) = true ∧
      c.eval (· == source c) = false := by decide +kernel

private theorem alternating_witness :
    ∀ c ∈ alternating,(BinaryBasis.without alternating c).eval (· == source c) = true ∧
      c.eval (· == source c) = false := by decide +kernel

private theorem grouped_all : ∀ c ∈ grouped,c ∈ allArcs := by decide +kernel

private theorem alternating_all : ∀ c ∈ alternating,c ∈ allArcs := by decide +kernel

private theorem allArcs_in_order {keep : CNF Nat} (within : keep ⊆ allArcs) :
    ∀ c : Row,c ∈ ordered keep ↔ c ∈ allArcs := by
  intro c
  constructor
  · intro used
    exact (List.mem_append.mp used).elim (fun old => (List.mem_filter.mp old).1) (fun tail => within tail)
  · intro used
    by_cases inTail : c ∈ keep
    · exact List.mem_append_right _ inTail
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨used,by simp [inTail]⟩)

theorem same_input_clauses (c : Row) : c ∈ ordered grouped ↔ c ∈ ordered alternating :=
  (allArcs_in_order (fun c used => grouped_all c used) c).trans
    ((allArcs_in_order (fun c used => alternating_all c used) c).symm)

private theorem ordered_reduces {keep : CNF Nat} (unique : (ordered keep).Nodup)
    (wide : BinaryBasis.Binary (ordered keep)) (reaches : ∀ a : Nat → Bool,keep.eval a = true → uniform a)
    (essential : ∀ r ∈ keep,∃ a : Nat → Bool,(BinaryBasis.without keep r).eval a = true ∧ r.eval a = false) :
    BinaryBasis.reduce (ordered keep) = keep := by
  have remove : (before keep).foldl BinaryBasis.step (ordered keep) = keep := by
    exact delete_prefix wide unique (fun r used a yes =>
      (CNF.eval_eq_true_iff ..).mp (allArcs_uniform a (reaches a yes)) r (List.mem_filter.mp used).1)
  unfold BinaryBasis.reduce
  rw [List.dedup_eq_self.mpr unique]
  change ((before keep) ++ keep).foldl BinaryBasis.step (ordered keep) = keep
  rw [List.foldl_append,remove]
  exact keep_essential (fun r used => wide r (List.mem_append_right _ used)) (fun _ h => h) essential

theorem grouped_reduction : BinaryBasis.reduce (ordered grouped) = grouped :=
  ordered_reduces (by decide +kernel) (by decide +kernel)
    (fun a => (grouped_exact a).mp) (fun r used => ⟨_,grouped_witness r used⟩)

theorem alternating_reduction : BinaryBasis.reduce (ordered alternating) = alternating :=
  ordered_reduces (by decide +kernel) (by decide +kernel)
    (fun a => (alternating_exact a).mp) (fun r used => ⟨_,alternating_witness r used⟩)

def raw : Form := Fixture.rows

def groupedState : State := (grouped,raw)

def alternatingState : State := (alternating,raw)

theorem equal_models (a : Nat → Bool) : Model groupedState a ↔ Model alternatingState a := by
  unfold Model groupedState alternatingState
  exact and_congr ((grouped_exact a).trans (alternating_exact a).symm) Iff.rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.BoardBasis.OrderEffect
