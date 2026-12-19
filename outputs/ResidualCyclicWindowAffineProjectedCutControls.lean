import ResidualCyclicWindowAffineProjectedCutSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Eqn)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 4900000
set_option maxRecDepth 19500

def tie (x y : Nat) : CNF Nat := [[(x,false),(y,true)],[(x,true),(y,false)]]

def chain (start hops : Nat) : CNF Nat :=
  (List.range hops).flatMap fun i => tie (start+i) (start+i+1)

def arm (start hops : Nat) : CNF Nat :=
  chain start hops ++ [[(start+hops,true),(start+hops+1,true)]]

def exampleState (hops : Nat) : State :=
  let r := hops+2
  ([⟨[0,r],false⟩,⟨[hops+1,r+hops+1],false⟩],arm 0 hops ++ arm r hops)

def side (hops : Nat) : Names := List.range (hops+2)

private theorem tie_characterization (a : Nat → Bool) (x y : Nat) :
    (tie x y).eval a = true ↔ a x = a y := by
  cases xBit : a x <;> cases yBit : a y <;> simp [tie,Literal.eval,xBit,yBit]

private theorem chain_exact (start hops : Nat) (a : Nat → Bool) :
    (chain start hops).eval a = true ↔ ∀ i < hops,a (start+i) = a (start+i+1) := by
  constructor
  · intro good i hi
    apply (tie_characterization ..).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    exact (CNF.eval_eq_true_iff ..).mp good c (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hc⟩)
  · intro holds
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨i,hi,used⟩ := List.mem_flatMap.mp hc
    exact (CNF.eval_eq_true_iff ..).mp
      ((tie_characterization a (start+i) (start+i+1)).mpr (holds i (List.mem_range.mp hi))) c used

private theorem arm_exact (start hops : Nat) (a : Nat → Bool) :
    (arm start hops).eval a = true ↔
      (∀ i < hops,a (start+i) = a (start+i+1)) ∧ (a (start+hops) || a (start+hops+1)) = true := by
  simp only [arm,CNF.eval_append,Bool.and_eq_true,chain_exact,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,beq_true]

private theorem arm_width (start hops : Nat) (c : Clause Nat) (used : c ∈ arm start hops) : c.length ≤ 2 := by
  rcases List.mem_append.mp used with link | last
  · obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp link
    simp only [tie,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;> exact Nat.le_refl 2
  · obtain rfl := List.mem_singleton.mp last
    exact Nat.le_refl 2

theorem example_width (hops : Nat) (c : Clause Nat) (used : c ∈ (exampleState hops).2) : c.length ≤ 2 :=
  (List.mem_append.mp used).elim (arm_width 0 hops c) (arm_width (hops+2) hops c)

private theorem arm_scope {start hops : Nat} {c : Clause Nat} {l : Literal Nat}
    (used : c ∈ arm start hops) (member : l ∈ c) :
    start ≤ l.1 ∧ l.1 < start+hops+2 := by
  rcases List.mem_append.mp used with link | last
  · obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp link
    have small := List.mem_range.mp hi
    simp only [tie,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member <;>
      rcases member with rfl | rfl <;> dsimp <;> omega
  · obtain rfl := List.mem_singleton.mp last
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> dsimp <;> omega

theorem example_local (hops : Nat) : CutStream.LocalOn (TwoTerminal.localRows (exampleState hops).2 (side hops)) (side hops) := by
  intro v hv
  obtain ⟨c,hc,sign,lit⟩ := CNF.mem_vars.mp hv
  obtain ⟨used,l,hl,here⟩ := TwoTerminal.mem_local.mp hc
  rcases List.mem_append.mp used with left | right
  · exact List.mem_range.mpr (by simpa using (arm_scope left lit).2)
  · have present := List.mem_range.mp here
    have away := (arm_scope right hl).1
    omega

private theorem terminal_eq {a : Nat → Bool} {start hops : Nat}
    (edges : ∀ i < hops,a (start+i) = a (start+i+1)) : a start = a (start+hops) := by
  induction hops with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun i hi => edges i (by omega))).trans (edges n (by omega))

private theorem onPorts {hops v : Nat} (h : v ∈ XORSAT.labels (exampleState hops).1) :
    v = 0 ∨ v = hops+2 ∨ v = hops+1 ∨ v = (hops+2)+hops+1 := by
  obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp h
  change e ∈ ([⟨[0,hops+2],false⟩,⟨[hops+1,(hops+2)+hops+1],false⟩] : Rows) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · rcases List.mem_cons.mp hv with rfl | tail
    · exact .inl rfl
    · exact .inr (.inl (List.mem_singleton.mp tail))
  · exact .inr (.inr (by simpa using hv))

private theorem countLeft (hops : Nat) : (leftNames (exampleState hops).1 (side hops)).length ≤ 2 := by
  have distinct := (XORSAT.nodup_labels (exampleState hops).1).filter (side hops).contains
  have used : leftNames (exampleState hops).1 (side hops) ⊆ [0,hops+1] := by
    intro v hv
    obtain ⟨labels,inSide⟩ := List.mem_filter.mp hv
    have less := List.mem_range.mp (List.contains_iff_mem.mp inSide)
    rcases onPorts labels with rfl | rfl | rfl | rfl
    · simp
    · omega
    · simp
    · omega
  exact distinct.length_le_of_subset used

private theorem countRight (hops : Nat) : (rightNames (exampleState hops).1 (side hops)).length ≤ 2 := by
  have distinct := (XORSAT.nodup_labels (exampleState hops).1).filter (fun v => !(side hops).contains v)
  have used : rightNames (exampleState hops).1 (side hops) ⊆ [hops+2,(hops+2)+hops+1] := by
    intro v hv
    obtain ⟨labels,outside⟩ := List.mem_filter.mp hv
    have more : ¬ v < hops+2 := by simpa [side] using outside
    rcases onPorts labels with rfl | rfl | rfl | rfl
    · omega
    · simp
    · omega
    · simp
  exact distinct.length_le_of_subset used

private theorem arm_length (start hops : Nat) : (arm start hops).length = 2*hops+1 := by
  have constant (xs : List Nat) :
      (xs.flatMap fun i => tie (start+i) (start+i+1)).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons h t ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [tie,List.length_cons,List.length_nil]
      omega
  simp only [arm,chain,List.length_append,constant,List.length_range,List.length_singleton]

theorem family_before_after (hops : Nat) :
    (exampleState hops).2.length = 4*hops+2 ∧
    (trim (exampleState hops) (GuardImplicationTable.build (exampleState hops).2) (side hops)).2.length ≤ 42 := by
  constructor
  · change (arm 0 hops ++ arm (hops+2) hops).length = _
    rw [List.length_append,arm_length,arm_length]
    omega
  · have hl := countLeft hops
    have hr := countRight hops
    have sl := Nat.pow_le_pow_left hl 2
    have sr := Nat.pow_le_pow_left hr 2
    have bound := trim_length (exampleState hops) (side hops)
    omega

theorem retained_disjunctions (hops : Nat) (a : Nat → Bool) :
    (trim (exampleState hops) (GuardImplicationTable.build (exampleState hops).2) (side hops)).2.eval a = true ↔
      (a 0 || a (hops+1)) = true ∧ (a (hops+2) || a ((hops+2)+hops+1)) = true := by
  let r := hops+2
  rw [trim_body (exampleState hops) (example_width hops) (example_local hops)]
  have first : 0 ∈ XORSAT.labels (exampleState hops).1 :=
    XORSAT.mem_labels.mpr ⟨⟨[0,r],false⟩,by simp [exampleState,r],by simp⟩
  have second : r ∈ XORSAT.labels (exampleState hops).1 :=
    XORSAT.mem_labels.mpr ⟨⟨[0,r],false⟩,by simp [exampleState,r],by simp⟩
  have third : hops+1 ∈ XORSAT.labels (exampleState hops).1 :=
    XORSAT.mem_labels.mpr ⟨⟨[hops+1,r+hops+1],false⟩,by simp [exampleState,r],by simp⟩
  have fourth : r+hops+1 ∈ XORSAT.labels (exampleState hops).1 :=
    XORSAT.mem_labels.mpr ⟨⟨[hops+1,r+hops+1],false⟩,by simp [exampleState,r],by simp⟩
  constructor
  · rintro ⟨b,body,agrees⟩
    change (arm 0 hops ++ arm r hops).eval b = true at body
    rw [CNF.eval_append,Bool.and_eq_true,arm_exact,arm_exact] at body
    have left : b hops = b 0 := by simpa using (terminal_eq body.1.1).symm
    have right := (terminal_eq body.2.1).symm
    exact ⟨by simpa [left,agrees _ first,agrees _ third] using body.1.2,
      by simpa [right,agrees _ second,agrees _ fourth] using body.2.2⟩
  · rintro ⟨l,rr⟩
    let b (v : Nat) := if v ≤ hops then a 0 else if r ≤ v ∧ v ≤ r+hops then a r else a v
    have lo (i : Nat) (hi : i ≤ hops) : b i = a 0 := by simp [b,hi]
    have ro (i : Nat) (hi : i ≤ hops) : b (r+i) = a r := by
      have h₁ : ¬ r+i ≤ hops := by dsimp [r]; omega
      have h₂ : r ≤ r+i ∧ r+i ≤ r+hops := by omega
      simp [b,h₁,h₂]
    have outL : b (hops+1) = a (hops+1) := by simp [b,r]
    have outR : b (r+hops+1) = a (r+hops+1) := by
      have h₁ : ¬ r+hops+1 ≤ hops := by dsimp [r]; omega
      simp [b,h₁]
    refine ⟨b,?_,?_⟩
    · change (arm 0 hops ++ arm r hops).eval b = true
      rw [CNF.eval_append,Bool.and_eq_true,arm_exact,arm_exact]
      refine ⟨⟨fun i hi => ?_,?_⟩,⟨fun i hi => ?_,?_⟩⟩
      · simpa using (lo i (by omega)).trans (lo (i+1) (by omega)).symm
      · simpa [lo hops le_rfl,outL] using l
      · exact (ro i (by omega)).trans (ro (i+1) (by omega)).symm
      · simpa [ro hops le_rfl,outR] using rr
    · intro v hv
      rcases onPorts hv with rfl | eq | rfl | eq
      · exact lo 0 (by omega)
      · exact eq.symm ▸ (by simpa using ro 0 (by omega) : b r = a r)
      · exact outL
      · exact eq.symm ▸ outR


theorem family_projection_not_affine (hops : Nat) :
    ¬ ∃ es : Rows, ∀ a, es.Holds a ↔
      (trim (exampleState hops) (GuardImplicationTable.build (exampleState hops).2) (side hops)).2.eval a = true := by
  rintro ⟨es,represents⟩
  let x (v : Nat) : Bool := !(v == 0)
  let y (v : Nat) : Bool := !(v == hops+1)
  let z (_ : Nat) : Bool := true
  have nonzero : hops+1 ≠ 0 := by omega
  have diff : hops+2 ≠ hops+1 := by omega
  have hX := (represents x).mpr ((retained_disjunctions hops x).mpr (by simp [x,beq_eq_false_iff_ne.mpr nonzero]))
  have hY := (represents y).mpr ((retained_disjunctions hops y).mpr
    (by simp [y,beq_eq_false_iff_ne.mpr nonzero.symm,beq_eq_false_iff_ne.mpr diff]))
  have hZ := (represents z).mpr ((retained_disjunctions hops z).mpr (by simp [z]))
  have model := (represents _).mp (AffineWidthTwo.mix3 hX hY hZ)
  have read := ((retained_disjunctions hops _).mp model).1
  simp [x,y,z,beq_eq_false_iff_ne.mpr nonzero,beq_eq_false_iff_ne.mpr nonzero.symm,Bool.add_eq_xor] at read


#print axioms family_projection_not_affine
#print axioms example_width
#print axioms example_local
#print axioms family_before_after
#print axioms retained_disjunctions

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ProjectedCut.Controls
