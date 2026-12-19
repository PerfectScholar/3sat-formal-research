
import ResidualCyclicWindowRelativeBinaryArmTwoEdgePaths

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

def paths (f : CNF Nat) : Nat := 3*f.length

def pickRow (i : Nat) : AffineEquation Nat :=
  ⟨[left (3*i), left (3*i+1), left (3*i+2)],true⟩

def falseLink (k v : Nat) (l : Option (Literal Nat)) : AffineEquation Nat :=
  match l with
  | none => pin v true
  | some (w,s) => ⟨[v,sourceName k w],s⟩

def outsideBlock (k : Nat) (r : Clause Nat) (i : Nat) : Rows :=
  [pickRow i, falseLink k (right (3*i)) r[0]?, falseLink k (right (3*i+1)) r[1]?,
    falseLink k (right (3*i+2)) r[2]?]

def outside (f : CNF Nat) : Rows :=
  f.zipIdx.flatMap fun (r,i) => outsideBlock (size (paths f)) r i

def encode (f : CNF Nat) : State := assemble (paths f) (outside f)

def image (f : CNF Nat) : State := encode (ArmImage.source f)

private theorem block_width (k : Nat) (r : Clause Nat) (i : Nat) :
    ∀ e ∈ outsideBlock k r i, e.vars.length ≤ 3 := by
  have linkWidth (v : Nat) (l : Option (Literal Nat)) : (falseLink k v l).vars.length ≤ 3 := by
    rcases l with _ | ⟨_,_⟩ <;> simp [falseLink, pin]
  simp only [outsideBlock, List.forall_mem_cons, pickRow, List.length_cons, List.length_nil,
    List.not_mem_nil, Nat.reduceLeDiff, true_and, linkWidth]
  simp

theorem outside_width (f : CNF Nat) : ∀ e ∈ outside f, e.vars.length ≤ 3 := by
  intro e he
  obtain ⟨⟨r,i⟩, _, used⟩ := List.mem_flatMap.mp he
  exact block_width _ r i e used

private theorem seen_index {f : CNF Nat} {r : Clause Nat} {i : Nat} (seen : (r,i) ∈ f.zipIdx) :
    f[i]? = some r ∧ i < f.length := by
  have hit := List.mem_zipIdx_iff_getElem?.mp seen
  exact ⟨hit, (List.getElem?_eq_some_iff.mp hit).1⟩

private theorem exterior_block {f : CNF Nat} {r : Clause Nat} {i : Nat}
    (seen : (r,i) ∈ f.zipIdx) : Exterior (paths f) (outsideBlock (size (paths f)) r i) := by
  have ii := (seen_index seen).2
  have low (j : Nat) (hj : j < 3) : 3*i+j < paths f := by unfold paths; omega
  have good (j : Nat) (hj : j < 3) : ∀ v ∈
      (falseLink (size (paths f)) (right (3*i+j)) r[j]?).vars, v ∉ targetNames (size (paths f)) := by
    have guard := off_low (guard_lt (low j hj)).2.1
    cases hl : r[j]? with
    | none => simpa [falseLink, hl, pin] using guard
    | some l =>
      rcases l with ⟨w,s⟩
      simp only [falseLink, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp]
      exact ⟨guard, fun v hv => hv.symm ▸ off_source (paths f) w⟩
  intro e he v hv
  simp only [outsideBlock, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · simp only [pickRow, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact off_low (guard_lt (low 0 (by decide))).1
    · exact off_low (guard_lt (low 1 (by decide))).1
    · exact off_low (guard_lt (low 2 (by decide))).1
  · exact good 0 (by decide) v hv
  · exact good 1 (by decide) v hv
  · exact good 2 (by decide) v hv

theorem outside_exterior (f : CNF Nat) : Exterior (paths f) (outside f) := by
  intro e he
  obtain ⟨⟨r,i⟩, seen, used⟩ := List.mem_flatMap.mp he
  exact exterior_block seen e used

theorem falseLink_exact (k v : Nat) (l : Option (Literal Nat)) (a : Nat → Bool) :
    (falseLink k v l).Holds a ↔ a v = !(l.elim false (Literal.eval (a ∘ sourceName k))) := by
  cases l with
  | none => exact pin_exact ..
  | some l =>
    obtain ⟨w,s⟩ := l
    cases h : a v <;> cases hw : a (sourceName k w) <;> cases s <;>
      simp [falseLink, AffineEquation.Holds, Literal.eval, h, hw] <;> decide

private theorem outside_exact (f : CNF Nat) (a : Nat → Bool) :
    (outside f).Holds a ↔ ∀ r i, (r,i) ∈ f.zipIdx → (pickRow i).Holds a ∧
      ∀ j < 3, a (right (3*i+j)) = !(valueAt (a ∘ sourceName (size (paths f))) r j) := by
  simp only [outside, AffineSystem.Holds, List.forall_mem_flatMap, Prod.forall]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  simp only [outsideBlock, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    falseLink_exact, valueAt]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h0,h1,h2,_⟩ j hj
    have eq : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases eq with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), trivial⟩

private theorem select_sound {a : Nat → Bool} {r : Clause Nat} {j : Nat} (hj : j < 3) :
    selectAt a r j = true → valueAt a r j = true := by
  have eq : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases eq with rfl | rfl | rfl <;> simp [selectAt]

private theorem select_sum {a : Nat → Bool} {r : Clause Nat}
    (yes : (valueAt a r 0 || valueAt a r 1 || valueAt a r 2) = true) :
    ([selectAt a r 0,selectAt a r 1,selectAt a r 2] : List Bool).sum = true := by
  cases h0 : valueAt a r 0 <;> cases h1 : valueAt a r 1 <;> cases h2 : valueAt a r 2 <;>
    simp [h0, h1, h2] at yes <;> simp [selectAt, h0, h1, h2] <;> decide

private def fill (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < 2 then false
  else if v < size (paths f) then
    let path := (v-2)/3
    let row := f[path/3]?.getD []
    if (v-2)%3 = 0 then selectAt a row (path%3)
    else if (v-2)%3 = 1 then !(valueAt a row (path%3))
    else false
  else a (v-2*size (paths f))

private theorem fill_decodes (f : CNF Nat) (a : Nat → Bool) :
    fill f a ∘ sourceName (size (paths f)) = a := by
  funext v
  have h0 : ¬ 2*size (paths f)+v < 2 := by unfold size; omega
  have h1 : ¬ 2*size (paths f)+v < size (paths f) := by omega
  simp [fill, sourceName, h0, h1]

private theorem fill_left {f : CNF Nat} {a : Nat → Bool} {r : Clause Nat} {i j : Nat}
    (seen : (r,i) ∈ f.zipIdx) (hj : j < 3) :
    fill f a (left (3*i+j)) = selectAt a r j := by
  obtain ⟨atI, hi⟩ := seen_index seen
  have small : 3*i+j < paths f := by unfold paths; omega
  have low := (guard_lt small).1
  have front : ¬ left (3*i+j) < 2 := by unfold left; omega
  have d : (left (3*i+j)-2)/3 = 3*i+j := by unfold left; omega
  have rem : (left (3*i+j)-2)%3 = 0 := by unfold left; omega
  have ix : (3*i+j)/3 = i := by omega
  have jx : (3*i+j)%3 = j := by omega
  simp [fill, front, low, d, rem, ix, jx, atI]

private theorem fill_right {f : CNF Nat} {a : Nat → Bool} {r : Clause Nat} {i j : Nat}
    (seen : (r,i) ∈ f.zipIdx) (hj : j < 3) :
    fill f a (right (3*i+j)) = !(valueAt a r j) := by
  obtain ⟨atI, hi⟩ := seen_index seen
  have small : 3*i+j < paths f := by unfold paths; omega
  have low := (guard_lt small).2.1
  have front : ¬ right (3*i+j) < 2 := by unfold right; omega
  have d : (right (3*i+j)-2)/3 = 3*i+j := by unfold right; omega
  have rem : (right (3*i+j)-2)%3 = 1 := by unfold right; omega
  have ix : (3*i+j)/3 = i := by omega
  have jx : (3*i+j)%3 = j := by omega
  simp [fill, front, low, d, rem, ix, jx, atI]

private theorem fill_quiet (f : CNF Nat) (a : Nat → Bool) : (quiet (paths f)).Holds (fill f a) := by
  refine (quiet_exact ..).mpr ⟨by simp [fill], by simp [fill], ?_⟩
  intro i hi
  have low := (guard_lt hi).2.2
  have front : ¬ middle i < 2 := by unfold middle; omega
  have rem : (middle i-2)%3 = 2 := by unfold middle; omega
  simp [fill, front, low, rem]

private theorem fill_outer {f : CNF Nat} {a : Nat → Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (yes : f.eval a = true) : (outside f).Holds (fill f a) := by
  apply (outside_exact f (fill f a)).mpr
  intro r i seen
  refine ⟨?_, ?_⟩
  · have used := List.fst_mem_of_mem_zipIdx seen
    have accepted := (CNF.eval_eq_true_iff ..).mp yes r used
    rw [eval_three a r (width r used)] at accepted
    change ([fill f a (left (3*i)), fill f a (left (3*i+1)),
      fill f a (left (3*i+2))] : List Bool).sum = true
    rw [show 3*i = 3*i+0 from rfl, fill_left seen (by decide : 0 < 3),
      fill_left seen (by decide : 1 < 3), fill_left seen (by decide : 2 < 3)]
    exact select_sum accepted
  · intro j hj
    rw [fill_right seen hj, fill_decodes]

private theorem fill_separates (f : CNF Nat) (a : Nat → Bool) : Separate (paths f) (fill f a) := by
  intro p hp both
  let i := p/3
  let j := p%3
  have hi : i < f.length := by unfold paths at hp; dsimp [i]; omega
  have hj : j < 3 := Nat.mod_lt _ (by decide)
  have loc : p = 3*i+j := by dsimp [i,j]; omega
  have seen : (f[i],i) ∈ f.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩)
  rw [loc, fill_left seen hj, fill_right seen hj] at both
  simp [select_sound hj both.1] at both

private theorem source_holds {f : CNF Nat} {b : Nat → Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (out : (outside f).Holds b) (seps : Separate (paths f) b) :
    f.eval (b ∘ sourceName (size (paths f))) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i, seen⟩ : ∃ i, (r,i) ∈ f.zipIdx := by
    have pre : r ∈ f.zipIdx.map Prod.fst := by simpa using used
    obtain ⟨⟨s,i⟩, hs, eq⟩ := List.mem_map.mp pre
    exact ⟨i, eq ▸ hs⟩
  obtain ⟨odd, guards⟩ := (outside_exact f b).mp out r i seen
  have hi := (seen_index seen).2
  rw [eval_three _ _ (width r used)]
  by_contra no
  have rest : ¬ valueAt (b ∘ sourceName (size (paths f))) r 0 = true ∧
      ¬ valueAt (b ∘ sourceName (size (paths f))) r 1 = true ∧
      ¬ valueAt (b ∘ sourceName (size (paths f))) r 2 = true := by
    simpa only [Bool.or_eq_true, not_or, and_assoc] using no
  have off (j : Nat) (hj : j < 3) (invalid : ¬ valueAt (b ∘ sourceName (size (paths f))) r j = true) :
      b (left (3*i+j)) = false := by
    apply Bool.eq_false_iff.mpr
    intro one
    have within : 3*i+j < paths f := by unfold paths; omega
    have lit : valueAt (b ∘ sourceName (size (paths f))) r j = false := Bool.eq_false_iff.mpr invalid
    have two : b (right (3*i+j)) = true := by simpa [lit] using guards j hj
    exact seps (3*i+j) within ⟨one,two⟩
  have a0 := off 0 (by decide) rest.1
  have a1 := off 1 (by decide) rest.2.1
  have a2 := off 2 (by decide) rest.2.2
  change ([b (left (3*i+0)),b (left (3*i+1)),b (left (3*i+2))] : List Bool).sum = true at odd
  rw [a0, a1, a2] at odd
  exact Bool.noConfusion odd

theorem encode_projection {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (∃ b, b ∘ sourceName (size (paths f)) = a ∧
      (encode f).1.Holds b ∧ (encode f).2.eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b, back, h, sat⟩
    have self : Cofactor.AgreesOutside (targetNames (size (paths f))) b b := fun _ _ => rfl
    obtain ⟨outer, sep⟩ := (projection (outside_exterior f) b).mpr ⟨b, self, h, sat⟩
    rw [← back]
    exact source_holds width ((holds_append ..).mp outer).1 sep
  · intro yes
    have ext : (outside f ++ quiet (paths f) : Rows).Holds (fill f a) :=
      (holds_append ..).mpr ⟨fill_outer width yes, fill_quiet f a⟩
    obtain ⟨b, off, rows, sat⟩ := (projection (outside_exterior f) (fill f a)).mp
      ⟨ext, fill_separates f a⟩
    refine ⟨b, ?_, rows, sat⟩
    rw [← fill_decodes f a]
    funext v
    exact off _ (off_source _ _)

theorem encode_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    Satisfiable (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b, h, sat⟩
    exact ⟨_, (encode_projection width _).mp ⟨b, rfl, h, sat⟩⟩
  · rintro ⟨a, yes⟩
    obtain ⟨b, _, h, sat⟩ := (encode_projection width _).mpr yes
    exact ⟨b, h, sat⟩

theorem image_exact (f : CNF Nat) : Satisfiable (image f) ↔ f ∈ ThreeSAT :=
  (encode_sat (ArmImage.source_width f)).trans (ArmImage.source_exact f)

theorem image_arm_count (f : CNF Nat) :
    (image f).2.length = 9*(ArmImage.source f).length+2 := by
  simp [image, encode, assemble, board, size, paths]
  omega

#print axioms outside_width
#print axioms outside_exterior
#print axioms encode_projection
#print axioms image_exact
#print axioms image_arm_count

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths
