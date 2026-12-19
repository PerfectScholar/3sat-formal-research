import ResidualCyclicWindowRelativeBinaryArmErasure
import ResidualCyclicWindowRelativeBinaryArmImageNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 13000
set_option maxHeartbeats 2300000

def easy (k : Nat) : State := ([⟨[k,k+1],false⟩],board k)

theorem easy_saturates {k : Nat} (existsTwo : 2 ≤ k) : saturation k (easy k).1 = true := by
  apply (saturation_exact k _).mpr
  intro a _
  let b (v : Nat) := if v ∈ targetNames k then true else a v
  have h0 : k ∈ targetNames k := (targetNames_exact k k).mpr (by omega)
  have h1 : k+1 ∈ targetNames k := (targetNames_exact k (k+1)).mpr (by omega)
  refine ⟨b,fun v off => ite_eq_right off,?_ ,(targetRows_exact k b).mpr fun v hv => ite_eq_left hv⟩
  intro e used
  obtain rfl := List.mem_singleton.mp used
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,b,ite_eq_left h0,ite_eq_left h1]
  decide +kernel

theorem easy_decides {k : Nat} (existsTwo : 2 ≤ k) : attempt (easy k) = some true := by
  have size : (board k).length = k := by simp [board]
  have yes : XORSAT.solve (easy k).1 = true := by
    apply (XORSAT.solve_eq_true_iff _).mpr
    refine ⟨fun _ => false,?_⟩
    intro e used
    obtain rfl := List.mem_singleton.mp used
    simp only [AffineEquation.Holds,List.map_cons,List.map_nil]
    decide +kernel
  unfold attempt
  change (if board k = board (board k).length then
    if saturation (board k).length (easy k).1 then some (XORSAT.solve (easy k).1) else none else none) = _
  rw [size]
  simp [easy_saturates existsTwo,yes]

def sourceFixture (agrees : Bool) : CNF Nat :=
  [[(100,true),(100,true),(100,true)],[(100,agrees),(100,agrees),(100,agrees)]]

private theorem fixture_width (agrees : Bool) : ∀ r ∈ sourceFixture agrees,r.length ≤ 3 := by
  intro r hr
  rcases List.mem_pair.mp hr with rfl | rfl <;> simp

theorem fixture_sat : Satisfiable (encode (sourceFixture true)) := by
  apply (encode_sat (fixture_width true)).mpr
  exact ⟨fun _ => true,by decide +kernel⟩

theorem fixture_unsat : ¬ Satisfiable (encode (sourceFixture false)) := by
  rw [encode_sat (fixture_width false)]
  rintro ⟨a,model⟩
  cases h : a 100 <;> simp [sourceFixture,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model

theorem fixture_same_ordinary :
    (encode (sourceFixture false)).2 = (encode (sourceFixture true)).2 ∧
      (encode (sourceFixture true)).2 = (easy 6).2 := by
  exact ⟨rfl,rfl⟩

/-- The affine part alone accepts every assignment of the original source bits. -/
theorem affine_source_surjective (f : CNF Nat) (a : Nat → Bool) :
    ∃ b,(affine f).Holds b ∧ b ∘ sourceName (slots f) = a := by
  let b (v : Nat) : Bool :=
    if v < slots f then v % 3 == 0
    else if v < 2*slots f then valueAt a (rowAt f (v-slots f)) ((v-slots f)%3)
    else a (v-2*slots f)
  have sourceRead : b ∘ sourceName (slots f) = a := by
    funext v
    simp only [b,sourceName,Function.comp_apply]
    have h0 : ¬ 2*slots f+v < slots f := by omega
    have h1 : ¬ 2*slots f+v < 2*slots f := by omega
    simp [h0,h1]
  refine ⟨b,(affine_holds f b).mpr ?_,sourceRead⟩
  intro r i used
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)).1
  have seen (j : Nat) (hj : j < 3) : 3*i+j < slots f := by unfold slots; omega
  have readBit (j : Nat) (hj : j < 3) : b (3*i+j) = (j == 0) := by
    have rem : (3*i+j)%3 = j := by omega
    simp [b,seen j hj,rem]
  have bit0 := readBit 0 (by decide)
  simp only [Nat.add_zero] at bit0
  refine ⟨?_,fun j hj => ?_⟩
  · simp only [parityRow,AffineEquation.Holds,List.map_cons,List.map_nil,
      bit0,readBit 1 (by decide),readBit 2 (by decide)]
    decide +kernel
  · rw [link_holds,sourceRead]
    have diff : slots f + (3*i+j)-slots f = 3*i+j := by omega
    have high : ¬ slots f+(3*i+j) < slots f := by omega
    have below : slots f+(3*i+j) < 2*slots f := by have z := seen j hj; omega
    have div : (3*i+j)/3 = i := by omega
    have mod : (3*i+j)%3 = j := by omega
    simp [b,high,below,diff,div,mod,rowAt,List.mem_zipIdx_iff_getElem?.mp used,valueAt]

/-- All-target erasure rejects every nonempty encoding in the hard family. -/
theorem encoded_not_saturated {r : Clause Nat} {rs : CNF Nat} :
    saturation (slots (r :: rs)) (affine (r :: rs)) = false := by
  let f : CNF Nat := r :: rs
  let k := slots f
  let a (_ : Nat) : Bool := (r[0]?).elim false (fun l => !l.2)
  have bad : valueAt a r 0 = false := by
    unfold valueAt
    cases h : r[0]? with
    | none => rfl
    | some l =>
      obtain ⟨v,s⟩ := l
      cases s <;> simp [a,h,Literal.eval]
  have lead : (r,0) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
  have kpos : 0 < k := by simp [k,slots,f]
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨x,g,src⟩ := affine_source_surjective f a
  obtain ⟨y,agree,rows,pins⟩ := (saturation_exact k (affine f)).mp yes x g
  have copied : y ∘ sourceName k = a := by
    funext v
    have off : sourceName k v ∉ targetNames k := by
      rw [targetNames_exact]
      unfold sourceName
      omega
    exact (agree (sourceName k v) off).trans (congrFun src v)
  have copy0 := ((affine_holds f y).mp rows r 0 lead).2 0 (by decide)
  have linked := (link_holds k (3*0+0) r[0]? y).mp copy0
  change y k = valueAt (y ∘ sourceName k) r 0 at linked
  rw [copied,bad] at linked
  exact Bool.false_ne_true (linked.symm.trans ((targetRows_exact k y).mp pins k
    ((targetNames_exact k k).mpr (by omega))))

#eval ([6,32] : List Nat).map fun k => (k,saturation k (easy k).1,attempt (easy k))
#eval ([true,false] : List Bool).map fun agree =>
  let s := image (sourceFixture agree)
  (agree,s.2.length,s.1.length,saturation s.2.length s.1,attempt s,solveMixed 0 s)

#print axioms affine_source_surjective
#print axioms encoded_not_saturated
#print axioms easy_saturates
#print axioms easy_decides
#print axioms fixture_sat
#print axioms fixture_unsat
#print axioms fixture_same_ordinary

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.Controls
