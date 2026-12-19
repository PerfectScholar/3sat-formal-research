import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev ReachBudget := Nat × Nat
abbrev ReachState := Option (List Int)

def boundedExtend (b : ReachBudget) (st : ReachState) (w : Int) : ReachState :=
  st.bind fun xs =>
    let ys := extendValues w xs
    if decide (ys.length ≤ b.1) && ys.all (fun x => decide (x.natAbs ≤ b.2)) then some ys else none

def boundedValues (p : ReachBudget × List Int) : ReachState :=
  p.2.foldr (fun w st => boundedExtend p.1 st w) (if 1 ≤ p.1.1 then some [0] else none)

theorem bounded_values_exact (b : ReachBudget) (ws : List Int) (limit : fieldLimit ws ≤ b.2) :
    boundedValues (b,ws)=cappedValues b.1 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have lower : fieldLimit ws ≤ b.2 := by have h : fieldLimit (w::ws)=w.natAbs+fieldLimit ws := rfl; omega
    unfold boundedValues at ih ⊢
    rw [List.foldr_cons,ih lower,cappedValues]
    rw [capped_values_exact]
    by_cases h : (fieldValues ws).length ≤ b.1
    · rw [ite_eq_left h]
      have all : ∀ x ∈ extendValues w (fieldValues ws), x.natAbs≤b.2 := by
        intro x hx
        have bound := values_bound (w::ws) hx
        exact bound.trans limit
      simp [boundedExtend,cappedExtend]
      by_cases small : (extendValues w (fieldValues ws)).length ≤ b.1
      · rw [ite_eq_left ⟨small,all⟩,ite_eq_left small]
      · rw [ite_eq_right (fun h => small h.1),ite_eq_right small]
    · rw [ite_eq_right h]
      rfl

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encPair U N
private abbrev O := encOption Is
private abbrev P := encPair B Is
private abbrev S := encPair (encPair B O) I
private abbrev D := encPair N N
private abbrev Ds := encList D
private abbrev R := encPair Ds Is

theorem extend_values_poly :
    ComputableInPolyTime (fun p : Int × List Int => extendValues p.1 p.2) (encPair I Is) Is := by
  let A := encPair I Is
  let w := (fst A I).fst'
  let x := snd A I
  let plus := mapWithInput (f := fun (p : Int × List Int) x => x+p.1) (snd I Is) (intBin_add' x w)
  let minus := mapWithInput (f := fun (p : Int × List Int) x => x-p.1) (snd I Is) (intBin_sub' x w)
  exact (CanonicalResidual.AutarkyProfile.dedup_poly I).comp (listAppend' (listAppend' (snd I Is) plus) minus)

theorem bounded_extend_poly :
    ComputableInPolyTime (fun p : (ReachBudget × ReachState) × Int => boundedExtend p.1.1 p.1.2 p.2) S O := by
  let ctx := fst S Is
  let xs := snd S Is
  let b := ctx.fst'.fst'
  let ys := extend_values_poly.comp (ctx.snd'.prod xs)
  let lim := ((fst (encPair S Is) I).fst').fst'.fst'.snd'
  have every := allWithInput (test := fun (p : ((ReachBudget × ReachState) × Int) × List Int) (x : Int) =>
      decide (x.natAbs ≤ p.1.1.1.2))
    ys (binary_le' (intBin_natAbs.comp (snd (encPair S Is) I)) lim)
  let small := unary_le' ((length_list I).comp ys) b.fst'
  let pass := bool_and' small every
  let body := pass.ite ((optionSome Is).comp ys) (const none)
  exact (optionElimWithInput (body := fun p xs =>
      let ys := extendValues p.2 xs
      if decide (ys.length ≤ p.1.1.1) && ys.all (fun x => decide (x.natAbs ≤ p.1.1.2)) then some ys else none)
    (fst (encPair B O) I).snd' (const none) body).of_enc_eq (fun p => by cases p.1.2 <;> simp [boundedExtend])

private def stateBound (n : Nat) : Nat := n*(2*(n+1)+1)+1

private theorem state_bound_poly : PolyBounded (fun p : ReachBudget × List Int => (P p).length)
    (fun p => stateBound (P p).length) := by
  unfold stateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1))).add (.const 1)

private theorem bounded_step_growth (p : ReachBudget × List Int) (st : ReachState) (w : Int) (_ : w ∈ p.2.reverse) :
    (O (boundedExtend p.1 st w)).length ≤ (O st).length+stateBound (P p).length := by
  let n := (P p).length
  have cap : p.1.1 ≤ n := by
    have h := (length_le_encPair_left U N p.1).trans (length_le_encPair_left B Is p)
    change p.1.1 ≤ (P p).length
    simpa only [encUnary_apply,List.length_replicate] using h
  have limit : (N p.1.2).length ≤ n :=
    (length_le_encPair_right U N p.1).trans (length_le_encPair_left B Is p)
  cases st with
  | none => simp [boundedExtend,encOption_none]
  | some xs =>
    change (O (if decide ((extendValues w xs).length ≤ p.1.1) &&
          (extendValues w xs).all (fun x => decide (x.natAbs ≤ p.1.2))
        then some (extendValues w xs) else none)).length ≤ _
    split
    next pass =>
      let ys := extendValues w xs
      have h : ys.length ≤ p.1.1 ∧ ∀ x ∈ ys, x.natAbs ≤ p.1.2 := by
        simpa [ys,Bool.and_eq_true,List.all_eq_true] using pass
      have width (x : Int) (hx : x ∈ ys) : (I x).length ≤ n+1 := by
        have le := (length_encNat_mono (h.2 x hx)).trans limit
        rw [length_encNat_eq_size] at le
        rw [length_encIntBin]
        omega
      have listSize := (length_encList_le I ys width).trans
        (Nat.mul_le_mul_right _ (h.1.trans cap))
      change (Is ys).length ≤ n*(2*(n+1)+1) at listSize
      rw [encOption_some,List.length_cons]
      change (Is ys).length+1 ≤ (O (some xs)).length+stateBound n
      unfold stateBound
      omega
    next =>
      simp only [encOption_none,List.length_nil]
      omega

theorem bounded_values_poly : ComputableInPolyTime boundedValues P O := by
  let start := (unary_le' (const 1) (fst B Is).fst').ite (const (encOut := O) (some ([0]:List Int))) (const none)
  have run := foldlWith_of_bounded_growth (step := boundedExtend) (fst B Is)
    ((listReverse I).comp (snd B Is)) start bounded_extend_poly state_bound_poly bounded_step_growth
  exact run.of_enc_eq (fun p => by
    simp only [boundedValues,List.foldr_eq_foldl_reverse,Function.comp_def,decide_eq_true_eq])

theorem field_limit_poly : ComputableInPolyTime fieldLimit Is N :=
  binary_sum.comp (map intBin_natAbs)

theorem capped_reach_poly :
    ComputableInPolyTime (fun p : ReachRequest => cappedValues (reachCap p.1) p.2) R O := by
  let rs := fst Ds Is
  let ws := snd Ds Is
  let cap := unary_mul' (const (encOut := U) 4) (unary_add' ((length_list D).comp rs) (const 1))
  let lim := field_limit_poly.comp ws
  exact (bounded_values_poly.comp ((cap.prod lim).prod ws)).of_enc_eq (fun p => by
    change O (cappedValues (reachCap p.1) p.2) = O (boundedValues ((reachCap p.1,fieldLimit p.2),p.2))
    rw [bounded_values_exact (reachCap p.1,fieldLimit p.2) p.2 (by rfl)])

theorem profile_poly : ComputableInPolyTime (fun p : Ramps × Nat => profile p.1 p.2) (encPair Ds N) I := by
  let Q := encPair Ds N
  let r := snd Q D
  let k := (fst Q D).snd'
  let delta := intBin_sub' (intBin_natCast.comp r.fst') (intBin_natCast.comp k)
  let val := (intBin_le' (const 0) delta).ite (const 0) delta
  have term : ComputableInPolyTime (fun p : (Ramps × Nat) × Ramp => (p.2.2:Int)*rampValue p.2.1 p.1.2)
      (encPair Q D) I :=
    (intBin_mul' (intBin_natCast.comp r.snd') val).of_enc_eq (fun p => by simp [rampValue,min_def])
  exact intBin_sum.comp (mapWithInput (f := fun (p : Ramps × Nat) (r : Ramp) =>
    (r.2:Int)*rampValue r.1 p.2) (fst Ds N) term)

theorem square_den_poly : ComputableInPolyTime squareDen Is I := by
  let r := intBin_natCast.comp field_limit_poly
  exact (intBin_mul' r r).of_enc_eq (fun p => by simp [squareDen,pow_two])

theorem square_num_poly : ComputableInPolyTime (fun p : ReachRequest => squareNum p.1 p.2) R I :=
  intBin_neg.comp (profile_poly.comp ((fst Ds Is).prod (field_limit_poly.comp (snd Ds Is))))

theorem point_check_poly :
    ComputableInPolyTime (fun p : ReachRequest × Int => pointCheck p.1.1 p.1.2 p.2) (encPair R I) encBool := by
  let p := fst R I
  let x := intBin_natAbs.comp (snd R I)
  let den := square_den_poly.comp p.snd'
  let num := square_num_poly.comp p
  let f := profile_poly.comp (p.fst'.prod x)
  let v := intBin_natCast.comp x
  let rhs := intBin_mul' (intBin_neg.comp num) (intBin_mul' v v)
  exact (beq (intBin_mul' den f) rhs).of_enc_eq (fun p => by simp [pointCheck,pow_two])

theorem reachable_check_poly : ComputableInPolyTime reachableCheck R encBool := by
  let frame := (fst (encPair R Is) I).fst'
  let scan := allWithInput (test := fun (p : ReachRequest × List Int) x => pointCheck p.1.1 p.1.2 x)
    (snd R Is) (point_check_poly.comp (frame.prod (snd (encPair R Is) I)))
  let checked := optionElimWithInput (body := fun p xs => xs.all (pointCheck p.1 p.2))
    capped_reach_poly (const false) scan
  exact ((beq square_num_poly (const 0)).ite (const true) checked).of_enc_eq
    (fun p => by simp [reachableCheck])

#print axioms bounded_values_exact
#print axioms bounded_values_poly
#print axioms reachable_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

