import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullRoute
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamplesNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffineNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Is := encList I
private abbrev O := encOption Is
private abbrev H := encPair V O
private abbrev Hs := encList H
private abbrev OH := encOption H
private abbrev OHs := encOption Hs
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev K := encPair Is U
private abbrev G := encPair K Hs
private abbrev S := encPair (encPair R I) Hs

theorem positive_ramps_poly : ComputableInPolyTime
    (fun rs : Ramps=>rs.filter fun r=>decide (0<r.2)) R R :=
  filter (binary_lt' (const 0) (snd N N))

theorem positive_sign_knots_poly : ComputableInPolyTime positiveSignKnots R Is := by
  let mag := intBin_natCast.comp (fst N N)
  let each := cons' (intBin_neg.comp mag) (cons' mag (const []))
  exact ((flatten I).comp ((map each).comp positive_ramps_poly)).of_enc_eq
    (fun rs=>by simp [positiveSignKnots,List.flatMap_def])

theorem sign_knot_index_poly :
    ComputableInPolyTime (fun p : List Int×Int=>signKnotIndex p.1 p.2) (encPair Is I) U := by
  let P := encPair Is I
  let test := intBin_le' (snd P I) (fst P I).snd'
  exact (length_list I).comp (filterWithInput (test := fun (p : List Int×Int) k=>decide (k ≤ p.2))
    (fst Is I) test)

theorem positive_hull_check_poly :
    ComputableInPolyTime (fun p : Ramps×ScoreRange=>positiveHullCheck p.1 p.2.1 p.2.2) (encPair R V) B :=
  profile_hull_unbroken_poly.comp ((positive_ramps_poly.comp (fst R V)).prod (snd R V))

theorem singleton_sign_hull_poly : ComputableInPolyTime singletonSignHull I H :=
  (id'.prod id').prod ((optionSome Is).comp (cons' id' (const [])))

theorem shift_sign_hull_poly :
    ComputableInPolyTime (fun p : Int×SignHullSummary=>shiftSignHull p.1 p.2) (encPair I H) H := by
  let w := fst I H
  let h := snd I H
  let range := (intBin_add' h.fst'.fst' w).prod (intBin_add' h.fst'.snd' w)
  exact range.prod (shift_fiber_samples_poly.comp (w.prod h.snd'))

theorem merge_sign_hull_poly :
    ComputableInPolyTime (fun p : SignHullSummary×SignHullSummary=>mergeSignHull p.1 p.2) (encPair H H) H := by
  let a := fst H H
  let b := snd H H
  let lo := (intBin_le' a.fst'.fst' b.fst'.fst').ite a.fst'.fst' b.fst'.fst'
  let hi := (intBin_le' a.fst'.snd' b.fst'.snd').ite b.fst'.snd' a.fst'.snd'
  let sm := merge_fiber_samples_poly.comp ((const (encOut:=U) 2).prod (a.snd'.prod b.snd'))
  exact ((lo.prod hi).prod sm).of_enc_eq (fun p=>by simp [mergeSignHull,min_def,max_def])

theorem split_sign_hull_poly : ComputableInPolyTime splitSignHull H Hs := by
  let out := (map singleton_sign_hull_poly).comp (snd H Is)
  exact (optionElimWithInput (body := fun (_ : SignHullSummary) xs=>xs.map singletonSignHull)
    (snd V O) (cons' id' (const [])) out).of_enc_eq (fun p=>by unfold splitSignHull; cases p.2 <;> rfl)

private theorem enc_int_list_append (xs ys : List Int) :
    (Is (xs++ys)).length=(Is xs).length+(Is ys).length := by
  induction xs with
  | nil => simp [encList_nil]
  | cons x xs ih =>
    change ((encList I) (x::(xs++ys))).length=((encList I) (x::xs)).length+((encList I) ys).length
    change ((encList I) (xs++ys)).length=((encList I) xs).length+((encList I) ys).length at ih
    simp only [encList_cons,List.length_append,ih]
    omega

private theorem merge_sign_hull_bits (a b : SignHullSummary) :
    (H (mergeSignHull a b)).length ≤ (H a).length+(H b).length := by
  have range : (V (mergeSignHull a b).1).length ≤ (V a.1).length+(V b.1).length := by
    rw [length_encPair,length_encPair,length_encPair]
    change 2*(I (min a.1.1 b.1.1)).length+1+(I (max a.1.2 b.1.2)).length ≤ _
    by_cases lo : a.1.1 ≤ b.1.1 <;> by_cases hi : a.1.2 ≤ b.1.2
    · rw [min_eq_left lo,max_eq_right hi]; omega
    · rw [min_eq_left lo,max_eq_left (by omega)]; omega
    · rw [min_eq_right (by omega),max_eq_right hi]; omega
    · rw [min_eq_right (by omega),max_eq_left (by omega)]; omega
  have samples : (O (mergeSignHull a b).2).length ≤ (O a.2).length+(O b.2).length := by
    unfold mergeSignHull
    cases ea : a.2 with
    | none => simp [mergeFiberSamples,encOption_none]
    | some xs =>
      cases eb : b.2 with
      | none => simp [mergeFiberSamples,encOption_none]
      | some ys =>
        change (O (mergeFiberSamples 2 (some xs) (some ys))).length ≤ _
        unfold mergeFiberSamples
        simp only [Option.bind_some]
        split
        · have sub := length_encList_sublist I (List.dedup_sublist (xs++ys))
          change (Is (xs++ys).dedup).length ≤ (Is (xs++ys)).length at sub
          rw [enc_int_list_append] at sub
          simp only [encOption_some,List.length_cons]
          omega
        · simp [encOption_none]
  have eq (h : SignHullSummary) : (H h).length=2*(V h.1).length+1+(O h.2).length := by
    rw [length_encPair]
  rw [eq (mergeSignHull a b),eq a,eq b]
  omega

def signHullMergeFoldStep (_ : Bool) (st : Option SignHullSummary) (h : SignHullSummary) :
    Option SignHullSummary := some (st.elim h (mergeSignHull h))

private theorem sign_hull_merge_fold_step_poly :
    ComputableInPolyTime (fun p : (Bool×Option SignHullSummary)×SignHullSummary=>
      signHullMergeFoldStep p.1.1 p.1.2 p.2) (encPair (encPair B OH) H) OH := by
  let Q := encPair (encPair B OH) H
  let h := snd (encPair B OH) H
  let body := (optionSome H).comp (merge_sign_hull_poly.comp ((h.comp (fst Q H)).prod (snd Q H)))
  exact (optionElimWithInput (body := fun (p : (Bool×Option SignHullSummary)×SignHullSummary) old=>
    some (mergeSignHull p.2 old)) (fst (encPair B OH) H).snd'
    ((optionSome H).comp h) body).of_enc_eq (fun p=>by cases p.1.2 <;> rfl)

private theorem merge_sign_hull_fold (hs : List SignHullSummary) :
    mergeSignHullList hs=hs.foldr (fun h st=>signHullMergeFoldStep false st h) none := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [mergeSignHullList,List.foldr_cons,← ih]; rfl

theorem merge_sign_hull_list_poly : ComputableInPolyTime mergeSignHullList Hs OH := by
  have growth (hs : List SignHullSummary) (st : Option SignHullSummary) (h : SignHullSummary)
      (mem : h∈hs.reverse) :
      (OH (signHullMergeFoldStep false st h)).length ≤ (OH st).length+(Hs hs).length+1 := by
    have bit : (H h).length ≤ (Hs hs).length := by
      have m : (H h).length∈hs.map (fun a=>(H a).length) := List.mem_map_of_mem (List.mem_reverse.mp mem)
      exact (List.single_le_sum (fun _ _=>Nat.zero_le _) _ m).trans (sum_length_le_length_encList H _)
    cases st with
    | none =>
      simp only [signHullMergeFoldStep,Option.elim_none,encOption_some,encOption_none,List.length_cons,List.length_nil]
      omega
    | some old =>
      have le := merge_sign_hull_bits h old
      simp only [signHullMergeFoldStep,Option.elim_some,encOption_some,List.length_cons]
      omega
  have run := foldlWith_of_bounded_growth (step:=signHullMergeFoldStep)
    (const (encOut:=B) false) (listReverse H) (const (encOut:=OH) none) sign_hull_merge_fold_step_poly
    (PolyBounded.self.add (.const 1)) (fun hs st h hm=>by have q:=growth hs st h hm; omega)
  exact run.of_enc_eq (fun hs=>by rw [merge_sign_hull_fold,List.foldr_eq_foldl_reverse])

theorem grouped_sign_hull_poly :
    ComputableInPolyTime (fun p : (List Int×Nat)×List SignHullSummary=>groupedSignHull p.1.1 p.1.2 p.2) G OH := by
  let env := fst G H
  let h := snd G H
  let idx := sign_knot_index_poly.comp (env.fst'.fst'.prod h.fst'.fst')
  let test := beq idx env.fst'.snd'
  exact merge_sign_hull_list_poly.comp (filterWithInput (test := fun (p : (List Int×Nat)×List SignHullSummary) h=>
    signHullInKey p.1.1 p.1.2 h) (snd K Hs) test)

private theorem normalize_sign_hull_group_poly :
    ComputableInPolyTime (fun p : (Ramps×List SignHullSummary)×Nat=>
      (groupedSignHull (positiveSignKnots p.1.1) p.2 p.1.2).elim [] splitSignHull)
      (encPair (encPair R Hs) U) Hs := by
  let C := encPair R Hs
  let env := fst C U
  let ks := positive_sign_knots_poly.comp env.fst'
  let group := grouped_sign_hull_poly.comp ((ks.prod (snd C U)).prod env.snd')
  exact optionElimWithInput (body := fun (_ : (Ramps×List SignHullSummary)×Nat) h=>splitSignHull h)
    group (const []) (split_sign_hull_poly.comp (snd (encPair C U) H))

theorem normalize_sign_hulls_poly :
    ComputableInPolyTime (fun p : Ramps×List SignHullSummary=>normalizeSignHulls p.1 p.2) (encPair R Hs) Hs := by
  let count := (length_list I).comp (positive_sign_knots_poly.comp (fst R Hs))
  let keys := unary_range' (unary_add' count (const 1))
  exact flatMapWithInput (f := fun (p : Ramps×List SignHullSummary) k=>
    (groupedSignHull (positiveSignKnots p.1) k p.2).elim [] splitSignHull) keys normalize_sign_hull_group_poly

theorem shift_sign_hulls_poly :
    ComputableInPolyTime (fun p : Int×List SignHullSummary=>shiftSignHulls p.1 p.2) (encPair I Hs) Hs := by
  let G := encPair I Hs
  let env := fst G H
  let h := snd G H
  let pos := shift_sign_hull_poly.comp (env.fst'.prod h)
  let neg := shift_sign_hull_poly.comp ((intBin_neg.comp env.fst').prod h)
  exact listAppend' (mapWithInput (f := fun (p : Int×List SignHullSummary) h=>shiftSignHull p.1 h) (snd I Hs) pos)
    (mapWithInput (f := fun (p : Int×List SignHullSummary) h=>shiftSignHull (-p.1) h) (snd I Hs) neg)

theorem sign_hull_step_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List SignHullSummary=>signHullStep p.1.1 p.1.2 p.2) S OHs := by
  let env := fst (encPair R I) Hs
  let rs := env.fst'
  let shifted := shift_sign_hulls_poly.comp (env.snd'.prod (snd (encPair R I) Hs))
  let test := positive_hull_check_poly.comp (((fst S H).fst'.fst').prod (snd S H).fst')
  let all := allWithInput (test := fun (p : (Ramps×Int)×List SignHullSummary) (h : SignHullSummary)=>
    positiveHullCheck p.1.1 h.1.1 h.1.2) shifted test
  let out := (optionSome Hs).comp (normalize_sign_hulls_poly.comp (rs.prod shifted))
  exact all.ite out (const none)

#print axioms merge_sign_hull_list_poly
#print axioms normalize_sign_hulls_poly
#print axioms sign_hull_step_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

