import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmRecognition

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev K := encKey
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev M := encPair Ds Ws
private abbrev C := encPair I N
private abbrev Cs := encList C
private abbrev Rmp := encPair N N
private abbrev Rmps := encList Rmp
private abbrev Q := encPair M N
private abbrev R := encPair Q N
private abbrev G := encPair M Ds
private abbrev F := encPair G N
private abbrev E := encPair G D
private abbrev J := encPair G Ds
private abbrev H := encPair M I
private abbrev P := encPair H N

theorem model_names_poly : ComputableInPolyTime modelNames M Ns := by
  let endpoints : ComputableInPolyTime (fun w : Coupling => [w.1.1,w.1.2]) W Ns :=
    cons' (fst K I).fst' (cons' (fst K I).snd' (const []))
  let ds := (map (fst N I)).comp (fst Ds Ws)
  let ws := (flatten N).comp ((map endpoints).comp (snd Ds Ws))
  exact ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp (listAppend' ds ws)).of_enc_eq
    (fun p => by simp [modelNames,List.flatMap_def])

theorem coefficient_rows_poly :
    ComputableInPolyTime (fun p : Model × Nat => coefficientRows p.1 p.2) Q Ds :=
  mapWithInput (f := fun (p : Model × Nat) w => (w,coeff p.1 p.2 w))
    active_neighbors_poly ((snd Q N).prod coeff_poly)

private theorem nat_list_gcd_poly : ComputableInPolyTime (fun ds : List Nat => ds.foldr Nat.gcd 0) Ns N := by
  let P := encPair B N
  have step : ComputableInPolyTime (fun p : (Bool × Nat) × Nat => Nat.gcd p.2 p.1.2) (encPair P N) N :=
    binary_gcd' (snd P N) (fst P N).snd'
  have run := foldlWith_of_bounded_growth (step := fun (_ : Bool) state value => Nat.gcd value state)
    (const (encIn := Ns) (encOut := B) false) (listReverse N) (const 0) step
    (growth := fun ds => (Ns ds).length) .self (fun ds state value seen => by
      by_cases z : value=0
      · simp [z]
      · have hit : (N value).length ∈ ds.map (fun x => (N x).length) :=
          List.mem_map_of_mem (List.mem_reverse.mp seen)
        have len := (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hit).trans
          (sum_length_le_length_encList N ds)
        have size : (N (value.gcd state)).length ≤ (N value).length :=
          length_encNat_mono (Nat.gcd_le_left state (Nat.pos_of_ne_zero z))
        exact (size.trans len).trans (Nat.le_add_left _ _))
  exact run.of_enc_eq (fun ds => by rw [List.foldr_eq_foldl_reverse])

theorem base_divisor_poly : ComputableInPolyTime baseDivisor Ds N :=
  nat_list_gcd_poly.comp (map (intBin_natAbs.comp (snd N I)))

theorem divide_signed_poly : ComputableInPolyTime (fun p : Int × Nat => divideSigned p.1 p.2) C I := by
  let x := fst I N
  let d := snd I N
  let mag := intBin_natCast.comp (binary_div' (intBin_natAbs.comp x) d)
  exact ((intBin_lt' x (const 0)).ite (intBin_neg.comp mag) mag).of_enc_eq (fun p => by simp [divideSigned])

theorem signed_ratio_poly : ComputableInPolyTime (fun p : Int × Int => signedRatio p.1 p.2) (encPair I I) I := by
  let x := fst I I
  let y := snd I I
  let num := (intBin_lt' y (const 0)).ite (intBin_neg.comp x) x
  exact (divide_signed_poly.comp (num.prod (intBin_natAbs.comp y))).of_enc_eq (fun p => by simp [signedRatio])

theorem primitive_base_poly : ComputableInPolyTime (fun p : Model × Nat => primitiveBase p.1 p.2) Q Ds := by
  let d := snd Q D
  let divisor := base_divisor_poly.comp (coefficient_rows_poly.comp (fst Q D))
  let row := d.fst'.prod (divide_signed_poly.comp (d.snd'.prod divisor))
  exact mapWithInput (f := fun (p : Model × Nat) d => (d.1,divideSigned d.2 (baseDivisor (coefficientRows p.1 p.2))))
    coefficient_rows_poly row

private theorem signed_weight_poly : ComputableInPolyTime (fun p : Charges × Nat => signedWeight p.1 p.2) (encPair Ds N) I := by
  let U := encPair Ds N
  let r := snd U D
  let k := (fst U D).snd'
  let matched := filterWithInput (test := fun (p : Charges × Nat) d => d.1 == p.2) (fst Ds N) (beq r.fst' k)
  exact intBin_sum.comp ((map (snd N I)).comp matched)

theorem candidate_member_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × Nat => candidateMember p.1.1 p.1.2 p.2) F D := by
  let g := fst G N
  let u := snd G N
  let key := (headD (encA := D) (0,0)).comp g.snd'
  let num := coeff_poly.comp ((g.fst'.prod u).prod key.fst')
  exact u.prod (signed_ratio_poly.comp (num.prod key.snd'))

theorem member_check_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × (Nat × Int) => memberCheck p.1.1 p.1.2 p.2) E B := by
  let env := fst G D
  let r := snd G D
  let names := (map (fst N I)).comp env.snd'
  let away := bool_not.comp (contains names r.fst')
  let nz := bne r.snd' (const 0)
  let ctx := fst E N
  let v := snd E N
  let gm := ctx.fst'.fst'
  let base := ctx.fst'.snd'
  let member := ctx.snd'
  let actual := coeff_poly.comp ((gm.prod member.fst').prod v)
  let want := intBin_mul' member.snd' (signed_weight_poly.comp (base.prod v))
  let scan := allWithInput (test := fun (p : (Model × Charges) × (Nat × Int)) v =>
      coeff p.1.1 p.2.1 v == p.2.2*signedWeight p.1.2 v)
    (model_names_poly.comp env.fst') (beq actual want)
  exact bool_and' (bool_and' away nz) scan

theorem group_members_poly :
    ComputableInPolyTime (fun p : Model × Charges => groupMembers p.1 p.2) G Ds := by
  let mapped := mapWithInput (f := fun (p : Model × Charges) u => candidateMember p.1 p.2 u)
    (model_names_poly.comp (fst M Ds)) candidate_member_poly
  exact filterWithInput (test := fun (p : Model × Charges) r => memberCheck p.1 p.2 r) mapped member_check_poly

theorem group_input_poly :
    ComputableInPolyTime (fun p : Model × Members => groupInput p.1 p.2) G Cs := by
  let m := (fst G D).fst'
  let r := snd G D
  let a := local_diag_poly.comp (m.prod r.fst')
  let g := intBin_natAbs.comp r.snd'
  exact mapWithInput (f := fun (p : Model × Members) (r : Nat × Int) => (localDiag p.1 r.1,r.2.natAbs))
    (snd M Ds) (a.prod g)

theorem base_radius_poly : ComputableInPolyTime baseRadius Ds N :=
  binary_sum.comp (map (intBin_natAbs.comp (snd N I)))

theorem group_names_poly : ComputableInPolyTime groupNames Ds Ns := map (fst N I)

theorem clear_model_poly :
    ComputableInPolyTime (fun p : Model × List Nat => clearModel p.1 p.2) (encPair M Ns) M := by
  let U := encPair M Ns
  let m := fst M Ns
  let namesD := (fst U D).snd'
  let d := snd U D
  let namesW := (fst U W).snd'
  let w := snd U W
  let keepD := bool_not.comp (contains namesD d.fst')
  let keepW := bool_and' (bool_not.comp (contains namesW w.fst'.fst'))
    (bool_not.comp (contains namesW w.fst'.snd'))
  let ds := filterWithInput (test := fun (p : Model × List Nat) (d : Nat × Int) => !p.2.contains d.1) m.fst' keepD
  let ws := filterWithInput (test := fun (p : Model × List Nat) (w : Coupling) =>
      !p.2.contains w.1.1 && !p.2.contains w.1.2) m.snd' keepW
  exact ds.prod ws

theorem square_rows_poly : ComputableInPolyTime (fun p : Charges × Nat => squareRows p.1 p.2) (encPair Ds N) Ws := by
  let U := encPair Ds N
  let Outer := encPair U D
  let ctx := fst Outer D
  let d := ctx.snd'
  let e := snd Outer D
  let q := intBin_natCast.comp ctx.fst'.snd'
  let weight := intBin_mul' (intBin_mul' (intBin_neg.comp q) d.snd') e.snd'
  let row := (d.fst'.prod e.fst').prod weight
  let inner := mapWithInput (f := fun (p : (Charges × Nat) × (Nat × Int)) e =>
      ((p.2.1,e.1),-(p.1.2:Int)*p.2.2*e.2)) (fst U D).fst' row
  exact flatMapWithInput (f := fun (p : Charges × Nat) d =>
    p.1.map fun e => ((d.1,e.1),-(p.2:Int)*d.2*e.2)) (fst Ds N) inner

theorem joint_model_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × Members => jointModel p.1.1 p.1.2 p.2) J M := by
  let g := fst G Ds
  let cs := snd G Ds
  let cleared := clear_model_poly.comp (g.fst'.prod (group_names_poly.comp cs))
  let input := group_input_poly.comp (g.fst'.prod cs)
  let q := slope_poly.comp (normalized_ramps_poly.comp input)
  let patch := square_rows_poly.comp (g.snd'.prod q)
  exact cleared.fst'.prod (listAppend' cleared.snd' patch)

theorem joint_threshold_poly :
    ComputableInPolyTime (fun p : (Model × Members) × Int => jointThreshold p.1.1 p.1.2 p.2) (encPair G I) I :=
  intBin_sub' (snd G I) (list_offset_poly.comp (group_input_poly.comp (fst G I)))

theorem joint_candidate_poly :
    ComputableInPolyTime (fun p : Model × Charges => jointCandidate p.1 p.2) G B := by
  let m := fst M Ds
  let bs := snd M Ds
  let cs := group_members_poly
  let data := group_input_poly.comp (m.prod cs)
  let closed := scaled_check_poly.comp (data.prod (base_radius_poly.comp bs))
  exact bool_and' (binary_le' (const 2) (length_list_binary' cs)) closed

theorem try_joint_poly : ComputableInPolyTime tryJoint P (encOption H) := by
  let p := fst H N
  let u := snd H N
  let m := p.fst'
  let bs := primitive_base_poly.comp (m.prod u)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let out := (joint_model_poly.comp (frame.prod cs)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod p.snd'))
  exact (joint_candidate_poly.comp frame).ite ((optionSome H).comp out) (const none)

theorem find_joint_root_poly : ComputableInPolyTime findJointRoot H (encOption N) := by
  let ctx := fst H N
  let u := snd H N
  let m := ctx.fst'
  let candidate := joint_candidate_poly.comp (m.prod (primitive_base_poly.comp (m.prod u)))
  exact findWithInput (test := fun (p : ThresholdModel) u => jointCandidate p.1 (primitiveBase p.1 u))
    (model_names_poly.comp (fst M I)) candidate

theorem auto_joint_poly : ComputableInPolyTime autoJoint H (encOption H) :=
  (optionElimWithInput (body := fun p u => tryJoint (p,u)) find_joint_root_poly (const none) try_joint_poly).of_enc_eq
    (fun p => by cases h : findJointRoot p <;> simp [autoJoint,h])

private def good : Model :=
  ([(10,1),(11,3)], [((10,1),5),((1,10),-2),((10,2),3),((11,1),-3),((11,2),-3),
    ((10,11),8),((11,10),-8)])

private def near : Model :=
  ([(10,1),(11,2)],good.2)

theorem joint_controls :
    (tryJoint ((good,0),10)).isSome = true ∧
    (tryJoint ((near,0),10)).isSome = false ∧
    (autoJoint (good,0)).isSome = true ∧
    (groupMembers good (primitiveBase good 10)).length = 2 ∧
    (groupMembers good (primitiveBase good 10)).contains (11,-3) = true := by decide

#print axioms primitive_base_poly
#print axioms group_members_poly
#print axioms joint_model_poly
#print axioms try_joint_poly
#print axioms auto_joint_poly
#print axioms joint_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

