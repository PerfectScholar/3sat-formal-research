import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev Rmps := encList (encPair N N)
private abbrev Is := encList I
private abbrev K := encPair Rmps (encPair I Is)
private abbrev G := encPair M Ds
private abbrev J := encPair G Ds
private abbrev E := encPair J D
private abbrev H := encPair M I
private abbrev P := encPair H N
private abbrev DP := encPair D D
private abbrev MPs := encList DP
private abbrev T := encPair D Ds
private abbrev Ts := encList T
private abbrev A := encPair Rmps Ds

private theorem tails_poly : ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (α := Nat × Int)) Ds Ts := by
  let ix := encPair D U
  let f := fst Ds ix
  let i := snd Ds ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (ds : Charges) (t : (Nat × Int) × Nat) => (t.1,ds.drop (t.2+1)))
    (zipIdx D) (i.fst'.prod drop)

private theorem pairs_poly : ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs (α := Nat × Int)) Ds MPs := by
  have fromTail : ComputableInPolyTime (fun p : (Nat × Int) × Charges => p.2.map (p.1,·)) T MPs :=
    mapWithInput (f := fun (p : (Nat × Int) × Charges) (e : Nat × Int) => (p.1,e))
      (snd D Ds) ((fst T D).fst'.prod (snd T D))
  exact flatMapWithInput (f := fun (_ : Charges) (p : (Nat × Int) × Charges) => p.2.map (p.1,·))
    tails_poly (fromTail.comp (snd Ds T))

theorem sampled_patch_poly :
    ComputableInPolyTime (fun p : Ramps × Charges => sampledPatch p.1 p.2) A M := by
  let q := fst A D
  let d := snd A D
  let charge := d.fst'.prod (signed_profile_poly.comp (q.fst'.prod d.snd'))
  let charges := mapWithInput (f := fun (p : Ramps × Charges) d => patchCharge p.1 d) (snd Rmps Ds) charge
  let q2 := fst A DP
  let pair := snd A DP
  let a := pair.fst'
  let b := pair.snd'
  let plus := signed_profile_poly.comp (q2.fst'.prod (intBin_add' a.snd' b.snd'))
  let one := signed_profile_poly.comp (q2.fst'.prod a.snd')
  let two := signed_profile_poly.comp (q2.fst'.prod b.snd')
  let val := intBin_sub' (intBin_sub' plus one) two
  let row := (a.fst'.prod b.fst').prod val
  let bonds := mapWithInput (f := fun (p : Ramps × Charges) d => patchBond p.1 d)
    (pairs_poly.comp (snd Rmps Ds)) row
  exact charges.prod bonds

theorem pivot_rest_poly :
    ComputableInPolyTime (fun p : Charges × (Nat × Int) => pivotRest p.1 p.2) (encPair Ds D) Ds :=
  filterWithInput (test := fun (p : Charges × (Nat × Int)) e => e != p.2)
    (fst Ds D) (bne (snd (encPair Ds D) D) (fst (encPair Ds D) D).snd')

theorem group_ramps_poly : ComputableInPolyTime (fun p : Model × Members => groupRamps p.1 p.2) G Rmps :=
  normalized_ramps_poly.comp group_input_poly

theorem pivot_group_data_poly :
    ComputableInPolyTime (fun p : ((Model × Charges) × Members) × (Nat × Int) =>
      pivotGroupData p.1.1.1 p.1.1.2 p.1.2 p.2) E K := by
  let ctx := fst J D
  let d := snd J D
  let m := ctx.fst'.fst'
  let bs := ctx.fst'.snd'
  let cs := ctx.snd'
  let ramps := group_ramps_poly.comp (m.prod cs)
  let rest := pivot_rest_poly.comp (bs.prod d)
  exact ramps.prod (d.snd'.prod ((map (snd N I)).comp rest))

theorem find_group_pivot_poly :
    ComputableInPolyTime (fun p : (Model × Charges) × Members => findGroupPivot p.1.1 p.1.2 p.2) J (encOption D) :=
  findWithInput (test := fun (p : (Model × Charges) × Members) d => pivotCheck (pivotGroupData p.1.1 p.1.2 p.2 d))
    (fst G Ds).snd' (pivot_check_poly.comp pivot_group_data_poly)

theorem pivot_joint_model_poly :
    ComputableInPolyTime (fun p : ((Model × Charges) × Members) × (Nat × Int) =>
      pivotJointModel p.1.1.1 p.1.1.2 p.1.2 p.2) E M := by
  let ctx := fst J D
  let d := snd J D
  let m := ctx.fst'.fst'
  let bs := ctx.fst'.snd'
  let cs := ctx.snd'
  let cleared := clear_model_poly.comp (m.prod (group_names_poly.comp cs))
  let ramps := group_ramps_poly.comp (m.prod cs)
  let rest := pivot_rest_poly.comp (bs.prod d)
  let patch := sampled_patch_poly.comp (ramps.prod (cons' d rest))
  exact (listAppend' cleared.fst' patch.fst').prod (listAppend' cleared.snd' patch.snd')

private theorem pivot_output_poly :
    ComputableInPolyTime (fun q : (((Model × Charges) × Members) × Int) × (Nat × Int) =>
      (pivotJointModel q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2,
        jointThreshold q.1.1.1.1 q.1.1.2 q.1.2))
      (encPair (encPair J I) D) H := by
  let ctx := fst (encPair J I) D
  let query := ctx.fst'
  let d := snd (encPair J I) D
  let m := query.fst'.fst'
  let cs := query.snd'
  exact (pivot_joint_model_poly.comp (query.prod d)).prod
    (joint_threshold_poly.comp ((m.prod cs).prod ctx.snd'))

private theorem choose_pivot_poly :
    ComputableInPolyTime (fun q : ((Model × Charges) × Members) × Int =>
      (findGroupPivot q.1.1.1 q.1.1.2 q.1.2).map fun d =>
        (pivotJointModel q.1.1.1 q.1.1.2 q.1.2 d,jointThreshold q.1.1.1 q.1.2 q.2))
      (encPair J I) (encOption H) :=
  optionMapWithInput (f := fun (q : ((Model × Charges) × Members) × Int) (d : Nat × Int) =>
    (pivotJointModel q.1.1.1 q.1.1.2 q.1.2 d,jointThreshold q.1.1.1 q.1.2 q.2))
    (find_group_pivot_poly.comp (fst J I)) pivot_output_poly

theorem try_pivot_joint_poly : ComputableInPolyTime tryPivotJoint P (encOption H) := by
  let p := fst H N
  let m := p.fst'
  let root := snd H N
  let bs := primitive_base_poly.comp (m.prod root)
  let frame := m.prod bs
  let cs := group_members_poly.comp frame
  let query := frame.prod cs
  let checked := choose_pivot_poly.comp (query.prod p.snd')
  exact ((binary_le' (const 2) (length_list_binary' cs)).ite checked (const none)).of_enc_eq
    (fun p => by simp only [tryPivotJoint,Function.comp_def,decide_eq_true_eq])

theorem find_pivot_root_poly : ComputableInPolyTime findPivotRoot H (encOption N) :=
  findWithInput (test := fun (p : ThresholdModel) u => (tryPivotJoint (p,u)).isSome)
    (model_names_poly.comp (fst M I)) (optionIsSome try_pivot_joint_poly)

theorem auto_pivot_joint_poly : ComputableInPolyTime autoPivotJoint H (encOption H) :=
  (optionElimWithInput (body := fun p u => tryPivotJoint (p,u)) find_pivot_root_poly (const none) try_pivot_joint_poly).of_enc_eq
    (fun p => by cases h : findPivotRoot p <;> simp [autoPivotJoint,h])

private def modular : Model :=
  ([(10,1),(11,3),(1,51)], [((10,1),2),((10,2),2),((10,3),1),
    ((11,1),2),((11,2),2),((11,3),1)])

private def near : Model :=
  ([(10,1),(11,2),(1,51)],modular.2)

theorem pivot_model_controls :
    (tryReachableJoint ((modular,0),10)).isSome=false ∧
    (tryPivotJoint ((modular,0),10)).isSome=true ∧
    (tryPivotJoint ((near,0),10)).isSome=false ∧
    (autoPivotJoint (modular,0)).isSome=true ∧
    (((tryPivotJoint ((modular,0),10)).map (fun out => out.1.1.headD (0,0))).getD (0,0))=(1,51) := by decide

#print axioms sampled_patch_poly
#print axioms pivot_joint_model_poly
#print axioms try_pivot_joint_poly
#print axioms auto_pivot_joint_poly
#print axioms pivot_model_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

