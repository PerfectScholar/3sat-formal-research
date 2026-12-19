import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSpins

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev O := encOption V
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev C := encPair Is V
private abbrev Up := encPair C Tab
private abbrev M := encPair Is N
private abbrev K := encPair M Vs

theorem merge_score_range_poly :
    ComputableInPolyTime (fun p : Option ScoreRange×Option ScoreRange => mergeScoreRange p.1 p.2)
      (encPair O O) O := by
  let Q := encPair O O
  let frame := fst Q V
  let left := snd Q V
  let a := (snd (encPair Q V) V).fst'
  let b := (snd (encPair Q V) V).snd'
  let x := (fst (encPair Q V) V).snd'
  let low := (intBin_le' x.fst' a).ite x.fst' a
  let high := (intBin_le' x.snd' b).ite b x.snd'
  have both : ComputableInPolyTime (fun p : ((Option ScoreRange×Option ScoreRange)×ScoreRange)×ScoreRange =>
      some (min p.1.2.1 p.2.1,max p.1.2.2 p.2.2)) (encPair (encPair Q V) V) O :=
    ((optionSome V).comp (low.prod high)).of_enc_eq (fun p => by simp [min_def,max_def])
  have next := optionElimWithInput (body := fun p y => some (min p.2.1 y.1,max p.2.2 y.2))
    frame.snd' ((optionSome V).comp left) both
  have result := optionElimWithInput (body := fun p x => mergeScoreRange (some x) p.2)
    (fst O O) (snd O O) (next.of_enc_eq (fun p => by cases p.1.2 <;> simp [mergeScoreRange]))
  exact result.of_enc_eq (fun p => by cases p.1 <;> simp [mergeScoreRange])

theorem shift_score_range_poly :
    ComputableInPolyTime (fun p : Int×Option ScoreRange => shiftScoreRange p.1 p.2) (encPair I O) O := by
  let Q := encPair I O
  let w := (fst Q V).fst'
  let v := snd Q V
  let sum := (intBin_add' v.fst' w).prod (intBin_add' v.snd' w)
  exact (optionElimWithInput (body := fun (p : Int×Option ScoreRange) v => some (v.1+p.1,v.2+p.1))
    (snd I O) (const none) ((optionSome V).comp sum)).of_enc_eq
    (fun p => by cases p.2 <;> simp [shiftScoreRange])

theorem score_lookup_poly :
    ComputableInPolyTime (fun p : ScoreRangeTable×Int => scoreLookup p.1 p.2) (encPair Tab I) O := by
  let Q := encPair Tab I
  let found := findWithInput (test := fun (p : ScoreRangeTable×Int) e => e.1==p.2)
    (fst Tab I) (beq (snd Q Row).fst' (fst Q Row).snd')
  exact (optionElimWithInput (body := fun (_ : ScoreRangeTable×Int) e => e.2)
    found (const none) (snd Q Row).snd').of_enc_eq (fun p => by
      unfold scoreLookup
      cases p.1.find? (fun e => e.1==p.2) <;> simp)

theorem score_start_poly : ComputableInPolyTime scoreStart Is Tab := by
  let q := id' (encIn := I)
  let value := (beq q (const 0)).ite (const (encOut := O) (some (0,0))) (const none)
  exact (map (q.prod value)).of_enc_eq (fun keys => by simp [scoreStart,scoreTable])

theorem score_update_poly :
    ComputableInPolyTime (fun p : (List Int×JointPoint)×ScoreRangeTable => scoreUpdate p.1.1 p.1.2 p.2) Up Tab := by
  let env := fst Up I
  let key := snd Up I
  let old := env.snd'
  let v := env.fst'.snd'
  let same := score_lookup_poly.comp (old.prod key)
  let left := score_lookup_poly.comp (old.prod (intBin_sub' key v.fst'))
  let right := score_lookup_poly.comp (old.prod (intBin_add' key v.fst'))
  let low := shift_score_range_poly.comp (v.snd'.prod left)
  let high := shift_score_range_poly.comp ((intBin_neg.comp v.snd').prod right)
  let combine := merge_score_range_poly.comp (same.prod (merge_score_range_poly.comp (low.prod high)))
  exact mapWithInput (f := fun (p : (List Int×JointPoint)×ScoreRangeTable) q =>
    (q,mergeScoreRange (scoreLookup p.2 q)
      (mergeScoreRange (shiftScoreRange p.1.2.2 (scoreLookup p.2 (q-p.1.2.1)))
      (shiftScoreRange (-p.1.2.2) (scoreLookup p.2 (q+p.1.2.1))))))
    (fst C Tab).fst' (key.prod combine)

def scoreRangeBound (limit : Nat) (r : Int×Option ScoreRange) : Bool :=
  match r.2 with
  | none => true
  | some p => decide (p.1.natAbs≤limit) && decide (p.2.natAbs≤limit)

def boundedScoreStep (ctx : List Int×Nat) (st : Option ScoreRangeTable) (v : JointPoint) : Option ScoreRangeTable :=
  st.bind fun table =>
    let out := scoreUpdate ctx.1 v table
    if out.all (scoreRangeBound ctx.2) then some out else none

def boundedScoreRun (p : (List Int×Nat)×List JointPoint) : Option ScoreRangeTable :=
  p.2.foldr (fun v st => boundedScoreStep p.1 st v) (some (scoreStart p.1.1))

theorem score_run_row_bound (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) {row : Int×Option ScoreRange}
    (mem : row∈scoreRun keys vs) (limit : Nat) (bound : jointRadius vs≤limit) :
    scoreRangeBound limit row=true := by
  have eq := score_run_row_lookup keys vs mem
  have exact := score_run_exact keys vs cover row.1
  rw [eq] at exact
  rcases row with ⟨q, _ | p⟩
  · rfl
  · have lo := (joint_point_radius vs exact.1).2.trans bound
    have hi := (joint_point_radius vs exact.2.1).2.trans bound
    simp [scoreRangeBound,lo,hi]

theorem bounded_score_run_exact (keys : List Int) (limit : Nat) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) (bound : jointRadius vs≤limit) :
    boundedScoreRun ((keys,limit),vs)=some (scoreRun keys vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    have rad : jointRadius (v::vs)=max v.1.natAbs v.2.natAbs+jointRadius vs := rfl
    have tail := ih sub (by omega)
    unfold boundedScoreRun at tail ⊢
    rw [List.foldr_cons,tail]
    have all : (scoreUpdate keys v (scoreRun keys vs)).all (scoreRangeBound limit)=true := by
      apply List.all_eq_true.mpr
      intro row mem
      exact score_run_row_bound keys (v::vs) cover mem limit bound
    simp [boundedScoreStep,all,scoreRun]

theorem joint_radius_poly : ComputableInPolyTime jointRadius Vs N := by
  let x := intBin_natAbs.comp (fst I I)
  let y := intBin_natAbs.comp (snd I I)
  exact binary_sum.comp (map (binary_max' x y))

theorem score_range_bound_poly :
    ComputableInPolyTime (fun p : Nat×(Int×Option ScoreRange) => scoreRangeBound p.1 p.2)
      (encPair N Row) B := by
  let Q := encPair N Row
  let lim := (fst Q V).fst'
  let p := snd Q V
  let read := bool_and' (binary_le' (intBin_natAbs.comp p.fst') lim)
    (binary_le' (intBin_natAbs.comp p.snd') lim)
  exact (optionElimWithInput (body := fun (p : Nat×(Int×Option ScoreRange)) q =>
      decide (q.1.natAbs≤p.1) && decide (q.2.natAbs≤p.1))
    (snd N Row).snd' (const true) read).of_enc_eq (fun p => by cases h : p.2.2 <;> simp [scoreRangeBound,h])

private abbrev S := encPair (encPair M OT) V

theorem bounded_score_step_poly :
    ComputableInPolyTime (fun p : ((List Int×Nat)×Option ScoreRangeTable)×JointPoint =>
      boundedScoreStep p.1.1 p.1.2 p.2) S OT := by
  let frame := fst S Tab
  let ctx := frame.fst'.fst'
  let keys := ctx.fst'
  let limit := ctx.snd'
  let table := snd S Tab
  let v := frame.snd'
  let out := score_update_poly.comp ((keys.prod v).prod table)
  have guard := allWithInput (test := fun (p : (((List Int×Nat)×Option ScoreRangeTable)×JointPoint)×ScoreRangeTable) row =>
    scoreRangeBound p.1.1.1.2 row) out
    (score_range_bound_poly.comp ((limit.comp (fst (encPair S Tab) Row)).prod (snd (encPair S Tab) Row)))
  have body : ComputableInPolyTime
      (fun p : (((List Int×Nat)×Option ScoreRangeTable)×JointPoint)×ScoreRangeTable =>
        let out := scoreUpdate p.1.1.1.1 p.1.2 p.2
        if out.all (scoreRangeBound p.1.1.1.2) then some out else none) (encPair S Tab) OT :=
    guard.ite ((optionSome Tab).comp out) (const none)
  exact (optionElimWithInput (body := fun p tab =>
    let out := scoreUpdate p.1.1.1 p.2 tab
    if out.all (scoreRangeBound p.1.1.2) then some out else none)
    (fst (encPair M OT) V).snd' (const none) body).of_enc_eq
    (fun p => by cases p.1.2 <;> simp [boundedScoreStep])

private def scoreStateBound (n : Nat) : Nat := n*(2*(6*(n+1)+3)+1)+1

private theorem score_state_bound_poly : PolyBounded (fun p : (List Int×Nat)×List JointPoint => (K p).length)
    (fun p => scoreStateBound (K p).length) := by
  unfold scoreStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 6).mul (PolyBounded.self.add (.const 1))).add (.const 3))).add (.const 1))).add (.const 1)

private theorem score_update_keys (keys : List Int) (v : JointPoint) (tab : ScoreRangeTable) :
    (scoreUpdate keys v tab).map Prod.fst=keys := by
  simp [scoreUpdate,scoreTable,List.map_map,Function.comp_def]

private theorem score_update_length (keys : List Int) (v : JointPoint) (tab : ScoreRangeTable) :
    (scoreUpdate keys v tab).length=keys.length := by simp [scoreUpdate,scoreTable]

private theorem bounded_score_step_growth (p : (List Int×Nat)×List JointPoint) (st : Option ScoreRangeTable) (v : JointPoint)
    (_ : v∈p.2.reverse) :
    (OT (boundedScoreStep p.1 st v)).length≤(OT st).length+scoreStateBound (K p).length := by
  let n := (K p).length
  have keyBits : (Is p.1.1).length≤n :=
    (length_le_encPair_left Is N p.1).trans (length_le_encPair_left M Vs p)
  have count : p.1.1.length≤n := (length_le_length_encList I p.1.1).trans keyBits
  have lim : (N p.1.2).length≤n :=
    (length_le_encPair_right Is N p.1).trans (length_le_encPair_left M Vs p)
  cases st with
  | none => simp [boundedScoreStep,encOption_none]
  | some tab =>
    change (OT (if (scoreUpdate p.1.1 v tab).all (scoreRangeBound p.1.2) then
      some (scoreUpdate p.1.1 v tab) else none)).length≤_
    split
    next pass =>
      let out := scoreUpdate p.1.1 v tab
      have h : ∀ row∈out,scoreRangeBound p.1.2 row=true := by
        intro row mem
        exact List.all_eq_true.mp pass row mem
      have key (q : Int) (hq : q∈p.1.1) : (I q).length≤n := by
        have hit : (I q).length∈p.1.1.map (fun x => (I x).length) := List.mem_map_of_mem hq
        exact ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ hit).trans (sum_length_le_length_encList I _)).trans keyBits
      have endpoint (z : Int) (hz : z.natAbs≤p.1.2) : (I z).length≤n+1 := by
        have le := (length_encNat_mono hz).trans lim
        rw [length_encNat_eq_size] at le
        rw [length_encIntBin]
        omega
      have rowSize (row : Int×Option ScoreRange) (mem : row∈out) : (Row row).length≤6*(n+1)+3 := by
        have hkey : row.1∈p.1.1 := by
          have q := List.mem_map_of_mem mem (f:=Prod.fst)
          rwa [score_update_keys] at q
        have qSize := key row.1 hkey
        cases row with
        | mk q opt =>
          cases opt with
          | none =>
            change (I q).length≤n at qSize
            rw [length_encPair,encOption_none]
            change 2*(I q).length+1+0≤_
            omega
          | some r =>
            change (I q).length≤n at qSize
            have guard := h (q,some r) mem
            simp only [scoreRangeBound,Bool.and_eq_true,decide_eq_true_eq] at guard
            have lo := endpoint r.1 guard.1
            have hi := endpoint r.2 guard.2
            rw [length_encPair,encOption_some,List.length_cons,length_encPair]
            change 2*(I q).length+1+(2*(I r.1).length+1+(I r.2).length+1)≤_
            omega
      have len : out.length≤n := by rw [score_update_length]; exact count
      have size : (Tab out).length≤n*(2*(6*(n+1)+3)+1) :=
        (length_encList_le Row out rowSize).trans (Nat.mul_le_mul_right _ len)
      rw [encOption_some,List.length_cons]
      change (Tab out).length+1≤(OT (some tab)).length+scoreStateBound n
      unfold scoreStateBound
      omega
    next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_score_run_poly : ComputableInPolyTime boundedScoreRun K OT := by
  let ctx := fst M Vs
  let keys := ctx.fst'
  let start := (optionSome Tab).comp (score_start_poly.comp keys)
  have run := foldlWith_of_bounded_growth (step := boundedScoreStep) ctx
    ((listReverse V).comp (snd M Vs)) start bounded_score_step_poly score_state_bound_poly bounded_score_step_growth
  exact run.of_enc_eq (fun p => by simp only [boundedScoreRun,List.foldr_eq_foldl_reverse,Function.comp_def])

theorem capped_score_run_poly :
    ComputableInPolyTime (fun p : Nat×List JointPoint => cappedScoreRun p.1 p.2)
      (encPair U Vs) OT := by
  let Q := encPair U Vs
  let vs := snd U Vs
  let keys := (map (fst I I)).comp vs
  let budget := (fst U Vs).prod (field_limit_poly.comp keys)
  have found : ComputableInPolyTime (fun p : Nat×List JointPoint => cappedValues p.1 (p.2.map Prod.fst)) Q (encOption Is) :=
    (bounded_values_poly.comp (budget.prod keys)).of_enc_eq (fun p => by
      change (encOption Is (cappedValues p.1 (p.2.map Prod.fst)))=
        encOption Is (boundedValues ((p.1,fieldLimit (p.2.map Prod.fst)),p.2.map Prod.fst))
      rw [bounded_values_exact _ _ (by rfl)])
  let p := fst Q Is
  let carrier := snd Q Is
  let vecs := p.snd'
  let lim := joint_radius_poly.comp vecs
  let run := bounded_score_run_poly.comp ((carrier.prod lim).prod vecs)
  have program := optionElimWithInput (body := fun (p : Nat×List JointPoint) keys =>
    boundedScoreRun ((keys,jointRadius p.2),p.2)) found (const none) run
  exact program.of_enc_eq (fun p => by
    unfold cappedScoreRun
    cases h : cappedValues p.1 (p.2.map Prod.fst) with
    | none => simp
    | some keys =>
      have eq : keys=fieldValues (p.2.map Prod.fst) := by
        rw [capped_values_exact] at h
        split at h
        · exact (Option.some.inj h).symm
        · contradiction
      simp [bounded_score_run_exact keys (jointRadius p.2) p.2 (by rw [eq]; exact fun _ h => h) (by rfl)])

#print axioms score_update_poly
#print axioms bounded_score_run_poly
#print axioms capped_score_run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

