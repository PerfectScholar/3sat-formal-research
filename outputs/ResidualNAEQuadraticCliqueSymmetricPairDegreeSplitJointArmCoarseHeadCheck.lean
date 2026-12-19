import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSpins
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadAffineInterval

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def coarseHeadCap (rs : Ramps) (bs : Charges) : Nat :=
  (2*(rs.length+1)*(2*bs.length+3))^2

def coarseOriginalVectors (t : Nat) (bs : Charges) : List JointPoint :=
  pairedVectors (fun w => w/(t:Int)) (fun w => w) bs

def coarseCorrectedVectors (rs : Ramps) (d : Nat×Int) (t : Nat) (a : Int) (bs : Charges) : List JointPoint :=
  pairedVectors (fun w => w/(t:Int)) (fun w => patchPairValue rs d.2 w-a*w) bs

def FiberHeadFits (rs : Ramps) (d : Nat×Int) (t : Nat) (bs : Charges) (q : Int) : Prop :=
  ∀ s : Nat→Int, Ternary s → fieldRows (roundedCoarse t bs) s=q →
    patchPairValue rs d.2 (fieldRows bs s)=derivativeField rs d bs s

def fiberHeadCheck (rs : Ramps) (d : Nat×Int) (t cap : Nat) (bs : Charges)
    (row : Int×Option ScoreRange) : Option Bool :=
  match row.2 with
  | none => some true
  | some range =>
    if headIntervalCheck rs d.2 range.1 range.2 then
      let l := headIntervalLine rs d.2 range.1 range.2
      (cappedScoreRun cap (coarseCorrectedVectors rs d t l.1 bs)).map fun tab =>
        scoreLookup tab row.1 == some (l.2,l.2)
    else none

def mergeDecisions (xs : List (Option Bool)) : Option Bool :=
  if xs.any (fun x => x==some false) then some false
  else if xs.all (fun x => x==some true) then some true else none

def coarseHeadCheck (rs : Ramps) (d : Nat×Int) (t : Nat) (bs : Charges) : Option Bool :=
  let cap := coarseHeadCap rs bs
  (cappedScoreRun cap (coarseOriginalVectors t bs)).bind fun table =>
    mergeDecisions (table.map (fiberHeadCheck rs d t cap bs))

theorem exact_range_singleton {P : Int→Prop} {o : Option ScoreRange}
    (fit : RangeExact P o) (nonempty : ∃ x,P x) (b : Int) :
    o=some (b,b) ↔ ∀ x,P x → x=b := by
  cases o with
  | none =>
    obtain ⟨x,hx⟩ := nonempty
    exact False.elim (fit x hx)
  | some p =>
    constructor
    · intro eq x hx
      have bounds := fit.2.2 x hx
      have same : p=(b,b) := Option.some.inj eq
      rw [same] at bounds
      omega
    · intro h
      have lo := h p.1 fit.1
      have hi := h p.2 fit.2.1
      exact congrArg some (Prod.ext lo hi)

theorem original_vectors_keys (t : Nat) (bs : Charges) :
    (coarseOriginalVectors t bs).map Prod.fst=(roundedCoarse t bs).map Prod.snd := by
  exact paired_keys _ _ _

theorem corrected_vectors_keys (rs : Ramps) (d : Nat×Int) (t : Nat) (a : Int) (bs : Charges) :
    (coarseCorrectedVectors rs d t a bs).map Prod.fst=(coarseOriginalVectors t bs).map Prod.fst := by
  rw [coarseCorrectedVectors,coarseOriginalVectors,paired_keys,paired_keys]

theorem original_vector_actual (t : Nat) (bs : Charges) (s : Nat→Int) (valid : Ternary s) :
    pointScore (coarseOriginalVectors t bs) (fieldRows (roundedCoarse t bs) s) (fieldRows bs s) := by
  have h := actual_paired_point (fun w => w/(t:Int)) (fun w => w) bs s valid
  rw [transformed_identity] at h
  exact h

theorem original_vector_realized (t : Nat) (bs : Charges) (unique : (bs.map Prod.fst).Nodup)
    {q h : Int} (hit : pointScore (coarseOriginalVectors t bs) q h) :
    ∃ s : Nat→Int, Ternary s ∧ q=fieldRows (roundedCoarse t bs) s ∧ h=fieldRows bs s := by
  obtain ⟨s,valid,a,b⟩ := paired_point_realized (fun w => w/(t:Int)) (fun w => w) bs unique hit
  rw [transformed_identity] at b
  exact ⟨s,valid,a,b⟩

theorem corrected_vector_actual (rs : Ramps) (d : Nat×Int) (t : Nat) (a : Int) (bs : Charges)
    (s : Nat→Int) (valid : Ternary s) :
    pointScore (coarseCorrectedVectors rs d t a bs) (fieldRows (roundedCoarse t bs) s)
      (derivativeField rs d bs s-a*fieldRows bs s) := by
  have h := actual_paired_point (fun w => w/(t:Int)) (fun w => patchPairValue rs d.2 w-a*w) bs s valid
  rw [corrected_derivative_field] at h
  exact h

theorem corrected_vector_realized (rs : Ramps) (d : Nat×Int) (t : Nat) (a : Int) (bs : Charges)
    (unique : (bs.map Prod.fst).Nodup) {q z : Int} (hit : pointScore (coarseCorrectedVectors rs d t a bs) q z) :
    ∃ s : Nat→Int, Ternary s ∧ q=fieldRows (roundedCoarse t bs) s ∧
      z=derivativeField rs d bs s-a*fieldRows bs s := by
  obtain ⟨s,valid,key,score⟩ := paired_point_realized (fun w => w/(t:Int))
    (fun w => patchPairValue rs d.2 w-a*w) bs unique hit
  rw [corrected_derivative_field] at score
  exact ⟨s,valid,key,score⟩

theorem fiber_head_check_exact {rs : Ramps} {d : Nat×Int} {t cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {table : ScoreRangeTable}
    (first : cappedScoreRun cap (coarseOriginalVectors t bs)=some table)
    {row : Int×Option ScoreRange} (mem : row∈table) {out : Bool}
    (hit : fiberHeadCheck rs d t cap bs row=some out) :
    out=true ↔ FiberHeadFits rs d t bs row.1 := by
  have original := capped_score_run_exact cap (coarseOriginalVectors t bs) first row.1
  rw [capped_score_row_lookup cap _ first mem] at original
  rcases row with ⟨q, _ | range⟩
  · have eq : true=out := by simpa [fiberHeadCheck] using hit
    constructor
    · intro _ s valid key
      have actual := original_vector_actual t bs s valid
      rw [key] at actual
      exact False.elim (original _ actual)
    · intro _
      exact eq.symm
  · let l := headIntervalLine rs d.2 range.1 range.2
    by_cases pass : headIntervalCheck rs d.2 range.1 range.2=true
    · cases h : cappedScoreRun cap (coarseCorrectedVectors rs d t l.1 bs) with
      | none =>
        have bad : fiberHeadCheck rs d t cap bs (q,some range)=none := by
          simp [fiberHeadCheck,pass,l,h]
        rw [bad] at hit
        contradiction
      | some tab =>
        have eq : (scoreLookup tab q==some (l.2,l.2))=out := by
          simpa [fiberHeadCheck,pass,l,h] using hit
        have corrected := capped_score_run_exact cap _ h q
        obtain ⟨s,valid,key,hfield⟩ := original_vector_realized t bs unique original.1
        have nonempty : ∃ z,pointScore (coarseCorrectedVectors rs d t l.1 bs) q z := by
          have actual := corrected_vector_actual rs d t l.1 bs s valid
          rw [← key] at actual
          exact ⟨_,actual⟩
        have rangeEq := exact_range_singleton corrected nonempty l.2
        have lineAt (s : Nat→Int) (valid : Ternary s) (key : fieldRows (roundedCoarse t bs) s=q) :
            patchPairValue rs d.2 (fieldRows bs s)=affineAt l (fieldRows bs s) := by
          have a := original_vector_actual t bs s valid
          rw [key] at a
          have bounds := original.2.2 _ a
          exact head_interval_check_sound pass _ bounds.1 bounds.2
        rw [← eq,beq_iff_eq,rangeEq]
        constructor
        · intro all s valid key
          have actual := corrected_vector_actual rs d t l.1 bs s valid
          rw [key] at actual
          have value := all _ actual
          have profile := lineAt s valid key
          change patchPairValue rs d.2 (fieldRows bs s)=l.1*fieldRows bs s+l.2 at profile
          linarith only [value,profile]
        · intro fit z hz
          obtain ⟨s,valid,key,score⟩ := corrected_vector_realized rs d t l.1 bs unique hz
          have a := fit s valid key.symm
          have profile := lineAt s valid key.symm
          change patchPairValue rs d.2 (fieldRows bs s)=l.1*fieldRows bs s+l.2 at profile
          linarith only [a,profile,score]
    · have bad : fiberHeadCheck rs d t cap bs (q,some range)=none := by
        simp [fiberHeadCheck,pass]
      rw [bad] at hit
      contradiction

theorem merged_decisions_true {xs : List (Option Bool)} (h : mergeDecisions xs=some true) :
    ∀ x∈xs,x=some true := by
  unfold mergeDecisions at h
  split at h
  · contradiction
  · split at h
    next pass => exact fun x hx => beq_iff_eq.mp (List.all_eq_true.mp (decide_eq_true_eq.mp pass) x hx)
    · contradiction

theorem merged_decisions_false {xs : List (Option Bool)} (h : mergeDecisions xs=some false) :
    some false∈xs := by
  unfold mergeDecisions at h
  split at h
  next pass =>
    obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp (decide_eq_true_eq.mp pass)
    rw [beq_iff_eq.mp eq] at hx
    exact hx
  · split at h <;> contradiction

theorem coarse_head_check_exact {rs : Ramps} {d : Nat×Int} {t : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {out : Bool} (hit : coarseHeadCheck rs d t bs=some out) :
    out=true ↔ HeadFits rs d bs := by
  let cap := coarseHeadCap rs bs
  cases first : cappedScoreRun cap (coarseOriginalVectors t bs) with
  | none => simp [coarseHeadCheck,cap,first] at hit
  | some tab =>
    have merged : mergeDecisions (tab.map (fiberHeadCheck rs d t cap bs))=some out := by
      simpa [coarseHeadCheck,cap,first] using hit
    constructor
    · intro yes s valid
      have q := actual_field_values (roundedCoarse t bs) s valid
      rw [← original_vectors_keys t bs] at q
      obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap _ first _ q
      rw [yes] at merged
      have accepted := merged_decisions_true merged _ (List.mem_map_of_mem mem)
      have fit := (fiber_head_check_exact unique first mem accepted).mp rfl
      have eq := fit s valid key.symm
      unfold patchPairValue at eq
      omega
    · intro fit
      cases out with
      | true => rfl
      | false =>
        obtain ⟨row,mem,negative⟩ := List.mem_map.mp (merged_decisions_false merged)
        have localFit : FiberHeadFits rs d t bs row.1 := by
          intro s valid _
          have e := fit s valid
          unfold patchPairValue
          omega
        have bad := (fiber_head_check_exact unique first mem negative).mpr localFit
        contradiction

theorem coarse_head_first_complete {rs : Ramps} {r : Ramp} {bs : Charges}
    (hr : r∈rs) (mass : 0<r.2) (positive : 0<r.1) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    ∃ table,cappedScoreRun (coarseHeadCap rs bs) (coarseOriginalVectors r.1 bs)=some table := by
  apply capped_score_run_complete
  rw [original_vectors_keys]
  exact rounded_coarse_width hr mass positive fit unique

theorem merge_decisions_complete (xs : List (Option Bool))
    (known : ∀ x∈xs,x.isSome=true) : ∃ out,mergeDecisions xs=some out := by
  unfold mergeDecisions
  by_cases neg : xs.any (fun x => x==some false)=true
  · exact ⟨false,by simp [neg]⟩
  · have all : xs.all (fun x => x==some true)=true := by
      apply List.all_eq_true.mpr
      intro x hx
      cases x with
      | none => have h := known none hx; contradiction
      | some b =>
        cases b with
        | true => rfl
        | false =>
          have yes : xs.any (fun x => x==some false)=true :=
            List.any_eq_true.mpr ⟨some false,hx,rfl⟩
          contradiction
    exact ⟨true,by simp [neg,all]⟩

theorem coarse_head_hull_complete {rs : Ramps} {d : Nat×Int} {t : Nat} {bs : Charges}
    {table : ScoreRangeTable}
    (first : cappedScoreRun (coarseHeadCap rs bs) (coarseOriginalVectors t bs)=some table)
    (affine : ∀ row∈table,∀ range, row.2=some range →
      headIntervalCheck rs d.2 range.1 range.2=true) :
    ∃ out,coarseHeadCheck rs d t bs=some out := by
  let cap := coarseHeadCap rs bs
  have known : ∀ x∈table.map (fiberHeadCheck rs d t cap bs),x.isSome=true := by
    intro x hx
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hx
    rcases row with ⟨q, _ | range⟩
    · rfl
    · have h := affine (q,some range) mem range rfl
      let l := headIntervalLine rs d.2 range.1 range.2
      have keys : (coarseOriginalVectors t bs).map Prod.fst=
          (coarseCorrectedVectors rs d t l.1 bs).map Prod.fst :=
        (corrected_vectors_keys rs d t l.1 bs).symm
      obtain ⟨out,success⟩ := capped_score_same_keys_complete cap _ _ keys first
      simp [fiberHeadCheck,h,l,success]
  obtain ⟨out,merged⟩ := merge_decisions_complete _ known
  exact ⟨out,by simp [coarseHeadCheck,first,cap,merged]⟩

theorem coarse_head_controls :
    coarseHeadCheck [(8,1),(24,1),(40,1)] (1,20) 8 [(2,17),(3,18)]=some true ∧
    coarseHeadCheck [(8,1),(24,1),(40,2)] (1,20) 8 [(2,17),(3,18)]=some false ∧
    coarseHeadCheck [(3,3),(9,3)] (1,1) 3 [(2,5),(3,6)]=none := by
  decide

theorem coarse_hull_gap_exact_control :
    SampleFits [(3,3),(9,3)] [(1,1),(2,5),(3,6)] ∧
    coarseHeadCheck [(3,3),(9,3)] (1,1) 3 [(2,5),(3,6)]=none := by
  have fit : SampleFits [(3,3),(9,3)] [(1,1),(2,5),(3,6)] :=
    packed_chain_sound (by decide) (by decide : packedChainCheck [(3,3),(9,3)] 100 [(1,1),(2,5),(3,6)]=true)
  exact ⟨fit,coarse_head_controls.2.2⟩

#print axioms fiber_head_check_exact
#print axioms coarse_head_check_exact
#print axioms coarse_head_first_complete
#print axioms coarse_head_hull_complete
#print axioms coarse_head_controls
#print axioms coarse_hull_gap_exact_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

