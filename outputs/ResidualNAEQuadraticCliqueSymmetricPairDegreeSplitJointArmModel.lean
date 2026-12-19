import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
open scoped BigOperators

set_option maxHeartbeats 3800000

abbrev Members := List (Nat × Int)

def groupNames (cs : Members) : List Nat := cs.map Prod.fst

def baseRadius (bs : Charges) : Nat := (bs.map fun d => d.2.natAbs).sum

def groupInput (m : Model) (cs : Members) : ScaledCenters :=
  cs.map fun r => (localDiag m r.1,r.2.natAbs)

def GroupValid (m : Model) (bs : Charges) (cs : Members) : Prop :=
  (groupNames cs).Nodup ∧
    (∀ d ∈ bs, d.1 ∉ groupNames cs) ∧
    (∀ r ∈ cs, ∀ s : Nat → Int, fieldRows (incidentRows m r.1) s = r.2*fieldRows bs s)

def clearSpin (us : List Nat) (s : Nat → Int) : Nat → Int :=
  fun i => if i ∈ us then 0 else s i

def clearModel (m : Model) (us : List Nat) : Model :=
  (m.1.filter fun d => !us.contains d.1,m.2.filter fun w => !us.contains w.1.1 && !us.contains w.1.2)

theorem clear_model_energy (m : Model) (us : List Nat) (s : Nat → Int) :
    energy (clearModel m us) s = energy m (clearSpin us s) := by
  have unaryRows : ∀ ds : Charges,
      ((ds.filter fun d => !us.contains d.1).map (unary s)).sum =
        (ds.map (unary (clearSpin us s))).sum := by
    intro ds
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp at ih
      by_cases h : d.1 ∈ us <;> simp [clearSpin,unary,h,ih]
  have bondRows : ∀ ws : List Coupling,
      ((ws.filter fun w => !us.contains w.1.1 && !us.contains w.1.2).map (bond s)).sum =
        (ws.map (bond (clearSpin us s))).sum := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp at ih
      by_cases h : w.1.1 ∈ us <;> by_cases j : w.1.2 ∈ us <;>
        simp [clearSpin,bond,h,j,ih]
  simp only [energy,clearModel,unaryRows,bondRows]

theorem field_agrees (bs : Charges) {s t : Nat → Int}
    (h : ∀ d ∈ bs, t d.1 = s d.1) : fieldRows bs t=fieldRows bs s := by
  unfold fieldRows
  congr 1
  apply List.map_congr_left
  intro d hd
  rw [h d hd]

theorem group_tail {m : Model} {bs : Charges} {r : Nat × Int} {cs : Members}
    (h : GroupValid m bs (r::cs)) : GroupValid m bs cs := by
  obtain ⟨nd,away,fields⟩ := h
  exact ⟨(List.nodup_cons.mp nd).2,fun d hd h => away d hd (List.mem_cons_of_mem _ h),
    fun u hu => fields u (List.mem_cons_of_mem _ hu)⟩

def termCost (m : Model) (bs : Charges) (r : Nat × Int) (s : Nat → Int) : Int :=
  localDiag m r.1*(s r.1)^2+s r.1*(r.2*fieldRows bs s)

def groupCost (m : Model) (bs : Charges) (cs : Members) (s : Nat → Int) : Int :=
  (cs.map fun r => termCost m bs r s).sum

theorem group_decomposition {m : Model} {bs : Charges} {cs : Members} (h : GroupValid m bs cs)
    (s : Nat → Int) : energy m s = energy (clearModel m (groupNames cs)) s+groupCost m bs cs s := by
  induction cs generalizing s with
  | nil =>
    simp [groupCost,groupNames,clear_model_energy]
    congr 1
  | cons r cs ih =>
    let t := updateSpin s r.1 0
    have field : fieldRows bs t=fieldRows bs s := by
      apply field_agrees
      intro d hd
      have away := h.2.1 d hd
      have ne : d.1 ≠ r.1 := by
        intro same
        exact away (by simp [groupNames,same])
      simp [t,updateSpin,ne]
    have rest := ih (group_tail h) t
    have delta := energy_update_delta m r.1 s 0
    rw [h.2.2 r List.mem_cons_self s] at delta
    have clearEq : clearSpin (groupNames cs) t = clearSpin (groupNames (r::cs)) s := by
      funext i
      change (if i ∈ groupNames cs then 0 else t i) = (if i ∈ r.1::groupNames cs then 0 else s i)
      by_cases a : i=r.1 <;> by_cases b : i ∈ groupNames cs <;>
        simp [t,updateSpin,a,b]
    rw [clear_model_energy,clearEq,← clear_model_energy] at rest
    have costEq : groupCost m bs cs t=groupCost m bs cs s := by
      unfold groupCost
      congr 1
      apply List.map_congr_left
      intro c hc
      have ir : c.1 ≠ r.1 := by
        intro same
        exact (List.nodup_cons.mp h.1).1 (same ▸ List.mem_map_of_mem hc)
      simp [termCost,field,t,updateSpin,ir]
    rw [costEq] at rest
    simp only [groupCost,List.map_cons,List.sum_cons,termCost] at rest ⊢
    change energy m t-energy m s = _ at delta
    linarith only [rest,delta]

theorem field_radius (bs : Charges) (s : Nat → Int) (valid : Ternary s) :
    (fieldRows bs s).natAbs ≤ baseRadius bs := by
  have bound : |fieldRows bs s| ≤ (baseRadius bs:Int) := by
    induction bs with
    | nil => simp [fieldRows,baseRadius]
    | cons d bs ih =>
      have hd : |d.2*s d.1| ≤ |d.2| := by
        rcases valid d.1 with h | h | h <;> rw [h] <;> simp
      have tri := abs_add_le (d.2*s d.1) (fieldRows bs s)
      simp only [fieldRows,baseRadius,List.map_cons,List.sum_cons,Nat.cast_add,Int.natCast_natAbs] at ih ⊢ tri
      omega
  rw [← Int.natCast_natAbs] at bound
  exact_mod_cast bound

theorem local_value (a sg h : Int) :
    projected a sg 0 h 0 = centerValue (a,sg.natAbs) h.natAbs := by
  simp [projected,centerValue,abs_mul]

theorem group_cost_lower (m : Model) (bs : Charges) (cs : Members) (s : Nat → Int)
    (valid : Ternary s) : centerListValue (groupInput m cs) (fieldRows bs s).natAbs ≤ groupCost m bs cs s := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    have h := projected_lower (localDiag m r.1) r.2 0 (s r.1) (fieldRows bs s) 0 (valid r.1)
    rw [local_value] at h
    simp only [centerCost,mul_zero,add_zero] at h
    simp only [centerListValue,groupInput,groupCost,List.map_cons,List.sum_cons,termCost] at ih ⊢
    omega

def centerChoice (m : Model) (bs : Charges) (s : Nat → Int) (r : Nat × Int) : Int :=
  bestSpin (localDiag m r.1) r.2 0 (fieldRows bs s) 0

def optimizeGroup (m : Model) (bs : Charges) (s : Nat → Int) : Members → Nat → Int
  | [] => s
  | r::cs => updateSpin (optimizeGroup m bs s cs) r.1 (centerChoice m bs s r)

theorem optimize_agrees (m : Model) (bs : Charges) (s : Nat → Int) (cs : Members) {i : Nat}
    (away : i ∉ groupNames cs) : optimizeGroup m bs s cs i=s i := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    have off : i ≠ r.1 ∧ i ∉ groupNames cs := by simpa [groupNames] using away
    simp [optimizeGroup,updateSpin,off.1,ih off.2]

theorem optimize_prescribes (m : Model) (bs : Charges) (s : Nat → Int) {cs : Members}
    (nd : (groupNames cs).Nodup) {r : Nat × Int} (hr : r ∈ cs) :
    optimizeGroup m bs s cs r.1=centerChoice m bs s r := by
  induction cs with
  | nil => simp at hr
  | cons c cs ih =>
    rcases List.mem_cons.mp hr with same | seen
    · subst c
      simp [optimizeGroup,updateSpin]
    · have away : r.1 ≠ c.1 := by
        intro eq
        exact (List.nodup_cons.mp nd).1 (eq ▸ List.mem_map_of_mem seen)
      simp [optimizeGroup,updateSpin,away,ih (List.nodup_cons.mp nd).2 seen]

theorem optimize_ternary (m : Model) (bs : Charges) (s : Nat → Int) (cs : Members) (valid : Ternary s) :
    Ternary (optimizeGroup m bs s cs) := by
  induction cs with
  | nil => exact valid
  | cons r cs ih => exact update_ternary ih (best_spin_value ..)

theorem optimize_field {m : Model} {bs : Charges} {cs : Members} (h : GroupValid m bs cs) (s : Nat → Int) :
    fieldRows bs (optimizeGroup m bs s cs)=fieldRows bs s :=
  field_agrees bs (fun d hd => optimize_agrees m bs s cs (h.2.1 d hd))

theorem optimize_clear (m : Model) (bs : Charges) (cs : Members) (s : Nat → Int) :
    energy (clearModel m (groupNames cs)) (optimizeGroup m bs s cs)=
      energy (clearModel m (groupNames cs)) s := by
  rw [clear_model_energy,clear_model_energy]
  congr 1
  funext i
  by_cases h : i ∈ groupNames cs
  · simp [clearSpin,h]
  · simp [clearSpin,h,optimize_agrees m bs s cs h]

theorem optimize_attains {m : Model} {bs : Charges} {cs : Members} (h : GroupValid m bs cs) (s : Nat → Int) :
    groupCost m bs cs (optimizeGroup m bs s cs) =
      centerListValue (groupInput m cs) (fieldRows bs s).natAbs := by
  unfold groupCost centerListValue groupInput
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  have witness := best_spin_exact (localDiag m r.1) r.2 0 (fieldRows bs s) 0
  rw [local_value] at witness
  simp only [centerCost,mul_zero,add_zero] at witness
  simp only [Function.comp_def,termCost,optimize_field h,optimize_prescribes m bs s h.1 hr]
  exact witness

def squareRows (bs : Charges) (q : Nat) : List Coupling :=
  bs.flatMap fun d => bs.map fun e => ((d.1,e.1),-(q:Int)*d.2*e.2)

theorem square_rows_energy (bs : Charges) (q : Nat) (s : Nat → Int) :
    ((squareRows bs q).map (bond s)).sum=-(q:Int)*(fieldRows bs s)^2 := by
  have inner (d : Nat × Int) (es : Charges) :
      ((es.map fun e => ((d.1,e.1),-(q:Int)*d.2*e.2)).map (bond s)).sum =
        -(q:Int)*(d.2*s d.1)*fieldRows es s := by
    induction es with
    | nil => simp [fieldRows]
    | cons e es ih =>
      simp only [List.map_cons,List.sum_cons,ih,bond,fieldRows]
      ring
  have outer (ds : Charges) :
      (((ds.flatMap fun d => bs.map fun e => ((d.1,e.1),-(q:Int)*d.2*e.2))).map (bond s)).sum =
        -(q:Int)*fieldRows ds s*fieldRows bs s := by
    induction ds with
    | nil => simp [fieldRows]
    | cons d ds ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,inner,ih]
      simp only [fieldRows,List.map_cons,List.sum_cons]
      ring
  rw [squareRows,outer]
  ring

def jointModel (m : Model) (bs : Charges) (cs : Members) : Model :=
  let cleared := clearModel m (groupNames cs)
  (cleared.1,cleared.2++squareRows bs (slope (normalizedRamps (groupInput m cs))))

def jointThreshold (m : Model) (cs : Members) (threshold : Int) : Int :=
  threshold-listOffset (groupInput m cs)

theorem joint_model_energy (m : Model) (bs : Charges) (cs : Members) (s : Nat → Int) :
    energy (jointModel m bs cs) s =
      energy (clearModel m (groupNames cs)) s-
        (slope (normalizedRamps (groupInput m cs)):Int)*(fieldRows bs s)^2 := by
  simp only [jointModel,energy,List.map_append,List.sum_append,square_rows_energy]
  ring

theorem joint_feasible {m : Model} {bs : Charges} {cs : Members} (valid : GroupValid m bs cs)
    (closed : scaledCheck (groupInput m cs,baseRadius bs)=true) (threshold : Int) :
    (∃ s : Nat → Int, Ternary s ∧ energy m s < threshold) ↔
      ∃ s : Nat → Int, Ternary s ∧ energy (jointModel m bs cs) s < jointThreshold m cs threshold := by
  have profile (s : Nat → Int) (hs : Ternary s) :
      centerListValue (groupInput m cs) (fieldRows bs s).natAbs =
        listOffset (groupInput m cs)-(slope (normalizedRamps (groupInput m cs)):Int)*(fieldRows bs s)^2 := by
    have h := (scaled_check_exact _).mp closed (fieldRows bs s).natAbs (field_radius bs s hs)
    simpa only [Int.natCast_natAbs,sq_abs] using h
  constructor
  · rintro ⟨s,hs,paid⟩
    refine ⟨s,hs,?_⟩
    have orig := group_decomposition valid s
    have lower := group_cost_lower m bs cs s hs
    rw [profile s hs] at lower
    rw [joint_model_energy,jointThreshold]
    omega
  · rintro ⟨s,hs,paid⟩
    let t := optimizeGroup m bs s cs
    have ht := optimize_ternary m bs s cs hs
    have orig := group_decomposition valid t
    change energy m t = _ at orig
    rw [show groupCost m bs cs t = _ from optimize_attains valid s,
      show energy (clearModel m (groupNames cs)) t = _ from optimize_clear m bs cs s,profile s hs] at orig
    rw [joint_model_energy,jointThreshold] at paid
    exact ⟨t,ht,by omega⟩

#print axioms group_decomposition
#print axioms optimize_attains
#print axioms square_rows_energy
#print axioms joint_feasible

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

