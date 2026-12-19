import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffine

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev SpinConditions := List (Nat×Int)

def spinAllows (cs : SpinConditions) (u : Nat) (v : Int) : Bool :=
  cs.all fun c => c.1!=u || c.2==v

def localSpinConditions (bs : Charges) (cs : SpinConditions) (s : Nat→Int) : Bool :=
  bs.all fun d=>spinAllows cs d.1 (s d.1)

def conditionsHold (cs : SpinConditions) (s : Nat→Int) : Bool :=
  cs.all fun c=>c.2==s c.1

def conditionsSupported (bs : Charges) (cs : SpinConditions) : Prop :=
  ∀ c∈cs,c.1∈bs.map Prod.fst

theorem local_conditions_exact {bs : Charges} {cs : SpinConditions} (support : conditionsSupported bs cs)
    (s : Nat→Int) : localSpinConditions bs cs s=conditionsHold cs s := by
  apply Bool.eq_iff_iff.mpr
  simp only [localSpinConditions,conditionsHold,List.all_eq_true]
  constructor
  · intro all c cm
    obtain ⟨d,dm,label⟩ := List.mem_map.mp (support c cm)
    have h := List.all_eq_true.mp (all d dm) c cm
    simpa [label] using h
  · intro all d dm
    apply List.all_eq_true.mpr
    intro c cm
    by_cases same : c.1=d.1
    · have eq := beq_iff_eq.mp (all c cm)
      simp [same,eq]
    · simp [same]

theorem local_conditions_agree (bs : Charges) (cs : SpinConditions) {s t : Nat→Int}
    (same : ∀ d∈bs,t d.1=s d.1) : localSpinConditions bs cs t=localSpinConditions bs cs s := by
  apply Bool.eq_iff_iff.mpr
  simp only [localSpinConditions,List.all_eq_true]
  constructor
  · intro all d h
    rw [← same d h]
    exact all d h
  · intro all d h
    rw [same d h]
    exact all d h

def labeledSpins : Charges→List (Nat→Int)
  | []=>[fun _=>0]
  | d::bs =>
    let ss := labeledSpins bs
    ss.map (fun s=>updateSpin s d.1 0) ++
    ss.map (fun s=>updateSpin s d.1 1) ++
    ss.map (fun s=>updateSpin s d.1 (-1))

theorem labeled_spins_length (bs : Charges) : (labeledSpins bs).length=3^bs.length := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    simp [labeledSpins,ih,pow_succ]
    omega

theorem labeled_spins_valid (bs : Charges) {s : Nat→Int} (mem : s∈labeledSpins bs) : Ternary s := by
  induction bs generalizing s with
  | nil =>
    have eq : s=(fun _=>0) := by simpa [labeledSpins] using mem
    subst s
    intro i
    simp
  | cons d bs ih =>
    simp only [labeledSpins,List.mem_append,List.mem_map] at mem
    rcases mem with ((⟨t,mt,rfl⟩ | ⟨t,mt,rfl⟩) | ⟨t,mt,rfl⟩)
    all_goals exact update_ternary (ih mt) (by simp [SpinValue])

theorem labeled_spins_realize (bs : Charges) (unique : (bs.map Prod.fst).Nodup)
    (s : Nat→Int) (valid : Ternary s) :
    ∃ t∈labeledSpins bs,∀ d∈bs,t d.1=s d.1 := by
  induction bs with
  | nil => exact ⟨fun _=>0,by simp [labeledSpins],by simp⟩
  | cons d bs ih =>
    have nd := List.nodup_cons.mp unique
    obtain ⟨t,mem,same⟩ := ih nd.2
    let u := updateSpin t d.1 (s d.1)
    have validU : u∈labeledSpins (d::bs) := by
      change updateSpin t d.1 (s d.1)∈_
      rcases valid d.1 with h | h | h
      · rw [h]
        exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem mem))
      · rw [h]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map_of_mem mem))))
      · rw [h]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map_of_mem mem))))
    refine ⟨u,validU,?_⟩
    intro e used
    rcases List.mem_cons.mp used with rfl | h
    · simp [u,updateSpin]
    · exact (zero_head_update nd.1 t (s d.1) e h).trans (same e h)

def selectedFiberSpins (bs : Charges) (cs : SpinConditions) (q : Int) : List (Nat→Int) :=
  (labeledSpins bs).filter fun s=>(fieldRows bs s==q) && localSpinConditions bs cs s

def exactFiberCount (bs : Charges) (cs : SpinConditions) (q : Int) : Nat :=
  (selectedFiberSpins bs cs q).length

theorem selected_fiber_spins_mem {bs : Charges} {cs : SpinConditions} {q : Int} {s : Nat→Int} :
    s∈selectedFiberSpins bs cs q↔
      s∈labeledSpins bs ∧ fieldRows bs s=q ∧ localSpinConditions bs cs s=true := by
  simp [selectedFiberSpins,List.mem_filter,Bool.and_eq_true,beq_iff_eq]

theorem exact_fiber_count_empty {bs : Charges} {cs : SpinConditions} {q : Int}
    (away : q∉fieldValues (bs.map Prod.snd)) : exactFiberCount bs cs q=0 := by
  unfold exactFiberCount
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s mem
  obtain ⟨hs,eq,_⟩ := selected_fiber_spins_mem.mp mem
  exact away (eq ▸ actual_field_values bs s (labeled_spins_valid bs hs))

def countBranch (cs : SpinConditions) (d : Nat×Int) (v : Int) (count : Nat) : Nat :=
  if spinAllows cs d.1 v then count else 0

theorem exact_fiber_count_branch (d : Nat×Int) (bs : Charges) (cs : SpinConditions) (q v : Int)
    (away : d.1∉bs.map Prod.fst) :
    (((labeledSpins bs).map (fun s=>updateSpin s d.1 v)).filter
      fun s=>(fieldRows (d::bs) s==q) && localSpinConditions (d::bs) cs s).length=
      countBranch cs d v (exactFiberCount bs cs (q-d.2*v)) := by
  have field (s : Nat→Int) :
      fieldRows (d::bs) (updateSpin s d.1 v)=d.2*v+fieldRows bs s := by
    change d.2*updateSpin s d.1 v d.1+fieldRows bs (updateSpin s d.1 v)=_
    rw [field_agrees bs (zero_head_update away s v)]
    simp [updateSpin]
  have test (s : Nat→Int) :
      localSpinConditions (d::bs) cs (updateSpin s d.1 v)=
        (spinAllows cs d.1 v && localSpinConditions bs cs s) := by
    change (spinAllows cs d.1 (updateSpin s d.1 v d.1) &&
      localSpinConditions bs cs (updateSpin s d.1 v))=_
    rw [local_conditions_agree bs cs (zero_head_update away s v)]
    simp [updateSpin]
  rw [List.filter_map,List.length_map]
  by_cases allowed : spinAllows cs d.1 v=true
  · rw [countBranch,ite_eq_left allowed]
    unfold exactFiberCount selectedFiberSpins
    congr 1
    apply List.filter_congr
    intro s _
    simp only [Function.comp_apply,field,test,allowed,Bool.true_and]
    have eq : (d.2*v+fieldRows bs s==q)=(fieldRows bs s==(q-d.2*v)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    rw [eq]
  · rw [countBranch,ite_eq_right allowed]
    have no : spinAllows cs d.1 v=false := Bool.eq_false_iff.mpr allowed
    simp only [Function.comp_def,field,test,no,Bool.false_and,Bool.and_false,List.filter_false,List.length_nil]

theorem exact_fiber_count_cons (d : Nat×Int) (bs : Charges) (cs : SpinConditions) (q : Int)
    (away : d.1∉bs.map Prod.fst) :
    exactFiberCount (d::bs) cs q=
      countBranch cs d 0 (exactFiberCount bs cs q)+
      countBranch cs d 1 (exactFiberCount bs cs (q-d.2))+
      countBranch cs d (-1) (exactFiberCount bs cs (q+d.2)) := by
  unfold exactFiberCount selectedFiberSpins
  simp only [labeledSpins,List.filter_append,List.length_append]
  have a := exact_fiber_count_branch d bs cs q 0 away
  have b := exact_fiber_count_branch d bs cs q 1 away
  have c := exact_fiber_count_branch d bs cs q (-1) away
  simp only [mul_zero,sub_zero,mul_one,mul_neg_one,sub_neg_eq_add] at a b c
  rw [a,b,c]
  rfl

abbrev FiberCountTable := List (Int×Nat)

def fiberCountLookup (table : FiberCountTable) (q : Int) : Nat :=
  ((table.find? fun p=>p.1==q).map Prod.snd).getD 0

def fiberCountTable (keys : List Int) (f : Int→Nat) : FiberCountTable :=
  keys.map fun q=>(q,f q)

theorem fiber_count_lookup_table (keys : List Int) (f : Int→Nat) (q : Int) :
    fiberCountLookup (fiberCountTable keys f) q=if q∈keys then f q else 0 := by
  induction keys with
  | nil => simp [fiberCountLookup,fiberCountTable]
  | cons k keys ih =>
    by_cases same : k=q
    · subst k
      simp [fiberCountLookup,fiberCountTable]
    · have ne : (k==q)=false := by simp [same]
      simp only [fiberCountLookup,fiberCountTable,List.map_cons,List.find?_cons,ne,List.mem_cons,Ne.symm same,false_or] at ih ⊢
      exact ih

def fiberCountStart (keys : List Int) : FiberCountTable :=
  fiberCountTable keys fun q=>if q=0 then 1 else 0

def fiberCountUpdate (keys : List Int) (cs : SpinConditions) (d : Nat×Int) (table : FiberCountTable) : FiberCountTable :=
  fiberCountTable keys fun q=>
    countBranch cs d 0 (fiberCountLookup table q)+
    countBranch cs d 1 (fiberCountLookup table (q-d.2))+
    countBranch cs d (-1) (fiberCountLookup table (q+d.2))

def fiberCountRun (keys : List Int) (cs : SpinConditions) : Charges→FiberCountTable
  | []=>fiberCountStart keys
  | d::bs=>fiberCountUpdate keys cs d (fiberCountRun keys cs bs)

theorem fiber_count_run_exact (keys : List Int) (cs : SpinConditions) (bs : Charges)
    (unique : (bs.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues (bs.map Prod.snd),q∈keys) (q : Int) :
    fiberCountLookup (fiberCountRun keys cs bs) q=exactFiberCount bs cs q := by
  induction bs generalizing q with
  | nil =>
    rw [fiberCountRun,fiberCountStart,fiber_count_lookup_table]
    by_cases zero : q=0
    · subst q
      have mem := cover 0 (by simp [fieldValues])
      simp [mem,exactFiberCount,selectedFiberSpins,labeledSpins,localSpinConditions,fieldRows]
    · have nq : (0:Int)≠q := Ne.symm zero
      by_cases mem : q∈keys <;> simp [mem,zero,nq,exactFiberCount,selectedFiberSpins,labeledSpins,localSpinConditions,fieldRows]
  | cons d bs ih =>
    have nd := List.nodup_cons.mp unique
    have sub : ∀ q∈fieldValues (bs.map Prod.snd),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem d.2 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    rw [fiberCountRun,fiberCountUpdate,fiber_count_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem,ih nd.2 sub,ih nd.2 sub,ih nd.2 sub,exact_fiber_count_cons d bs cs q nd.1]
    · rw [ite_eq_right mem,exact_fiber_count_empty (fun h=>mem (cover q h))]

#print axioms labeled_spins_realize
#print axioms exact_fiber_count_cons
#print axioms fiber_count_run_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
