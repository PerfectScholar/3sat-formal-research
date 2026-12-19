import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullRoute
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCount

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev SignPair := (Nat → Int)×(Nat → Int)
abbrev SignPairState := SignHullSummary×SignHullSummary

def signPairBranches : List (Int×Int) := [(1,1),(1,-1),(-1,1),(-1,-1)]

def updateSignPair (u : Nat) (choice : Int×Int) (p : SignPair) : SignPair :=
  (updateSpin p.1 u choice.1,updateSpin p.2 u choice.2)

def midpointChoice (choice : Int×Int) : Int := if choice.1=choice.2 then choice.1 else 0

def labeledSignPairs : Charges → List SignPair
  | []=>[(fun _=>1,fun _=>1)]
  | d::bs=>signPairBranches.flatMap fun b=>(labeledSignPairs bs).map (updateSignPair d.1 b)

theorem sign_pair_branches_valid {b : Int×Int} (mem : b∈signPairBranches) :
    (b.1= -1∨b.1=1) ∧ (b.2= -1∨b.2=1) := by
  simp [signPairBranches] at mem
  rcases mem with h | h | h | h <;> rw [h] <;> simp

theorem update_sign_valid {s : Nat → Int} (valid : SignSpins s) (u : Nat) {v : Int} (choice : v= -1∨v=1) :
    SignSpins (updateSpin s u v) := by
  intro i
  by_cases eq : i=u
  · simpa [updateSpin,eq] using choice
  · simpa [updateSpin,eq] using valid i

theorem labeled_sign_pairs_valid {bs : Charges} {p : SignPair} (mem : p∈labeledSignPairs bs) :
    SignSpins p.1 ∧ SignSpins p.2 := by
  induction bs generalizing p with
  | nil =>
    have eq : p=(fun _=>1,fun _=>1) := by simpa [labeledSignPairs] using mem
    subst p
    exact ⟨by intro i; simp,by intro i; simp⟩
  | cons d bs ih =>
    obtain ⟨b,bm,pm⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,tm,rfl⟩ := List.mem_map.mp pm
    have valid := ih tm
    have choice := sign_pair_branches_valid bm
    exact ⟨update_sign_valid valid.1 d.1 choice.1,update_sign_valid valid.2 d.1 choice.2⟩

theorem labeled_sign_pairs_length (bs : Charges) : (labeledSignPairs bs).length=4^bs.length := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    simp [labeledSignPairs,signPairBranches,ih,pow_succ]
    omega

theorem labeled_sign_pairs_realize (bs : Charges) (unique : (bs.map Prod.fst).Nodup)
    (p : SignPair) (valid : SignSpins p.1 ∧ SignSpins p.2) :
    ∃ t∈labeledSignPairs bs,∀ d∈bs,t.1 d.1=p.1 d.1 ∧ t.2 d.1=p.2 d.1 := by
  induction bs with
  | nil => exact ⟨(fun _=>1,fun _=>1),by simp [labeledSignPairs],by simp⟩
  | cons d bs ih =>
    have nd := List.nodup_cons.mp unique
    obtain ⟨t,tm,same⟩ := ih nd.2
    let b : Int×Int := (p.1 d.1,p.2 d.1)
    let r := updateSignPair d.1 b t
    have bm : b∈signPairBranches := by
      rcases valid.1 d.1 with a | a <;> rcases valid.2 d.1 with c | c <;> simp [b,signPairBranches,a,c]
    refine ⟨r,List.mem_flatMap.mpr ⟨b,bm,List.mem_map_of_mem tm⟩,?_⟩
    intro e em
    rcases List.mem_cons.mp em with rfl | em
    · simp [r,updateSignPair,b,updateSpin]
    · have ne : e.1≠d.1 := by
        intro eq
        exact nd.1 (eq ▸ List.mem_map_of_mem em)
      simpa [r,updateSignPair,updateSpin,ne] using same e em

theorem midpoint_update_pair (p : SignPair) (u : Nat) (b : Int×Int) :
    midSpin (updateSignPair u b p).1 (updateSignPair u b p).2 =
      updateSpin (midSpin p.1 p.2) u (midpointChoice b) := by
  funext i
  by_cases eq : i=u <;> simp [midSpin,updateSignPair,updateSpin,midpointChoice,eq]

theorem field_midpoint_pair (bs : Charges) (p : SignPair) (valid : SignSpins p.1 ∧ SignSpins p.2) :
    fieldRows bs (midSpin p.1 p.2)=signFieldMid (fieldRows bs p.1) (fieldRows bs p.2) := by
  obtain ⟨a,b⟩ := sign_decompose valid.1 valid.2
  have e1 : fieldRows bs p.1=fieldRows bs (midSpin p.1 p.2)+fieldRows bs (diffSpin p.1 p.2) := by
    conv_lhs=>rw [a]
    exact field_add_spin ..
  have e2 : fieldRows bs p.2=fieldRows bs (midSpin p.1 p.2)-fieldRows bs (diffSpin p.1 p.2) := by
    conv_lhs=>rw [b]
    exact field_sub_spin ..
  unfold signFieldMid
  omega

def signPairStates (hs : List SignHullSummary) : List SignPairState :=
  (hs.flatMap fun a=>hs.map fun b=>(a,b)).dedup

theorem sign_pair_states_mem {hs : List SignHullSummary} {k : SignPairState} :
    k∈signPairStates hs↔k.1∈hs ∧ k.2∈hs := by
  constructor
  · intro h
    obtain ⟨a,am,bm⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
    obtain ⟨b,bmem,rfl⟩ := List.mem_map.mp bm
    exact ⟨am,bmem⟩
  · rintro ⟨a,b⟩
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨k.1,a,List.mem_map.mpr ⟨k.2,b,by cases k; rfl⟩⟩

def signPairHullKey (rs : Ramps) (bs : Charges) (cs : SpinConditions) (p : SignPair) : Option SignPairState :=
  if localSpinConditions bs cs (midSpin p.1 p.2) then
    (signSpinHullKey rs bs p.1).bind fun a=>(signSpinHullKey rs bs p.2).map fun b=>(a,b)
  else none

def signPairBranchKey (rs : Ramps) (hs : List SignHullSummary) (cs : SpinConditions)
    (d : Nat×Int) (b : Int×Int) (key : Option SignPairState) : Option SignPairState :=
  if spinAllows cs d.1 (midpointChoice b) then
    key.bind fun k=>
      (signHullTarget rs d.2 hs (d.2*b.1) k.1).bind fun a=>
        (signHullTarget rs d.2 hs (d.2*b.2) k.2).map fun c=>(a,c)
  else none

def signPairSpinKeys (rs : Ramps) (bs : Charges) (cs : SpinConditions) : List (Option SignPairState) :=
  (labeledSignPairs bs).map (signPairHullKey rs bs cs)

theorem sign_pair_key_branch {rs : Ramps} {d : Nat×Int} {bs : Charges} {hs : List SignHullSummary}
    (away : d.1∉bs.map Prod.fst) (prior : signHullRun rs (bs.map Prod.snd)=some hs)
    (cs : SpinConditions) (p : SignPair) (b : Int×Int) :
    signPairHullKey rs (d::bs) cs (updateSignPair d.1 b p)=
      signPairBranchKey rs hs cs d b (signPairHullKey rs bs cs p) := by
  have localEq : localSpinConditions (d::bs) cs
      (midSpin (updateSignPair d.1 b p).1 (updateSignPair d.1 b p).2)=
      (spinAllows cs d.1 (midpointChoice b) && localSpinConditions bs cs (midSpin p.1 p.2)) := by
    rw [midpoint_update_pair]
    change (spinAllows cs d.1 (updateSpin (midSpin p.1 p.2) d.1 (midpointChoice b) d.1) &&
      localSpinConditions bs cs (updateSpin (midSpin p.1 p.2) d.1 (midpointChoice b)))=_
    rw [local_conditions_agree bs cs (zero_head_update away _ _)]
    simp [updateSpin]
  have k1 : signSpinHullKey rs bs (updateSpin p.1 d.1 b.1)=signSpinHullKey rs bs p.1 :=
    sign_spin_hull_key_agrees rs bs (zero_head_update away _ _)
  have k2 : signSpinHullKey rs bs (updateSpin p.2 d.1 b.2)=signSpinHullKey rs bs p.2 :=
    sign_spin_hull_key_agrees rs bs (zero_head_update away _ _)
  unfold signPairHullKey signPairBranchKey
  rw [localEq]
  simp only [updateSignPair,signSpinHullKey,prior,Option.bind_some,k1,k2,updateSpin,ite_true]
  cases spinAllows cs d.1 (midpointChoice b) <;> cases localSpinConditions bs cs (midSpin p.1 p.2) <;>
    simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,Option.bind_none]
  cases signSpinHullKey rs bs p.1 <;> cases signSpinHullKey rs bs p.2 <;> simp

theorem sign_pair_spin_keys_cons {rs : Ramps} {bs : Charges} {d : Nat×Int} {hs : List SignHullSummary}
    (away : d.1∉bs.map Prod.fst) (prior : signHullRun rs (bs.map Prod.snd)=some hs) (cs : SpinConditions) :
    signPairSpinKeys rs (d::bs) cs=signPairBranches.flatMap fun b=>
      (signPairSpinKeys rs bs cs).map (signPairBranchKey rs hs cs d b) := by
  unfold signPairSpinKeys
  change ((signPairBranches.flatMap fun b=>(labeledSignPairs bs).map (updateSignPair d.1 b)).map
    (signPairHullKey rs (d::bs) cs))=_
  rw [List.map_flatMap]
  congr 1
  funext b
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro p _
  exact sign_pair_key_branch away prior cs p b

theorem sign_pair_key_exact {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (hit : signHullRun rs (bs.map Prod.snd)=some hs) (cs : SpinConditions) (p : SignPair)
    (valid : SignSpins p.1 ∧ SignSpins p.2) {k : SignPairState} (key : signPairHullKey rs bs cs p=some k) :
    k∈signPairStates hs ∧
      k.1.1.1 ≤ fieldRows bs p.1 ∧ fieldRows bs p.1 ≤ k.1.1.2 ∧
      k.2.1.1 ≤ fieldRows bs p.2 ∧ fieldRows bs p.2 ≤ k.2.1.2 := by
  obtain ⟨a,am,ak,al,ah⟩ := sign_spin_hull_key_exact hit p.1 valid.1
  obtain ⟨b,bm,bk,bl,bh⟩ := sign_spin_hull_key_exact hit p.2 valid.2
  unfold signPairHullKey at key
  rw [ak,bk] at key
  split at key
  · have eq : (a,b)=k := Option.some.inj key
    subst k
    exact ⟨sign_pair_states_mem.mpr ⟨am,bm⟩,al,ah,bl,bh⟩
  · contradiction

theorem sign_pair_keys_supported {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (hit : signHullRun rs (bs.map Prod.snd)=some hs) (cs : SpinConditions) {k : SignPairState}
    (h : some k∈signPairSpinKeys rs bs cs) : k∈signPairStates hs := by
  obtain ⟨p,pm,key⟩ := List.mem_map.mp h
  exact (sign_pair_key_exact hit cs p (labeled_sign_pairs_valid pm) key).1

theorem sign_pair_key_exists {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (hit : signHullRun rs (bs.map Prod.snd)=some hs) (p : SignPair)
    (valid : SignSpins p.1 ∧ SignSpins p.2) :
    ∃ k∈signPairStates hs,signPairHullKey rs bs [] p=some k := by
  obtain ⟨a,am,ak,_,_⟩ := sign_spin_hull_key_exact hit p.1 valid.1
  obtain ⟨b,bm,bk,_,_⟩ := sign_spin_hull_key_exact hit p.2 valid.2
  have empty : localSpinConditions bs [] (midSpin p.1 p.2)=true := by
    apply List.all_eq_true.mpr
    intro d _
    rfl
  exact ⟨(a,b),sign_pair_states_mem.mpr ⟨am,bm⟩,by simp [signPairHullKey,empty,ak,bk]⟩

#print axioms labeled_sign_pairs_realize
#print axioms field_midpoint_pair
#print axioms sign_pair_spin_keys_cons
#print axioms sign_pair_keys_supported
#print axioms sign_pair_key_exists

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

