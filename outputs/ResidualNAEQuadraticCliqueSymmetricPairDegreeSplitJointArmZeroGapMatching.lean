import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroCoreGate
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmStrictCurvatureRegion

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def DisjointSpinSupports (s t : Nat→Int) : Prop := ∀ i,s i=0 ∨ t i=0

theorem disjoint_spin_add_ternary {s t : Nat→Int} (hs : Ternary s) (ht : Ternary t)
    (disjoint : DisjointSpinSupports s t) : Ternary (fun i=>s i+t i) := by
  intro i
  rcases disjoint i with e | e
  · simpa [e] using ht i
  · simpa [e] using hs i

theorem disjoint_spin_sub_ternary {s t : Nat→Int} (hs : Ternary s) (ht : Ternary t)
    (disjoint : DisjointSpinSupports s t) : Ternary (fun i=>s i-t i) := by
  intro i
  rcases disjoint i with e | e
  · rcases ht i with h | h | h <;> simp [e,h]
  · simpa [e] using hs i

theorem zero_field_disjoint_add {rs : Ramps} {bs : Charges} (fit : SampleFits rs bs)
    {s t : Nat→Int} (hs : Ternary s) (ht : Ternary t)
    (disjoint : DisjointSpinSupports s t)
    (zeroS : signedProfile rs (fieldRows bs s)=0) (zeroT : signedProfile rs (fieldRows bs t)=0) :
    signedProfile rs (fieldRows bs (fun i=>s i+t i))=0 := by
  have plus := disjoint_spin_add_ternary hs ht disjoint
  have minus := disjoint_spin_sub_ternary hs ht disjoint
  have quad := energy_parallelogram (sampledPatch rs bs) s t
  rw [fit _ plus,fit _ minus,fit _ hs,fit _ ht,zeroS,zeroT] at quad
  have a := signed_profile_nonpositive rs (fieldRows bs (fun i=>s i+t i))
  have b := signed_profile_nonpositive rs (fieldRows bs (fun i=>s i-t i))
  omega

abbrev GapPair := (Nat×Int)×(Nat×Int)

def pairGap (p : GapPair) : Nat := ((p.1.2.natAbs:Int)-(p.2.2.natAbs:Int)).natAbs

def alignedUnit (w : Int) : Int := if 0≤w then 1 else -1

theorem aligned_unit_signed (w : Int) : w*alignedUnit w=(w.natAbs:Int) := by
  unfold alignedUnit
  split <;> omega

theorem aligned_unit_values (w : Int) : alignedUnit w=1 ∨ alignedUnit w= -1 := by
  unfold alignedUnit
  split <;> simp

def gapOrientation (p : GapPair) : Int := if p.2.2.natAbs≤p.1.2.natAbs then 1 else -1

def pairGapSpin (p : GapPair) : Nat→Int :=
  fun i=>singleSpin p.1.1 (gapOrientation p*alignedUnit p.1.2) i+
    singleSpin p.2.1 (-gapOrientation p*alignedUnit p.2.2) i

theorem pair_gap_spin_ternary (p : GapPair) (distinct : p.1.1≠p.2.1) : Ternary (pairGapSpin p) := by
  have a : SpinValue (gapOrientation p*alignedUnit p.1.2) := by
    by_cases order : p.2.2.natAbs≤p.1.2.natAbs <;>
      rcases aligned_unit_values p.1.2 with h | h <;> simp [gapOrientation,h,order,SpinValue]
  have b : SpinValue (-gapOrientation p*alignedUnit p.2.2) := by
    by_cases order : p.2.2.natAbs≤p.1.2.natAbs <;>
      rcases aligned_unit_values p.2.2 with h | h <;> simp [gapOrientation,h,order,SpinValue]
  apply disjoint_spin_add_ternary (single_spin_ternary _ a) (single_spin_ternary _ b)
  intro i
  by_cases h : i=p.1.1
  · exact Or.inr (by simp [singleSpin,h,distinct])
  · exact Or.inl (by simp [singleSpin,h])

theorem pair_gap_spin_away (p : GapPair) {i : Nat} (h1 : i≠p.1.1) (h2 : i≠p.2.1) :
    pairGapSpin p i=0 := by simp [pairGapSpin,singleSpin,h1,h2]

theorem pair_gap_spin_field {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    {p : GapPair} (left : p.1∈bs) (right : p.2∈bs) :
    fieldRows bs (pairGapSpin p)=(pairGap p:Int) := by
  unfold pairGapSpin
  rw [field_add_spin,field_single_row unique left,field_single_row unique right]
  rw [mul_left_comm p.1.2,aligned_unit_signed,mul_left_comm p.2.2,aligned_unit_signed]
  unfold gapOrientation pairGap
  split <;> omega

def matchingRows (ps : List GapPair) : Charges := ps.flatMap fun p=>[p.1,p.2]

def matchingGapRadius (ps : List GapPair) : Nat := (ps.map pairGap).sum

theorem matching_zero_gap_spin {rs : Ramps} {bs : Charges} (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) (ps : List GapPair)
    (distinct : ((matchingRows ps).map Prod.fst).Nodup)
    (included : ∀ d∈matchingRows ps,d∈bs)
    (zero : ∀ p∈ps,signedProfile rs (pairGap p:Int)=0) :
    ∃ s : Nat→Int,Ternary s ∧ (∀ i,i∉(matchingRows ps).map Prod.fst→s i=0) ∧
      fieldRows bs s=(matchingGapRadius ps:Int) ∧ signedProfile rs (fieldRows bs s)=0 := by
  induction ps with
  | nil =>
    refine ⟨fun _=>0,by intro i; simp,by simp,?_,?_⟩
    · simp [fieldRows,matchingGapRadius]
    · simp [fieldRows,signedProfile,profile_zero]
  | cons p ps ih =>
    have rows : matchingRows (p::ps)=p.1::p.2::matchingRows ps := rfl
    rw [rows,List.map_cons,List.map_cons,List.nodup_cons,List.nodup_cons] at distinct
    have diff : p.1.1≠p.2.1 := by
      intro eq
      exact distinct.1 (by simp [eq])
    have away1 : p.1.1∉(matchingRows ps).map Prod.fst := by
      intro mem
      exact distinct.1 (List.mem_cons_of_mem _ mem)
    have away2 := distinct.2.1
    have inc (d : Nat×Int) (h : d∈matchingRows ps) : d∈bs := included d (by rw [rows]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    obtain ⟨t,ht,off,field,tailZero⟩ := ih distinct.2.2 inc (fun q h=>zero q (List.mem_cons_of_mem _ h))
    let s := pairGapSpin p
    have hs : Ternary s := pair_gap_spin_ternary p diff
    have disjoint : DisjointSpinSupports s t := by
      intro i
      by_cases first : i=p.1.1
      · exact Or.inr (off i (by rwa [first]))
      · by_cases second : i=p.2.1
        · exact Or.inr (off i (by rwa [second]))
        · exact Or.inl (pair_gap_spin_away p first second)
    have read : fieldRows bs s=(pairGap p:Int) :=
      pair_gap_spin_field unique (included p.1 (by simp [rows])) (included p.2 (by simp [rows]))
    have headZero : signedProfile rs (fieldRows bs s)=0 := by rw [read]; exact zero p List.mem_cons_self
    refine ⟨fun i=>s i+t i,disjoint_spin_add_ternary hs ht disjoint,?_,?_,
      zero_field_disjoint_add fit hs ht disjoint headZero tailZero⟩
    · intro i notMem
      rw [rows,List.map_cons,List.map_cons] at notMem
      have a : i≠p.1.1 := fun eq=>notMem (by simp [eq])
      have b : i≠p.2.1 := fun eq=>notMem (by simp [eq])
      have c : i∉(matchingRows ps).map Prod.fst := fun h=>notMem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
      change pairGapSpin p i+t i=0
      rw [pair_gap_spin_away p a b,off i c,zero_add]
    · rw [field_add_spin,read,field]
      simp [matchingGapRadius]

theorem matching_zero_gap_radius {rs : Ramps} {bs : Charges} (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) (ps : List GapPair)
    (distinct : ((matchingRows ps).map Prod.fst).Nodup)
    (included : ∀ d∈matchingRows ps,d∈bs)
    (zero : ∀ p∈ps,signedProfile rs (pairGap p:Int)=0) :
    signedProfile rs (matchingGapRadius ps:Int)=0 := by
  obtain ⟨s,_,_,h,z⟩ := matching_zero_gap_spin fit unique ps distinct included zero
  rwa [h] at z

#print axioms zero_field_disjoint_add
#print axioms pair_gap_spin_field
#print axioms matching_zero_gap_radius

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
