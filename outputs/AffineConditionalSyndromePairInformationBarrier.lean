import AffineConditionalSyndromeDemandPairMatching

namespace BooleanWitnessAlgebra.Conditional.Syndrome.PairInformationBarrier

open Cslib Cslib.BitString

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-! The five consecutive triples are the nonzero vectors of five disjoint binary planes.
Within a triple the third label is the XOR of the first two. -/
def labels : List Nat := [1,2,3,4,8,12,5,10,15,6,11,13,7,9,14]

def zero : Bits := List.replicate 15 false

def direction (b : Nat) : Bits := labels.map fun k => k.testBit b

def specialRows : Blocks := (List.range 4).map fun b => [zero,direction b]

def unit (k : Nat) : Bits := (List.range 15).map fun i => i == k

def twoSlots (group : Nat) : Blocks :=
  List.replicate 2 [zero,unit (3*group),unit (3*group+1),unit (3*group+2)]

def normalRows : Blocks := (List.range 5).flatMap twoSlots

def instanceAt (target : Bits) : Instance := (target,specialRows ++ normalRows)

def noTarget : Bits := List.replicate 15 true

def yesTarget : Bits := false :: List.replicate 14 true

def noCase : Instance := instanceAt noTarget
def yesCase : Instance := instanceAt yesTarget

private theorem regular_same_width {s t : Bits} (len : s.length = t.length)
    (row : Options) : MixedMatching.regular s row = MixedMatching.regular t row := by
  simp only [MixedMatching.regular,zeroWord,len]

theorem same_partition {t : Bits} (width : t.length = 15) :
    MixedMatching.exceptional (instanceAt t) = specialRows ∧
      MixedMatching.ordinary (instanceAt t) = normalRows := by
  have len : t.length = noTarget.length := width
  have same : MixedMatching.regular t = MixedMatching.regular noTarget :=
    funext (regular_same_width len)
  have sample : MixedMatching.exceptional noCase = specialRows ∧
      MixedMatching.ordinary noCase = normalRows := by decide +kernel
  simpa only [MixedMatching.exceptional,MixedMatching.ordinary,noCase,instanceAt,same] using sample

/-! Enumerate only the choices of the four displayed binary rows to certify their projections. -/
def subtotals (m : Nat) : Blocks → Options
  | [] => [List.replicate m false]
  | row :: rows => combine m (subtotals m rows) row

theorem subtotals_exact (m : Nat) (rows : Blocks) (s : Word m) :
    s ∈ choices m rows ↔ ∃ w ∈ subtotals m rows, ofList m w = s := by
  induction rows generalizing s with
  | nil =>
    change s = 0 ↔ ∃ w ∈ [List.replicate m false], ofList m w = s
    have z : ofList m (List.replicate m false) = 0 := by
      funext i
      simp [ofList,Bool.zero_eq_false]
    simp only [List.mem_singleton,exists_eq_left,z,eq_comm]
  | cons row rows ih =>
    change (∃ v ∈ row, ∃ t ∈ choices m rows, ofList m v + t = s) ↔
      ∃ w ∈ combine m (subtotals m rows) row, ofList m w = s
    constructor
    · rintro ⟨v,hv,t,ht,eq⟩
      obtain ⟨w,hw,rfl⟩ := (ih t).mp ht
      refine ⟨listXor m [w,v],List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hw⟩,?_⟩
      rw [ofList_listXor_pair,add_comm]
      exact eq
    · rintro ⟨z,hz,eq⟩
      obtain ⟨v,hv,mapped⟩ := List.mem_flatMap.mp hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mapped
      refine ⟨v,hv,ofList m w,(ih _).mpr ⟨w,hw,rfl⟩,?_⟩
      rwa [ofList_listXor_pair,add_comm] at eq

private def patterns : List (Bool × Bool) :=
  [(false,false),(false,true),(true,false),(true,true)]

private def dot (a k : Nat) : Bool :=
  ((a.testBit 0 && k.testBit 0) + (a.testBit 1 && k.testBit 1)) +
    ((a.testBit 2 && k.testBit 2) + (a.testBit 3 && k.testBit 3))

private def codedWord (a : Nat) : Bits := labels.map (dot a)

private theorem codedWord_mem (a : Nat) (valid : a < 16) :
    codedWord a ∈ subtotals 15 specialRows := by
  have table : (List.range 16).all (fun k => (subtotals 15 specialRows).contains (codedWord k)) =
      true := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp table a (List.mem_range.mpr valid))

private theorem codedWord_read (a : Nat) {i : Nat} (valid : i < 15) :
    (codedWord a).getD i false = dot a (labels.getD i 0) := by
  have inLabel : i < labels.length := valid
  have inWord : i < (codedWord a).length := by simpa only [codedWord,List.length_map] using inLabel
  rw [List.getD_eq_getElem _ _ inLabel,List.getD_eq_getElem _ _ inWord]
  simp only [codedWord,List.getElem_map]

private def completePairs : Bool :=
  (List.range 15).all fun i => (List.range 15).all fun j =>
    if i = j then true else patterns.all fun p =>
      (List.range 16).any fun k => dot k (labels.getD i 0) == p.1 && dot k (labels.getD j 0) == p.2

private theorem completePairs_verified : completePairs = true := by decide +kernel

private theorem reach_bits {i j : Nat} (hi : i < 15) (hj : j < 15) (apart : i ≠ j)
    (a b : Bool) : ∃ w ∈ subtotals 15 specialRows,
      w.getD i false = a ∧ w.getD j false = b := by
  have members : (a,b) ∈ patterns := by cases a <;> cases b <;> decide
  have checks := List.all_eq_true.mp (List.all_eq_true.mp completePairs_verified i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  rw [ite_eq_right apart] at checks
  obtain ⟨k,hk,matchBits⟩ := List.any_eq_true.mp (List.all_eq_true.mp checks (a,b) members)
  have bits := Bool.and_eq_true_iff.mp matchBits
  refine ⟨codedWord k,codedWord_mem k (List.mem_range.mp hk),?_,?_⟩
  · rw [codedWord_read _ hi]
    exact beq_iff_eq.mp bits.1
  · rw [codedWord_read _ hj]
    exact beq_iff_eq.mp bits.2

private theorem xor_twice (a b : Bool) : (a+b)+b = a := by cases a <;> cases b <;> rfl

theorem all_pair_patterns {t : Bits} (width : t.length = 15) (i j : Fin t.length)
    (apart : i ≠ j) (a b : Bool) :
    DemandPairs.possible (instanceAt t,(i.val,j.val),(a,b)) = true := by
  obtain ⟨w,hw,first,second⟩ := reach_bits (width ▸ i.isLt) (width ▸ j.isLt)
    (fun same => apart (Fin.ext same)) (a+t.getD i.val false) (b+t.getD j.val false)
  apply (DemandPairs.possible_exact (instanceAt t) i j a b).mpr
  have reach : ofList t.length w ∈ choices t.length (MixedMatching.exceptional (instanceAt t)) := by
    rw [(same_partition width).1,width]
    exact (subtotals_exact 15 specialRows _).mpr ⟨w,hw,rfl⟩
  refine ⟨ofList t.length w,reach,?_,?_⟩
  · change w.getD i.val false + t.getD i.val false = a
    rw [first,xor_twice]
  · change w.getD j.val false + t.getD j.val false = b
    rw [second,xor_twice]

theorem same_pair_table (i j : Fin 15) (apart : i ≠ j) (a b : Bool) :
    DemandPairs.possible (noCase,(i.val,j.val),(a,b)) =
      DemandPairs.possible (yesCase,(i.val,j.val),(a,b)) :=
  (all_pair_patterns (t := noTarget) rfl i j apart a b).trans
    (all_pair_patterns (t := yesTarget) rfl i j apart a b).symm

theorem same_envelopes :
    DemandEnvelope.lower noCase = DemandEnvelope.lower yesCase ∧
      DemandEnvelope.upper noCase = DemandEnvelope.upper yesCase := by
  decide +kernel

def firstGroupFull (t : Bits) : Prop :=
  ∃ s ∈ choices 15 (MixedMatching.exceptional (instanceAt t)),
    (s + ofList 15 t) 0 = true ∧ (s + ofList 15 t) 1 = true ∧ (s + ofList 15 t) 2 = true

private def hasFullGroup (t w : Bits) (g : Nat) : Bool :=
  let x := fun k => w.getD k false + t.getD k false
  x (3*g) && (x (3*g+1) && x (3*g+2))

private theorem firstGroup_exact {t : Bits} (width : t.length = 15) :
    firstGroupFull t ↔ (subtotals 15 specialRows).any (fun w => hasFullGroup t w 0) = true := by
  rw [firstGroupFull,(same_partition width).1,List.any_eq_true]
  simp only [hasFullGroup,Bool.and_eq_true,Nat.mul_zero,Nat.zero_add]
  constructor
  · rintro ⟨s,hs,hit⟩
    obtain ⟨w,hw,rfl⟩ := (subtotals_exact _ _ s).mp hs
    exact ⟨w,hw,hit⟩
  · rintro ⟨w,hw,hit⟩
    exact ⟨ofList 15 w,(subtotals_exact 15 specialRows _).mpr ⟨w,hw,rfl⟩,hit⟩

theorem first_triple_distinguishes : firstGroupFull noTarget ∧ ¬ firstGroupFull yesTarget := by
  rw [firstGroup_exact (t := noTarget) rfl,firstGroup_exact (t := yesTarget) rfl]
  decide +kernel

theorem full_group_subtotal_counts :
    let blocked := fun t => (subtotals 15 specialRows).filter
      (fun w => (List.range 5).any (hasFullGroup t w))
    (blocked noTarget).length = 16 ∧ (blocked yesTarget).length = 13 := by
  decide +kernel

private def groups : List Blocks := (List.range 5).map twoSlots

private def restrict (ks : List Nat) (z : Word 15) : Word 15 :=
  fun i => if i.val ∈ ks then z i else false

private theorem groups_partition :
    groups.Pairwise (fun a b => List.Disjoint (CoordinateComponents.support a)
      (CoordinateComponents.support b)) ∧
      ∀ i : Fin 15, i.val ∈ CoordinateComponents.support groups.flatten := by
  constructor
  · let separated := fun a b : Blocks => (CoordinateComponents.support a).all
      (fun k => !(CoordinateComponents.support b).contains k) = true
    have tab : groups.Pairwise separated := by
      change groups.Pairwise (fun a b => (CoordinateComponents.support a).all
        (fun k => !(CoordinateComponents.support b).contains k) = true)
      decide +kernel
    apply tab.imp
    intro a b h
    refine List.disjoint_left.mpr fun i hi hj => ?_
    have excludes := List.all_eq_true.mp h i hi
    rw [List.contains_iff_mem.mpr hj] at excludes
    contradiction
  · decide +kernel

private theorem subtotals_width {m : Nat} {rows : Blocks} {w : Bits}
    (used : w ∈ subtotals m rows) : w.length = m := by
  cases rows with
  | nil =>
    change w ∈ [List.replicate m false] at used
    rw [List.mem_singleton] at used
    simp [used]
  | cons row rows =>
    change w ∈ combine m (subtotals m rows) row at used
    obtain ⟨v,_,mapped⟩ := List.mem_flatMap.mp used
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mapped
    exact length_listXor ..

private theorem subtotalContains_exact {m : Nat} (rows : Blocks) (z : Word m) :
    (subtotals m rows).contains (List.ofFn z) = true ↔ z ∈ choices m rows := by
  rw [List.contains_iff_mem,subtotals_exact]
  constructor
  · intro used
    exact ⟨List.ofFn z,used,ofList_ofFn _⟩
  · rintro ⟨w,used,rfl⟩
    rwa [ofFn_ofList (subtotals_width used)]

private def slotCheck (z : Word 15) : Bool :=
  groups.all fun g =>
    (subtotals 15 g).contains (List.ofFn (restrict (CoordinateComponents.support g) z))

private theorem slotCheck_exact (z : Word 15) :
    slotCheck z = true ↔ z ∈ choices 15 normalRows := by
  have partition := CoordinateComponents.choices_groups groups groups_partition.1 z
  have flat : groups.flatten = normalRows := by
    simp only [groups,normalRows,List.flatten_eq_flatMap,List.flatMap_map,id]
  change z ∈ choices 15 groups.flatten ↔ restrict (CoordinateComponents.support groups.flatten) z = z ∧
    ∀ g ∈ groups, restrict (CoordinateComponents.support g) z ∈ choices 15 g at partition
  have allCoords : restrict (CoordinateComponents.support groups.flatten) z = z :=
    funext fun i => ite_eq_left (groups_partition.2 i)
  rw [slotCheck,List.all_eq_true,← flat,partition,and_iff_right allCoords]
  simp only [subtotalContains_exact]

def matchingSubtotals (t : Bits) : Options :=
  (subtotals 15 specialRows).filter fun w => slotCheck (ofList 15 w + ofList 15 t)

def check (t : Bits) : Bool := decide (0 < (matchingSubtotals t).length)

theorem check_exact {t : Bits} (width : t.length = 15) :
    check t = true ↔ RePair.HasSum (instanceAt t) := by
  unfold RePair.HasSum
  change check t = true ↔ ofList t.length t ∈ choices t.length (specialRows ++ normalRows)
  rw [width,MatchingAbsorb.combined,check,decide_eq_true_eq,List.length_pos_iff_exists_mem]
  simp only [matchingSubtotals,List.mem_filter]
  constructor
  · rintro ⟨w,hw,hit⟩
    exact ⟨_,(subtotals_exact 15 specialRows _).mpr ⟨w,hw,rfl⟩,(slotCheck_exact _).mp hit⟩
  · rintro ⟨s,hs,hit⟩
    obtain ⟨w,hw,rfl⟩ := (subtotals_exact 15 specialRows _).mp hs
    exact ⟨w,hw,(slotCheck_exact _).mpr hit⟩

theorem matching_subtotal_counts :
    (matchingSubtotals noTarget).length = 0 ∧ (matchingSubtotals yesTarget).length = 3 := by
  decide +kernel

theorem replay_answers : check noTarget = false ∧ check yesTarget = true := by
  simp [check,matching_subtotal_counts.1,matching_subtotal_counts.2]

theorem opposite_answers : ¬ RePair.HasSum noCase ∧ RePair.HasSum yesCase :=
  ⟨fun hit => Bool.noConfusion (replay_answers.1.symm.trans ((check_exact rfl).mpr hit)),
    (check_exact rfl).mp replay_answers.2⟩

theorem same_blocks : noCase.2 = yesCase.2 := rfl

def PairTable := Fin 15 → Fin 15 → Bool → Bool → Bool

def pairTable (q : Instance) : PairTable :=
  fun i j a b => if i = j then a == b else DemandPairs.possible (q,(i.val,j.val),(a,b))

theorem same_pair_information : pairTable noCase = pairTable yesCase := by
  funext i j a b
  by_cases same : i = j
  · simp [pairTable,same]
  · simpa only [pairTable,ite_eq_right same] using same_pair_table i j same a b

theorem no_decider_from_pair_information (d : Blocks → Bits → Bits → PairTable → Bool) :
    ¬ ∀ q ∈ [noCase,yesCase],
      d q.2 (DemandEnvelope.lower q) (DemandEnvelope.upper q) (pairTable q) = true ↔
        RePair.HasSum q := by
  intro exactOn
  have yes := (exactOn yesCase (by simp)).mpr opposite_answers.2
  rw [← same_blocks,← same_envelopes.1,← same_envelopes.2,← same_pair_information] at yes
  exact opposite_answers.1 ((exactOn noCase (by simp)).mp yes)

end BooleanWitnessAlgebra.Conditional.Syndrome.PairInformationBarrier
