import ResidualPairEntailment
import ResidualDenseRecovery

/-! The construction uses genuine ternary clauses, and the pair sees the same rows for every source. -/
namespace CanonicalResidual.PairEntailment

open Cslib.Logic.PL DistinctSupports
open CrossingCore (slot triple_slots)
open TernaryPairEvidence (Witness witnesses witnesses_iff rowWitness_iff)

@[simp] theorem visible_support (i : Nat) : support (visible i) = {0,1,tailName i} :=
  support_triple .. 
@[simp] theorem tailTrue_support (i : Nat) : support (tailTrue i) = {4,tailName i,8} :=
  support_triple ..
@[simp] theorem tailFalse_support (i : Nat) : support (tailFalse i) = {4,tailName i,9} :=
  support_triple ..
@[simp] theorem front_support (c : Clause Nat) (i : Nat) :
    support (front c i) = {4,sourceName (slot c 0).1,portName i} := by
  unfold front
  simp [support,carry]
@[simp] theorem back_support (c : Clause Nat) (i : Nat) :
    support (back c i) = {portName i,sourceName (slot c 1).1,sourceName (slot c 2).1} := by
  unfold back
  simp [support,carry]

theorem frame_distinct : DistinctThree frame :=
  (SupportBlindReduction.nativeShapeCheck_iff frame).mp (by decide)

private theorem frame_below {r : Clause Nat} (hr : r ∈ frame) {v : Nat} (use : v ∈ support r) :
    v < 16 := by
  have check : frame.all (fun r => r.all (fun l => decide (l.1 < 16))) = true := by decide
  obtain ⟨l,hl,rfl⟩ := support_mem.mp use
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check r hr) l hl)

theorem tail_cases {r : Clause Nat} {n : Nat} (hr : r ∈ tails n) :
    ∃ i < n, r = visible i ∨ r = tailTrue i ∨ r = tailFalse i := by
  obtain ⟨i,hi,type⟩ := List.mem_flatMap.mp hr
  refine ⟨i,List.mem_range.mp hi,?_⟩
  simpa only [tailRows,List.mem_cons,List.not_mem_nil,or_false] using type

theorem gate_cases {r : Clause Nat} {f : CNF Nat} (hr : r ∈ gated f) :
    ∃ c i, (c,i) ∈ f.zipIdx ∧ (r = front c i ∨ r = back c i) := by
  obtain ⟨⟨c,i⟩,hc,type⟩ := List.mem_flatMap.mp hr
  exact ⟨c,i,hc,by simpa only [gate,List.mem_cons,List.not_mem_nil,or_false] using type⟩

private theorem names_three (u v w : Nat) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    ({u,v,w} : Finset Nat).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [uv,uw]),Finset.card_insert_of_notMem (by simp [vw]),
    Finset.card_singleton]

private theorem tail_shape {r : Clause Nat} {i : Nat}
    (type : r = visible i ∨ r = tailTrue i ∨ r = tailFalse i) :
    r.length = 3 ∧ (support r).card = 3 := by
  have large : 16 ≤ tailName i := by unfold tailName; omega
  rcases type with rfl | rfl | rfl
  · refine ⟨rfl,?_⟩
    rw [visible_support]
    exact names_three _ _ _ (by decide) (by omega) (by omega)
  · refine ⟨rfl,?_⟩
    rw [tailTrue_support]
    exact names_three _ _ _ (by omega) (by decide) (by omega)
  · refine ⟨rfl,?_⟩
    rw [tailFalse_support]
    exact names_three _ _ _ (by omega) (by decide) (by omega)

private theorem tail_tag {r : Clause Nat} {i : Nat}
    (type : r = visible i ∨ r = tailTrue i ∨ r = tailFalse i) : tailName i ∈ support r := by
  rcases type with rfl | rfl | rfl <;> simp

private theorem tail_tag_unique {r : Clause Nat} {i v : Nat}
    (type : r = visible i ∨ r = tailTrue i ∨ r = tailFalse i)
    (use : v ∈ support r) (high : 16 ≤ v) : v = tailName i := by
  rcases type with rfl | rfl | rfl <;> simp only [visible_support,tailTrue_support,tailFalse_support,
    Finset.mem_insert,Finset.mem_singleton] at use
  all_goals rcases use with h | h | h <;> omega

private theorem tails_distinct (n : Nat) : DistinctThree (tails n) := by
  constructor
  · intro r hr
    obtain ⟨i,_,kind⟩ := tail_cases hr
    exact tail_shape kind
  · intro r hr s hs equal
    obtain ⟨i,_,rk⟩ := tail_cases hr
    obtain ⟨j,_,sk⟩ := tail_cases hs
    have same := tail_tag_unique sk (equal ▸ tail_tag rk) (show 16 ≤ tailName i by unfold tailName; omega)
    have ij : i = j := by unfold tailName at same; omega
    subst j
    rcases rk with rfl | rfl | rfl <;> rcases sk with rfl | rfl | rfl
    · rfl
    · have bad : 0 ∈ support (tailTrue i) := equal ▸ (by simp)
      simp [tailName] at bad
    · have bad : 0 ∈ support (tailFalse i) := equal ▸ (by simp)
      simp [tailName] at bad
    · have bad : 0 ∈ support (tailTrue i) := equal.symm ▸ (by simp)
      simp [tailName] at bad
    · rfl
    · have bad : 8 ∈ support (tailFalse i) := equal ▸ (by simp)
      simp [tailName] at bad
    · have bad : 0 ∈ support (tailFalse i) := equal.symm ▸ (by simp)
      simp [tailName] at bad
    · have bad : 8 ∈ support (tailFalse i) := equal.symm ▸ (by simp)
      simp [tailName] at bad
    · rfl

private theorem source_apart {c : Clause Nat} (width : c.length = 3) (scope : (support c).card = 3) :
    (slot c 1).1 ≠ (slot c 2).1 := by
  intro eq
  have same := congrArg support (triple_slots width)
  have rhs : support [slot c 0,slot c 1,slot c 2] =
      {(slot c 0).1,(slot c 1).1,(slot c 2).1} := by simp [support]
  rw [same,rhs,eq] at scope
  have setEq : ({(slot c 0).1,(slot c 2).1,(slot c 2).1} : Finset Nat) =
      {(slot c 0).1,(slot c 2).1} := by ext v; simp
  rw [setEq] at scope
  have le := card_pair (slot c 0).1 (slot c 2).1
  omega

private theorem gate_shape {f : CNF Nat} (shape : DistinctThree f)
    {c : Clause Nat} {i : Nat} (known : (c,i) ∈ f.zipIdx) {r : Clause Nat}
    (type : r = front c i ∨ r = back c i) : r.length = 3 ∧ (support r).card = 3 := by
  have inF : c ∈ f := List.mem_iff_getElem?.mpr ⟨i,List.mem_zipIdx_iff_getElem?.mp known⟩
  obtain ⟨width,scope⟩ := shape.1 c inF
  have apart := source_apart width scope
  rcases type with rfl | rfl
  · refine ⟨rfl,?_⟩
    rw [front_support]
    apply names_three <;> simp only [sourceName,portName] <;> omega
  · refine ⟨rfl,?_⟩
    rw [back_support]
    apply names_three <;> simp only [sourceName,portName] <;> omega

private theorem gate_tag {c r : Clause Nat} {i : Nat}
    (type : r = front c i ∨ r = back c i) : portName i ∈ support r := by
  rcases type with rfl | rfl <;> simp

private theorem port_tag_unique {c r : Clause Nat} {i j : Nat}
    (type : r = front c i ∨ r = back c i) (use : portName j ∈ support r) : j = i := by
  rcases type with rfl | rfl <;> simp only [front_support,back_support,Finset.mem_insert,
    Finset.mem_singleton] at use
  all_goals rcases use with h | h | h <;> simp only [portName,sourceName] at h <;> omega

private theorem back_no_flag (c : Clause Nat) (i : Nat) : 4 ∉ support (back c i) := by
  rw [back_support]
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
  unfold portName sourceName
  exact ⟨by omega,by omega,by omega⟩

private theorem gated_distinct {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (gated f) := by
  constructor
  · intro r hr
    obtain ⟨c,i,hi,k⟩ := gate_cases hr
    exact gate_shape shape hi k
  · intro r hr s hs eq
    obtain ⟨c,i,hi,rk⟩ := gate_cases hr
    obtain ⟨d,j,hj,sk⟩ := gate_cases hs
    have ji := port_tag_unique sk (eq ▸ gate_tag rk)
    subst j
    have same : c = d := Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp hi).symm.trans
      (List.mem_zipIdx_iff_getElem?.mp hj))
    subst d
    rcases rk with rfl | rfl <;> rcases sk with rfl | rfl
    · rfl
    · exact (back_no_flag c i (eq ▸ (by simp : 4 ∈ support (front c i)))).elim
    · exact (back_no_flag c i (eq.symm ▸ (by simp : 4 ∈ support (front c i)))).elim
    · rfl

private theorem append_distinct {a b : CNF Nat} (ha : DistinctThree a) (hb : DistinctThree b)
    (apart : ∀ r ∈ a, ∀ s ∈ b, support r ≠ support s) : DistinctThree (a ++ b) := by
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim (ha.1 r) (hb.1 r)
  · intro r hr s hs eq
    rcases List.mem_append.mp hr with left | right <;> rcases List.mem_append.mp hs with low | high
    · exact ha.2 r left s low eq
    · exact (apart r left s high eq).elim
    · exact (apart s low r right eq.symm).elim
    · exact hb.2 r right s high eq

theorem image_distinct (n : Nat) {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (image n f) := by
  unfold image
  apply append_distinct
  · apply append_distinct frame_distinct (tails_distinct n)
    intro r hr s hs eq
    obtain ⟨i,_,sk⟩ := tail_cases hs
    have lo := frame_below hr (eq.symm ▸ tail_tag sk)
    unfold tailName at lo
    omega
  · exact gated_distinct shape
  · intro r hr s hs eq
    obtain ⟨c,i,_,sk⟩ := gate_cases hs
    have use : portName i ∈ support r := eq.symm ▸ gate_tag sk
    rcases List.mem_append.mp hr with old | more
    · have low := frame_below old use
      unfold portName at low
      omega
    · obtain ⟨j,_,rk⟩ := tail_cases more
      have same := tail_tag_unique rk use (show 16 ≤ portName i by unfold portName; omega)
      unfold portName tailName at same
      omega

private theorem frame_no_pair {r : Clause Nat} (hr : r ∈ frame)
    (zero : 0 ∈ support r) (one : 1 ∈ support r) : False := by
  have noneFound : frame.any (fun r => DenseRecovery.hasName 0 r && DenseRecovery.hasName 1 r) = false :=
    by decide
  have hit (v : Nat) (inR : v ∈ support r) : DenseRecovery.hasName v r = true :=
    (DenseRecovery.hasName_iff ..).mpr (support_mem.mp inR)
  have yes : frame.any (fun r => DenseRecovery.hasName 0 r && DenseRecovery.hasName 1 r) = true :=
    List.any_eq_true.mpr ⟨r,hr,by simp [hit 0 zero,hit 1 one]⟩
  rw [noneFound] at yes
  contradiction

theorem only_visible {r : Clause Nat} {n : Nat} {f : CNF Nat} (hr : r ∈ image n f)
    (zero : 0 ∈ support r) (one : 1 ∈ support r) : ∃ i < n, r = visible i := by
  rcases List.mem_append.mp hr with framePart | gatePart
  · rcases List.mem_append.mp framePart with old | obs
    · exact (frame_no_pair old zero one).elim
    · obtain ⟨i,hi,k⟩ := tail_cases obs
      rcases k with rfl | rfl | rfl
      · exact ⟨i,hi,rfl⟩
      · simp [tailName] at zero
      · simp [tailName] at zero
  · obtain ⟨c,i,_,kind⟩ := gate_cases gatePart
    rcases kind with rfl | rfl <;> simp [sourceName,portName] at zero

theorem pair_witness_iff (n : Nat) (f : CNF Nat) (b : Bool) (t : Nat) :
    ((0,1,b),t) ∈ witnesses (image n f) ↔ b = false ∧ ∃ i < n, t = tailName i := by
  constructor
  · intro h
    obtain ⟨r,hr,used⟩ := (witnesses_iff ..).mp h
    obtain ⟨_,a,ha,c,hc,d,hd,_,ad,cd,eq⟩ := (rowWitness_iff ..).mp used
    have zero : a.1 = 0 := (congrArg (fun w : Witness => w.1.1) eq).symm
    have one : c.1 = 1 := (congrArg (fun w : Witness => w.1.2.1) eq).symm
    obtain ⟨i,hi,rfl⟩ := only_visible hr (support_mem.mpr ⟨a,ha,zero⟩) (support_mem.mpr ⟨c,hc,one⟩)
    have sign (l : Literal Nat) (used : l ∈ visible i) : l.2 = true := by
      simp only [visible,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl <;> rfl
    have bit : b = (a.2 ^^ c.2) := congrArg (fun w : Witness => w.1.2.2) eq
    rw [sign a ha,sign c hc] at bit
    have tail : t = d.1 := congrArg (fun w : Witness => w.2) eq
    refine ⟨bit,i,hi,tail.trans ?_⟩
    simp only [visible,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact (ad zero).elim
    · exact (cd one).elim
    · rfl
  · rintro ⟨rfl,i,hi,rfl⟩
    apply (witnesses_iff ..).mpr
    refine ⟨visible i,List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [tailRows]⟩)),?_⟩
    apply (rowWitness_iff ..).mpr
    refine ⟨rfl,(0,true),by simp [visible],(1,true),by simp [visible],(tailName i,true),
      by simp [visible],by decide,?_,?_,rfl⟩
    · change (0 : Nat) ≠ tailName i
      unfold tailName
      omega
    · change (1 : Nat) ≠ tailName i
      unfold tailName
      omega

end CanonicalResidual.PairEntailment

#print axioms CanonicalResidual.PairEntailment.image_distinct
#print axioms CanonicalResidual.PairEntailment.pair_witness_iff
