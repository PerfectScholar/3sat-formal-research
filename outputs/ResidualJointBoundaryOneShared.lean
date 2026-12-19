import ResidualJointBoundaryCount

/-! Two signed four-literal clauses with a single shared name still require
two auxiliaries in every exact width-three encoding. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.OneShared

open Cslib.Logic.PL BoundaryStates

set_option maxHeartbeats 850000
set_option maxRecDepth 10000

structure Pair where
  left : Finset Nat
  right : Finset Nat
  shared : Nat
  leftHot : Bool
  rightHot : Bool
  sign : Nat → Bool

def Shape (p : Pair) : Prop :=
  p.left.card = 3 ∧ p.right.card = 3 ∧ Disjoint p.left p.right ∧
  p.shared ∉ p.left ∧ p.shared ∉ p.right

def wing (p : Pair) (side : Bool) : Finset Nat := if side then p.left else p.right

def hot (p : Pair) (side : Bool) : Bool := if side then p.leftHot else p.rightHot

def Target (p : Pair) (a : Nat → Bool) : Prop :=
  ∀ side : Bool, a p.shared = hot p side ∨ ∃ v ∈ wing p side, a v = p.sign v

private theorem wing_card {p : Pair} (shape : Shape p) (side : Bool) :
    (wing p side).card = 3 := by
  cases side <;> simp [wing,shape.1,shape.2.1]

private theorem shared_off {p : Pair} (shape : Shape p) (side : Bool) : p.shared ∉ wing p side := by
  cases side <;> simp [wing,shape.2.2.2.1,shape.2.2.2.2]

private theorem other_disjoint {p : Pair} (shape : Shape p) (side : Bool) :
    Disjoint (wing p side) (wing p (!side)) := by
  cases side
  · exact shape.2.2.1.symm
  · exact shape.2.2.1

private theorem other_nonempty {p : Pair} (shape : Shape p) (side : Bool) :
    (wing p side).Nonempty := Finset.card_pos.mp (by rw [wing_card shape side]; decide)

private theorem selected_or_other (x side : Bool) : x = side ∨ x = !side := by
  cases x <;> cases side <;> decide

theorem extends_triples {p : Pair} (shape : Shape p) : ExtendsTriples (Target p) := by
  classical
  intro pins size a
  let sharedValue := if p.shared ∈ pins then a p.shared
    else if p.left ⊆ pins then p.leftHot else p.rightHot
  let b (v : Nat) := if v ∈ pins then a v else if v = p.shared then sharedValue else p.sign v
  refine ⟨b,fun v hv => by simp [b,hv],?_⟩
  intro side
  by_cases all : wing p side ⊆ pins
  · have exactPins : wing p side = pins := Finset.eq_of_subset_of_card_le all
      (by rw [wing_card shape side]; exact size)
    have off : p.shared ∉ pins := exactPins ▸ shared_off shape side
    left
    cases side with
    | false =>
      have notLeft : ¬ p.left ⊆ pins := by
        rw [← exactPins]
        obtain ⟨v,hv⟩ := other_nonempty shape true
        intro sub
        have other := Finset.disjoint_left.mp (other_disjoint shape true) hv (sub hv)
        exact other
      simp [b,sharedValue,off,notLeft,hot]
    | true =>
      have leftSub : p.left ⊆ pins := all
      simp [b,sharedValue,off,leftSub,hot]
  · obtain ⟨v,hv,off⟩ : ∃ v ∈ wing p side,v ∉ pins := by
      by_contra! none
      exact all fun _ hr => none _ hr
    have different : v ≠ p.shared := fun eq => shared_off shape side (eq ▸ hv)
    exact Or.inr ⟨v,hv,by simp [b,off,different]⟩

private theorem external_of_flip {f : CNF Nat} {aux : Finset Nat} {T : (Nat → Bool) → Prop}
    (exact : RepresentsRelation f aux T) {v : Nat} {a b : Nat → Bool}
    (yes : T a) (no : ¬ T b) (other : ∀ w ≠ v,b w = a w) : v ∉ aux := by
  intro used
  obtain ⟨model,agrees,good⟩ := (exact a).mpr yes
  refine no ((exact b).mp ⟨model,fun w hw => (agrees w hw).trans ?_,good⟩)
  exact (other w (fun eq => hw (eq.symm ▸ used))).symm

theorem wing_external {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) (side : Bool) {v : Nat} (used : v ∈ wing p side) :
    v ∉ aux := by
  let a (w : Nat) := if w = p.shared then !(hot p side) else
    if w = v ∨ w ∈ wing p (!side) then p.sign w else !(p.sign w)
  let b (w : Nat) := if w = p.shared then !(hot p side) else
    if w ∈ wing p (!side) then p.sign w else !(p.sign w)
  have away {w : Nat} (hw : w ∈ wing p side) : w ≠ p.shared := fun h => shared_off shape side (h ▸ hw)
  have yes : Target p a := by
    intro t
    rcases selected_or_other t side with rfl | rfl
    · exact Or.inr ⟨v,used,by simp [a,away used]⟩
    · obtain ⟨w,hw⟩ := other_nonempty shape (!side)
      have diff : w ≠ p.shared := fun eq => shared_off shape (!side) (eq ▸ hw)
      exact Or.inr ⟨w,hw,by simp [a,diff,hw]⟩
  have no : ¬ Target p b := by
    intro holds
    rcases holds side with shared | ⟨w,hw,yes⟩
    · simp [b] at shared
    · have disjoint := Finset.disjoint_left.mp (other_disjoint shape side) hw
      simp [b,away hw,disjoint] at yes
  exact external_of_flip exact yes no (fun w different => by simp [a,b,different])

theorem shared_external {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) : p.shared ∉ aux := by
  let a (v : Nat) := if v = p.shared then p.leftHot else
    if v ∈ p.right then p.sign v else !(p.sign v)
  let b (v : Nat) := if v = p.shared then !p.leftHot else
    if v ∈ p.right then p.sign v else !(p.sign v)
  have yes : Target p a := by
    intro side
    cases side
    · obtain ⟨v,hv⟩ := other_nonempty shape false
      change v ∈ p.right at hv
      have off : v ≠ p.shared := fun eq => shape.2.2.2.2 (eq ▸ hv)
      exact Or.inr ⟨v,hv,by simp [a,off,hv]⟩
    · exact Or.inl (by simp [a,hot])
  have no : ¬ Target p b := by
    intro holds
    rcases holds true with shared | ⟨v,hv,yes⟩
    · simp [b,hot] at shared
    · change v ∈ p.left at hv
      have off : v ≠ p.shared := fun eq => shape.2.2.2.1 (eq ▸ hv)
      simp [b,off,Finset.disjoint_left.mp shape.2.2.1 hv] at yes
  exact external_of_flip exact yes no (fun w different => by simp [a,b,different])

section Capacity

variable {W : Type} [Fintype W]

noncomputable def realized (f : CNF Nat) (aux : Finset Nat) (sample : W → Nat → Bool)
    (q : Phase aux) : Finset W := by
  classical
  exact Finset.univ.filter fun i => ∃ a, (∀ v ∉ aux,a v = sample i v) ∧ InPhase f aux q a

theorem mem_realized {f : CNF Nat} {aux : Finset Nat} {sample : W → Nat → Bool}
    {q : Phase aux} {i : W} : i ∈ realized f aux sample q ↔
      ∃ a, (∀ v ∉ aux,a v = sample i v) ∧ InPhase f aux q a := by
  classical
  simp [realized]

theorem capacity {f : CNF Nat} {aux : Finset Nat} {T : (Nat → Bool) → Prop}
    (exact : RepresentsRelation f aux T) (sample : W → Nat → Bool) (yes : ∀ i,T (sample i))
    (limit : Nat) (counts : ∀ q, (realized f aux sample q).card ≤ limit) :
    Fintype.card W ≤ 2^aux.card * limit := by
  classical
  let sets := realized f aux sample
  have cover : (Finset.univ : Finset W) ⊆ (Finset.univ : Finset (Phase aux)).biUnion sets := by
    intro i _
    obtain ⟨a,agrees,model⟩ := (exact _).mpr (yes i)
    let q : Phase aux := fun v => a v
    exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,mem_realized.mpr ⟨a,agrees,fun _ _ => rfl,model⟩⟩
  simpa using (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Phase aux)) sets limit (fun q _ => counts q))

end Capacity

private theorem rare_majority {a b c s : Bool}
    (ab : ¬ (a = s ∧ b = s)) (ac : ¬ (a = s ∧ c = s)) (bc : ¬ (b = s ∧ c = s)) :
    majority a b c ≠ s := by
  revert a b c s
  decide

private theorem lift_outside {f : CNF Nat} {aux : Finset Nat} {p : Pair}
    (exact : RepresentsRelation f aux (Target p)) {a : Nat → Bool} (yes : f.eval a = true) :
    Target p a :=
  (exact a).mp ⟨a,fun _ _ => rfl,yes⟩

private theorem forbidden_triple {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) (width : ∀ r ∈ f,r.length ≤ 3)
    {q : Phase aux} {a b c : Nat → Bool}
    (aa : InPhase f aux q a) (bb : InPhase f aux q b) (cc : InPhase f aux q c) (side : Bool)
    (shared : majority (a p.shared) (b p.shared) (c p.shared) ≠ hot p side)
    (rare : ∀ v ∈ wing p side,
      ¬ (a v = p.sign v ∧ b v = p.sign v) ∧
      ¬ (a v = p.sign v ∧ c v = p.sign v) ∧ ¬ (b v = p.sign v ∧ c v = p.sign v)) : False := by
  have ok := phase_majority_of_triples exact (extends_triples shape) width q a b c aa bb cc
  rcases lift_outside exact ok.2 side with yes | ⟨v,hv,yes⟩
  · exact shared yes
  · obtain ⟨ab,ac,bc⟩ := rare v hv
    exact rare_majority ab ac bc yes

abbrev Grid (p : Pair) := ↥p.left × ↥p.right

def gridKey {p : Pair} (x : Grid p) (side : Bool) : Nat := if side then x.1 else x.2

private theorem grid_key_mem {p : Pair} (x : Grid p) (side : Bool) : gridKey x side ∈ wing p side := by
  cases side
  · exact x.2.property
  · exact x.1.property

def grid {p : Pair} (x : Grid p) (v : Nat) : Bool :=
  if v = p.shared then !p.leftHot else
  if v = x.1.val ∨ v = x.2.val then p.sign v else !(p.sign v)

private theorem grid_pattern {p : Pair} (shape : Shape p) (x : Grid p) (side : Bool) {v : Nat}
    (used : v ∈ wing p side) : grid x v = p.sign v ↔ gridKey x side = v := by
  have off : v ≠ p.shared := fun eq => shared_off shape side (eq ▸ used)
  have neither : v ≠ gridKey x (!side) := fun eq =>
    Finset.disjoint_left.mp (other_disjoint shape side) used (eq ▸ grid_key_mem x (!side))
  cases side with
  | false =>
    change v ≠ x.1.val at neither
    simp [grid,gridKey,off,neither,eq_comm]
  | true =>
    change v ≠ x.2.val at neither
    simp [grid,gridKey,off,neither,eq_comm]

private theorem grid_valid {p : Pair} (shape : Shape p) (x : Grid p) : Target p (grid x) := by
  intro side
  have used := grid_key_mem x side
  exact Or.inr ⟨_,used,(grid_pattern shape x side used).mpr rfl⟩

private theorem grid_coordinate {p : Pair} (shape : Shape p) (aligned : p.leftHot = p.rightHot)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p))
    (width : ∀ r ∈ f,r.length ≤ 3) (q : Phase aux) (side : Bool) :
    ((realized f aux (grid (p := p)) q).image (fun x => gridKey x side)).card ≤ 2 := by
  classical
  by_contra! tooMany
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp tooMany
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨a,ag,aa⟩ := mem_realized.mp hx
  obtain ⟨b,bg,bb⟩ := mem_realized.mp hy
  obtain ⟨c,cg,cc⟩ := mem_realized.mp hz
  have cold {m : Nat → Bool} {x : Grid p} (same : ∀ v ∉ aux,m v = grid x v) :
      m p.shared = !hot p side := by
    rw [same _ (shared_external shape exact)]
    cases side <;> simp [grid,hot,aligned]
  apply forbidden_triple shape exact width aa bb cc side
  · rw [majorityFirstSecond _ _ _ _ (cold ag) (cold bg)]
    cases hot p side <;> decide
  · intro v used
    have lift {m : Nat → Bool} {x : Grid p} (same : ∀ n ∉ aux,m n = grid x n)
        (on : m v = p.sign v) : gridKey x side = v :=
      (grid_pattern shape x side used).mp ((same v (wing_external shape exact side used)).symm.trans on)
    exact ⟨fun h => ij ((lift ag h.1).trans (lift bg h.2).symm),
      fun h => ik ((lift ag h.1).trans (lift cg h.2).symm),
      fun h => jk ((lift bg h.1).trans (lift cg h.2).symm)⟩

private theorem grid_capacity {p : Pair} (shape : Shape p) (aligned : p.leftHot = p.rightHot)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p))
    (width : ∀ r ∈ f,r.length ≤ 3) (q : Phase aux) :
    (realized f aux (grid (p := p)) q).card ≤ 4 := by
  classical
  let xs := realized f aux (grid (p := p)) q
  let lx := xs.image (fun x => gridKey x true)
  let ly := xs.image (fun x => gridKey x false)
  let item (x : Grid p) : Nat × Nat := (gridKey x true,gridKey x false)
  have inj : Function.Injective item := by
    intro x y eq
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst eq)
    · exact Subtype.ext (congrArg Prod.snd eq)
  have sub : xs.image item ⊆ lx ×ˢ ly := by
    intro v seen
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp seen
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
  calc
    xs.card = (xs.image item).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ (lx ×ˢ ly).card := Finset.card_le_card sub
    _ = lx.card * ly.card := Finset.card_product _ _
    _ ≤ 4 := Nat.mul_le_mul (grid_coordinate shape aligned exact width q true)
      (grid_coordinate shape aligned exact width q false)

theorem aligned_capacity {p : Pair} (shape : Shape p) (aligned : p.leftHot = p.rightHot)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p))
    (width : ∀ r ∈ f,r.length ≤ 3) : 9 ≤ 2^aux.card * 4 := by
  have bound := capacity exact (grid (p := p)) (grid_valid shape) 4 (grid_capacity shape aligned exact width)
  simpa [Grid,Fintype.card_prod,shape.1,shape.2.1] using bound

abbrev Single (p : Pair) := ↥p.left ⊕ ↥p.right

def sideOf {p : Pair} : Single p → Bool
  | .inl _ => true
  | .inr _ => false

def key {p : Pair} : Single p → Nat
  | .inl x => x
  | .inr x => x

private theorem key_mem {p : Pair} (x : Single p) : key x ∈ wing p (sideOf x) := by
  cases x with
  | inl x => exact x.property
  | inr x => exact x.property

private theorem key_separates {p : Pair} {x y : Single p}
    (side : sideOf x = sideOf y) (same : key x = key y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl (Subtype.ext same)
  · cases side
  · cases side
  · exact congrArg Sum.inr (Subtype.ext same)

def single {p : Pair} (x : Single p) (v : Nat) : Bool :=
  if v = p.shared then !hot p (sideOf x) else
  if v = key x then p.sign v else !(p.sign v)

private theorem single_pattern {p : Pair} (shape : Shape p) (x : Single p) (side : Bool)
    {v : Nat} (used : v ∈ wing p side) :
    single x v = p.sign v ↔ sideOf x = side ∧ key x = v := by
  have off : v ≠ p.shared := fun eq => shared_off shape side (eq ▸ used)
  by_cases same : sideOf x = side
  · simp [single,off,same,eq_comm]
  · have other : sideOf x = !side := (selected_or_other (sideOf x) side).resolve_left same
    have different : v ≠ key x := fun eq =>
      Finset.disjoint_left.mp (other_disjoint shape side) used (eq ▸ (other ▸ key_mem x))
    simp [single,off,same,different]

private theorem single_valid {p : Pair} (shape : Shape p) (opposite : p.leftHot ≠ p.rightHot)
    (x : Single p) : Target p (single x) := by
  intro side
  by_cases same : sideOf x = side
  · have used : key x ∈ wing p side := same ▸ key_mem x
    exact Or.inr ⟨_,used,(single_pattern shape x side used).mpr ⟨same,rfl⟩⟩
  · have other := (selected_or_other (sideOf x) side).resolve_left same
    left
    cases side <;> cases h : p.leftHot <;> cases j : p.rightHot <;>
      simp_all [single,hot]

private theorem single_two_same {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) (width : ∀ r ∈ f,r.length ≤ 3)
    {q : Phase aux} {x y z : Single p}
    (hx : x ∈ realized f aux single q) (hy : y ∈ realized f aux single q) (hz : z ∈ realized f aux single q)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (same : sideOf x = sideOf y) : False := by
  obtain ⟨a,ag,aa⟩ := mem_realized.mp hx
  obtain ⟨b,bg,bb⟩ := mem_realized.mp hy
  obtain ⟨c,cg,cc⟩ := mem_realized.mp hz
  apply forbidden_triple shape exact width aa bb cc (sideOf x)
  · have offA : a p.shared = !hot p (sideOf x) := by
      rw [ag _ (shared_external shape exact)]
      simp [single]
    have offB : b p.shared = !hot p (sideOf x) := by
      rw [bg _ (shared_external shape exact)]
      simp [single,← same]
    rw [majorityFirstSecond _ _ _ _ offA offB]
    cases hot p (sideOf x) <;> decide
  · intro v used
    have lift {m : Nat → Bool} {i : Single p} (agree : ∀ n ∉ aux,m n = single i n)
        (seen : m v = p.sign v) : sideOf i = sideOf x ∧ key i = v :=
      (single_pattern shape i _ used).mp ((agree v (wing_external shape exact _ used)).symm.trans seen)
    have different {m n : Nat → Bool} {i j : Single p} (diff : i ≠ j)
        (im : ∀ v ∉ aux,m v = single i v) (jn : ∀ v ∉ aux,n v = single j v)
        (pair : m v = p.sign v ∧ n v = p.sign v) : False := by
      obtain ⟨leftSide,leftKey⟩ := lift im pair.1
      obtain ⟨rightSide,rightKey⟩ := lift jn pair.2
      exact diff (key_separates (leftSide.trans rightSide.symm) (leftKey.trans rightKey.symm))
    exact ⟨different xy ag bg,different xz ag cg,different yz bg cg⟩

private theorem single_capacity {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) (width : ∀ r ∈ f,r.length ≤ 3) (q : Phase aux) :
    (realized f aux (single (p := p)) q).card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := Finset.two_lt_card.mp big
  have sides : sideOf x = sideOf y ∨ sideOf x = sideOf z ∨ sideOf y = sideOf z := by
    cases sideOf x <;> cases sideOf y <;> cases sideOf z <;> decide
  rcases sides with same | same | same
  · exact single_two_same shape exact width hx hy hz xy xz yz same
  · exact single_two_same shape exact width hx hz hy xz xy (Ne.symm yz) same
  · exact single_two_same shape exact width hy hz hx yz (Ne.symm xy) (Ne.symm xz) same

theorem opposite_capacity {p : Pair} (shape : Shape p) (opposite : p.leftHot ≠ p.rightHot)
    {f : CNF Nat} {aux : Finset Nat} (exact : RepresentsRelation f aux (Target p))
    (width : ∀ r ∈ f,r.length ≤ 3) : 6 ≤ 2^aux.card * 2 := by
  have bound := capacity exact (single (p := p)) (single_valid shape opposite) 2 (single_capacity shape exact width)
  simpa [Single,Fintype.card_sum,shape.1,shape.2.1] using bound

theorem needs_two {p : Pair} (shape : Shape p) {f : CNF Nat} {aux : Finset Nat}
    (exact : RepresentsRelation f aux (Target p)) (width : ∀ r ∈ f,r.length ≤ 3) :
    2 ≤ aux.card := by
  by_contra! tooFew
  have phases : 2^aux.card ≤ 2 := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show aux.card ≤ 1 by omega)
  by_cases same : p.leftHot = p.rightHot
  · have impossible := aligned_capacity shape same exact width
    omega
  · have impossible := opposite_capacity shape same exact width
    omega

end CanonicalResidual.WideAuxiliary.JointBoundary.OneShared
