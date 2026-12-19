import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityStaticExact

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static.Ground

open SignedSharing (Triple)

abbrev Rule := List Fact × Fact

def keys (q : Query) : List Nat := q.2.1 :: q.2.2 :: Pivot.names q.1

def globalFor (ns : List Nat) (p : Nat) : List Rule :=
  ([],.equal p p) :: ns.flatMap fun t =>
    [([],.marked p t t),([.equal p t],.equal t p)] ++ ns.flatMap fun x =>
      [([.equal p t,.equal t x],.equal p x),([.equal p x,.marked p t x],.equal p t)] ++
      ns.map fun y => ([.equal x y,.marked p t x],.marked p t y)

def rowsFor (p t : Nat) : Triple → List Rule
  | (x,y,z) =>
    [([.equal p y,.marked p t x],.marked p t z),
      ([.equal p z,.marked p t x],.marked p t y),
      ([.equal p x,.marked p t y,.marked p t z],.equal p t)]

def program (q : Query) : List Rule :=
  (keys q).flatMap fun p =>
    globalFor (keys q) p ++ (keys q).flatMap fun t => q.1.flatMap (rowsFor p t)

def Holds (S : Fact → Prop) (r : Rule) : Prop := (∀ a ∈ r.1, S a) → S r.2

def Closed (q : Query) (S : Fact → Prop) : Prop := ∀ r ∈ program q, Holds S r

private theorem holds0 (S : Fact → Prop) (b : Fact) :
    Holds S ([],b) ↔ S b := by
  simp [Holds]

private theorem holds1 (S : Fact → Prop) (a b : Fact) :
    Holds S ([a],b) ↔ (S a → S b) := by
  simp [Holds]

private theorem holds2 (S : Fact → Prop) (a b c : Fact) :
    Holds S ([a,b],c) ↔ (S a → S b → S c) := by
  simp [Holds, or_comm, and_imp]

private theorem holds3 (S : Fact → Prop) (a b c d : Fact) :
    Holds S ([a,b,c],d) ↔ (S a → S b → S c → S d) := by
  simp [Holds, or_comm, and_imp]

private theorem global_member {q : Query} {p : Nat} {r : Rule} (kp : p ∈ keys q)
    (listed : r ∈ globalFor (keys q) p) : r ∈ program q :=
  List.mem_flatMap.mpr ⟨p,kp,List.mem_append_left _ listed⟩

private theorem row_member {q : Query} {p t : Nat} {orig : Triple} {r : Rule}
    (kp : p ∈ keys q) (kt : t ∈ keys q) (used : orig ∈ q.1) (listed : r ∈ rowsFor p t orig) :
    r ∈ program q :=
  List.mem_flatMap.mpr ⟨p,kp,List.mem_append_right _
    (List.mem_flatMap.mpr ⟨t,kt,List.mem_flatMap.mpr ⟨orig,used,listed⟩⟩)⟩

theorem derives_closed (q : Query) : Closed q (Derives q.1) := by
  intro r listed
  obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp listed
  rcases List.mem_append.mp hit with global | localRules
  · rcases List.mem_cons.mp global with rfl | used
    · exact (holds0 ..).mpr (.reflexive p)
    obtain ⟨t,_,hit⟩ := List.mem_flatMap.mp used
    rcases List.mem_append.mp hit with first | later
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl | rfl
      · exact (holds0 ..).mpr (.seed p t)
      · exact (holds1 ..).mpr Derives.symmetric
    obtain ⟨x,_,hit⟩ := List.mem_flatMap.mp later
    rcases List.mem_append.mp hit with first | later
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl | rfl
      · exact (holds2 ..).mpr Derives.transitive
      · exact (holds2 ..).mpr Derives.pinClash
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp later
    exact (holds2 ..).mpr Derives.inherit
  · obtain ⟨t,_,used⟩ := List.mem_flatMap.mp localRules
    obtain ⟨⟨x,y,z⟩,source,hit⟩ := List.mem_flatMap.mp used
    simp only [rowsFor,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact (holds2 ..).mpr (Derives.forceRight source)
    · exact (holds2 ..).mpr (Derives.forceLeft source)
    · exact (holds3 ..).mpr (Derives.rowClash source)

def clip (q : Query) (x : Nat) : Nat := if x ∈ keys q then x else q.2.1

theorem clip_fixes {q : Query} {x : Nat} (used : x ∈ keys q) : clip q x = x :=
  by simp [clip,used]

theorem clip_mem (q : Query) (x : Nat) : clip q x ∈ keys q := by
  unfold clip
  split
  next h => exact h
  next => exact List.mem_cons_self

private theorem row_keys {q : Query} {x y z : Nat} (used : (x,y,z) ∈ q.1) :
    x ∈ keys q ∧ y ∈ keys q ∧ z ∈ keys q := by
  have one (n : Nat) (localName : n ∈ Pivot.rowNames (x,y,z)) : n ∈ keys q :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(x,y,z),used,localName⟩))
  exact ⟨one x (by simp [Pivot.rowNames]),one y (by simp [Pivot.rowNames]),one z (by simp [Pivot.rowNames])⟩

def OnKeys (q : Query) : Fact → Prop
  | .equal p x => p ∈ keys q ∧ x ∈ keys q
  | .marked p t x => p ∈ keys q ∧ t ∈ keys q ∧ x ∈ keys q

def clipped (q : Query) : Fact → Fact
  | .equal p x => .equal (clip q p) (clip q x)
  | .marked p t x => .marked (clip q p) (clip q t) (clip q x)

theorem clipped_fixes {q : Query} {a : Fact} (listed : OnKeys q a) : clipped q a = a := by
  cases a
  · exact congrArg₂ Fact.equal (clip_fixes listed.1) (clip_fixes listed.2)
  · simp only [clipped,clip_fixes listed.1,clip_fixes listed.2.1,clip_fixes listed.2.2]

theorem closed_of_derives {q : Query} {S : Fact → Prop} (closed : Closed q S)
    {a : Fact} (proof : Derives q.1 a) : S (clipped q a) := by
  have live := clip_mem q
  induction proof with
  | reflexive p =>
    apply (holds0 ..).mp (closed _ (global_member (live p) _))
    exact List.mem_cons_self
  | @symmetric p x _ ih =>
    apply (holds1 ..).mp (closed _ (global_member (live p) _)) ih
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨clip q x,live x,by simp [clipped]⟩)
  | @transitive p x y _ _ h₁ h₂ =>
    apply (holds2 ..).mp (closed _ (global_member (live p) _)) h₁ h₂
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨clip q x,live x,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨clip q y,live y,by simp [clipped]⟩)⟩)
  | seed p t =>
    apply (holds0 ..).mp (closed _ (global_member (live p) _))
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨clip q t,live t,by simp [clipped]⟩)
  | @inherit p t x y _ _ h₁ h₂ =>
    apply (holds2 ..).mp (closed _ (global_member (live p) _)) h₁ h₂
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨clip q t,live t,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨clip q x,live x,
        List.mem_append_right _ (List.mem_map.mpr ⟨clip q y,live y,rfl⟩)⟩)⟩)
  | @pinClash p t x _ _ h₁ h₂ =>
    apply (holds2 ..).mp (closed _ (global_member (live p) _)) h₁ h₂
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨clip q t,live t,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨clip q x,live x,by simp [clipped]⟩)⟩)
  | @forceRight p t x y z used _ _ h₁ h₂ =>
    obtain ⟨cx,cy,cz⟩ := row_keys used
    change S (.equal (clip q p) (clip q y)) at h₁
    change S (.marked (clip q p) (clip q t) (clip q x)) at h₂
    change S (.marked (clip q p) (clip q t) (clip q z))
    rw [clip_fixes cy] at h₁
    rw [clip_fixes cx] at h₂
    rw [clip_fixes cz]
    exact (holds2 ..).mp (closed _ (row_member (live p) (live t) used (by simp [rowsFor]))) h₁ h₂
  | @forceLeft p t x y z used _ _ h₁ h₂ =>
    obtain ⟨cx,cy,cz⟩ := row_keys used
    change S (.equal (clip q p) (clip q z)) at h₁
    change S (.marked (clip q p) (clip q t) (clip q x)) at h₂
    change S (.marked (clip q p) (clip q t) (clip q y))
    rw [clip_fixes cz] at h₁
    rw [clip_fixes cx] at h₂
    rw [clip_fixes cy]
    exact (holds2 ..).mp (closed _ (row_member (live p) (live t) used (by simp [rowsFor]))) h₁ h₂
  | @rowClash p t x y z used _ _ _ h₁ h₂ h₃ =>
    obtain ⟨cx,cy,cz⟩ := row_keys used
    change S (.equal (clip q p) (clip q x)) at h₁
    change S (.marked (clip q p) (clip q t) (clip q y)) at h₂
    change S (.marked (clip q p) (clip q t) (clip q z)) at h₃
    rw [clip_fixes cx] at h₁
    rw [clip_fixes cy] at h₂
    rw [clip_fixes cz] at h₃
    change S (.equal (clip q p) (clip q t))
    exact (holds3 ..).mp (closed _ (row_member (live p) (live t) used (by simp [rowsFor]))) h₁ h₂ h₃

theorem entailed_exact {q : Query} {a : Fact} (listed : OnKeys q a) :
    (∀ S, Closed q S → S a) ↔ Derives q.1 a := by
  constructor
  · exact fun inferred => inferred _ (derives_closed q)
  · intro inferred S closed
    have derived := closed_of_derives closed inferred
    rwa [clipped_fixes listed] at derived

theorem entailed_equality_iff {q out : Query} {ρ : Nat → Nat} (reduced : Reduction q out ρ)
    (fixed : IncidentEquality.select out = none) {p t : Nat} (kp : p ∈ keys q) (kt : t ∈ keys q) :
    (∀ S, Closed q S → S (.equal p t)) ↔ ρ p = ρ t :=
  (entailed_exact (a := .equal p t) ⟨kp,kt⟩).trans (normal_form_equality_exact reduced fixed p t)

theorem same_class_active {q : Query} {p t : Nat} (hit : Derives q.1 (.equal p t))
    (kp : p ∈ keys q) : t ∈ keys q := by
  by_contra outside
  let a (x : Nat) : Bool := x == t
  have falseOn (x : Nat) (hx : x ∈ keys q) : a x = false := by
    have distinct : x ≠ t := fun eq => outside (eq ▸ hx)
    simp [a,distinct]
  have valid : SignedSharing.Source q.1 a := by
    rintro ⟨x,y,z⟩ used
    have present := row_keys used
    exact Or.inl ((falseOn x present.1).trans (falseOn y present.2.1).symm)
  have same := hit.sound a valid
  change a p = a t at same
  rw [falseOn p kp,show a t = true by simp [a]] at same
  exact Bool.noConfusion same

theorem representative_active {q : Query} {p : Nat} (kp : p ∈ keys q) :
    representative q.1 p ∈ keys q :=
  same_class_active (representative_member ..) kp

private theorem flatMap_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (uniform : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    rw [uniform x List.mem_cons_self, ih (fun y used => uniform y (List.mem_cons_of_mem x used))]
    exact Nat.add_comm ..

theorem keys_length (q : Query) : (keys q).length = 2 + q.1.length * 3 := by
  unfold keys Pivot.names
  simp only [List.length_cons]
  rw [flatMap_length q.1 Pivot.rowNames 3 (by intro a _; rfl)]
  omega

theorem global_length (ns : List Nat) (p : Nat) :
    (globalFor ns p).length = 1 + ns.length * (2 + ns.length * (2 + ns.length)) := by
  unfold globalFor
  simp only [List.length_cons]
  rw [flatMap_length ns _ (2 + ns.length * (2 + ns.length))]
  · omega
  · intro t _
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [flatMap_length ns _ (2 + ns.length)]
    intro x _
    simp
    omega

theorem program_length (q : Query) :
    let s := (keys q).length
    (program q).length = s * (1 + s * (2 + s * (2 + s)) + s * (q.1.length * 3)) := by
  dsimp only [program]
  apply flatMap_length
  intro p _
  simp only [List.length_append,global_length]
  congr 1
  apply flatMap_length
  intro t _
  apply flatMap_length
  rintro ⟨x,y,z⟩ _
  rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Static.Ground
