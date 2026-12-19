import ResidualChoiceFrontierMajorityValueSplitSignedExamples

/-! Sharing the signed single-port blocks makes their phase requests agree. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing

abbrev Triple := Nat × Nat × Nat
abbrev Form := List Triple
abbrev Requests := List (Nat × Nat)

def rowHolds (t : Triple) (b : Nat → Bool) : Prop :=
  b t.1 = b t.2.1 ∨ b t.1 = b t.2.2

def Source (f : Form) (b : Nat → Bool) : Prop := ∀ t ∈ f,rowHolds t b

def block (t : Triple) : Table := ([t.1,t.2.1,t.2.2],SignedBarrier.singlePortNAE.2)

def merge (f : Form) : Network := f.map block

def code (own control : Bool) : Value := if own then escape else if control then after else before

theorem code_reads (own control : Bool) : decode (code own control) = own := by
  cases own <;> cases control <;> rfl

private theorem code_false_injective : Function.Injective (code false) := by
  intro x y eq
  cases x <;> cases y <;> (first | rfl | contradiction)

private theorem word_spec (x y z : Value) :
    ([x,y,z] ∈ SignedBarrier.singlePortNAE.2) ↔
      (decode x = decode y ∨ decode x = decode z) ∧
      x = code (decode x) (decode z) ∧ y = code (decode y) (decode y) ∧
      z = code (decode z) (decode x) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> decide

theorem block_exact (t : Triple) (a : Assignment) :
    eval (block t) a = true ↔
      rowHolds t (fun x => decode (a x)) ∧
      a t.1 = code (decode (a t.1)) (decode (a t.2.2)) ∧
      a t.2.1 = code (decode (a t.2.1)) (decode (a t.2.1)) ∧
      a t.2.2 = code (decode (a t.2.2)) (decode (a t.1)) :=
  List.contains_iff_mem.trans (word_spec _ _ _)

private def wordVote (a b c : Word) : Word := [
  phaseRule.apply 0 (a.getD 0 before) (b.getD 0 before) (c.getD 0 before),
  phaseRule.apply 0 (a.getD 1 before) (b.getD 1 before) (c.getD 1 before),
  phaseRule.apply 0 (a.getD 2 before) (b.getD 2 before) (c.getD 2 before)]

theorem block_closed (t : Triple) : TableClosedBy phaseRule (block t) := by
  let rows := SignedBarrier.singlePortNAE.2
  have check : (rows.all fun a => rows.all fun b => rows.all fun c =>
    rows.contains (wordVote a b c)) = true := by decide +kernel
  intro a b c ha hb hc
  change rows.contains [a t.1,a t.2.1,a t.2.2] = true at ha
  change rows.contains [b t.1,b t.2.1,b t.2.2] = true at hb
  change rows.contains [c t.1,c t.2.1,c t.2.2] = true at hc
  have one := List.all_eq_true.mp check _ (List.contains_iff_mem.mp ha)
  have two := List.all_eq_true.mp one _ (List.contains_iff_mem.mp hb)
  exact List.all_eq_true.mp two _ (List.contains_iff_mem.mp hc)

theorem merge_closed (f : Form) : ∀ t ∈ merge f,TableClosedBy phaseRule t := by
  intro t h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact block_closed r

def rowRequests (t : Triple) : Requests := [(t.1,t.2.2),(t.2.1,t.2.1),(t.2.2,t.1)]

def requests (f : Form) : Requests := f.flatMap rowRequests

theorem requests_length (f : Form) : (requests f).length = 3 * f.length := by
  induction f with
  | nil => rfl
  | cons t rest ih =>
    change (rowRequests t ++ requests rest).length = 3 * (t :: rest).length
    simp [rowRequests,ih,Nat.mul_succ]

def Compatible (f : Form) (b : Nat → Bool) : Prop :=
  ∀ v p q,(v,p) ∈ requests f → (v,q) ∈ requests f → b v = false → b p = b q

def AliasesAgree (f : Form) (b : Nat → Bool) : Prop :=
  ∀ v p q,(v,p) ∈ requests f → (v,q) ∈ requests f → b p = b q

def controller (es : Requests) (v : Nat) : Nat :=
  ((es.find? (fun p => p.1 == v)).getD (v,v)).2

theorem controller_occurs {es : Requests} {v x : Nat} (used : (v,x) ∈ es) :
    (v,controller es v) ∈ es := by
  cases found : es.find? (fun p => p.1 == v) with
  | none =>
    have no := List.find?_eq_none.mp found (v,x) used
    exact (no (by simp)).elim
  | some p =>
    have seen := List.mem_of_find?_eq_some found
    have key : p.1 = v := beq_iff_eq.mp (List.find?_some (p := fun (p : Nat × Nat) => p.1 == v) found)
    have last : controller es v = p.2 := by simp [controller,found]
    rw [last,← key]
    exact seen

def Lifts (f : Form) (b : Nat → Bool) : Prop :=
  ∃ a,Holds (merge f) a ∧ ∀ v,decode (a v) = b v

theorem lift_exact (f : Form) (b : Nat → Bool) :
    Lifts f b ↔ Source f b ∧ Compatible f b := by
  constructor
  · rintro ⟨a,valid,read⟩
    have localBlock (t : Triple) (used : t ∈ f) :=
      (block_exact t a).mp (valid _ (List.mem_map_of_mem used))
    have fixed {v p : Nat} (demand : (v,p) ∈ requests f) : a v = code (b v) (b p) := by
      obtain ⟨t,ht,on⟩ := List.mem_flatMap.mp demand
      obtain ⟨_,hx,hy,hz⟩ := localBlock t ht
      simp only [rowRequests,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at on
      rcases on with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simpa only [read] using hx
      · simpa only [read] using hy
      · simpa only [read] using hz
    refine ⟨fun t ht => ?_,fun v p q left right off => ?_⟩
    · simpa only [rowHolds,read] using (localBlock t ht).1
    · have eq := (fixed left).symm.trans (fixed right)
      rw [off] at eq
      exact code_false_injective eq
  · rintro ⟨source,consistent⟩
    let a (v : Nat) := code (b v) (b (controller (requests f) v))
    have read (v : Nat) : decode (a v) = b v := code_reads ..
    have fixed {v p : Nat} (used : (v,p) ∈ requests f) : a v = code (b v) (b p) := by
      cases h : b v
      · have same := consistent v (controller (requests f) v) p (controller_occurs used) used h
        simp only [a,same,h]
      · simp [a,h,code]
    refine ⟨a,fun table used => ?_,read⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    apply (block_exact t a).mpr
    have all {v p : Nat} (live : (v,p) ∈ rowRequests t) := fixed (List.mem_flatMap.mpr ⟨t,ht,live⟩)
    simpa only [rowHolds,read] using
      (show rowHolds t b ∧ a t.1 = code (b t.1) (b t.2.2) ∧
        a t.2.1 = code (b t.2.1) (b t.2.1) ∧ a t.2.2 = code (b t.2.2) (b t.1) from
        ⟨source t ht,all List.mem_cons_self,all (by simp [rowRequests]),all (by simp [rowRequests])⟩)

theorem complement_source {f : Form} {b : Nat → Bool} (holds : Source f b) :
    Source f (fun v => !(b v)) := by
  intro t ht
  exact (holds t ht).imp (congrArg Bool.not) (congrArg Bool.not)

def Faithful (f : Form) : Prop := ∀ b, Lifts f b ↔ Source f b

theorem faithful_iff_controls (f : Form) :
    Faithful f ↔ ∀ b,Source f b → AliasesAgree f b := by
  constructor
  · intro safe b ok v p q left right
    cases active : b v
    · exact ((lift_exact f b).mp ((safe b).mpr ok)).2 v p q left right active
    · let other (x : Nat) := !(b x)
      have good := ((lift_exact f other).mp ((safe other).mpr (complement_source ok))).2
      have same := good v p q left right (by simp [other,active])
      simpa only [other,Bool.not_not] using congrArg Bool.not same
  · intro aliases b
    rw [lift_exact]
    exact ⟨And.left,fun source => ⟨source,fun v p q left right _ => aliases b source v p q left right⟩⟩

def anchorCheck (f : Form) (b : Nat → Bool) : Bool :=
  (requests f).all fun p => b p.1 || (b p.2 == b (controller (requests f) p.1))

theorem anchorCheck_exact (f : Form) (b : Nat → Bool) : anchorCheck f b = true ↔ Compatible f b := by
  rw [anchorCheck,List.all_eq_true]
  constructor
  · intro checked v p q left right off
    have one := checked (v,p) left
    have two := checked (v,q) right
    simp only [off,Bool.false_or,beq_iff_eq] at one two
    exact one.trans two.symm
  · intro compatible p used
    cases h : b p.1
    · simp only [Bool.false_or,beq_iff_eq]
      exact compatible p.1 p.2 _ used (controller_occurs used) h
    · rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing
