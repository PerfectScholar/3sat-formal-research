import ResidualChoiceFrontierMajorityValueSplit
import BoundaryStates

/-! Full ladder wires force the tie value that prevents complementary ports from
transmitting a third decoded state. The obstruction survives existential projection. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier

def EscapeTie (op : Operations) (p : Nat) : Prop :=
  ∀ a b c : Value, a ≠ b → a ≠ c → b ≠ c → op.apply p a b c = escape

private def twoOf {α : Type} (a b c k : α) : Prop :=
  (a = k ∧ b = k) ∨ (a = k ∧ c = k) ∨ (b = k ∧ c = k)

private theorem vote_two (op : Operations) (p : Nat) {a b c k : Value}
    (repeated : twoOf a b c k) : op.apply p a b c = k := by
  rcases repeated with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact op.left _ _ _
  · exact op.middle _ _ _
  · exact op.right _ _ _

private def partner (k a : Value) : Value := if a = k ∨ a = escape then k else escape

private theorem partner_two {k a b c : Value} (off : k ≠ escape)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    twoOf (partner k a) (partner k b) (partner k c) k := by
  unfold twoOf
  rcases k with _ | (_ | _) <;> rcases a with _ | (_ | _) <;>
    rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;>
      (first | contradiction | decide)

private def place (u v : Nat) (x y : Value) : Assignment :=
  fun w => if w = u then x else if w = v then y else escape

private theorem place_left (u v : Nat) (x y : Value) : place u v x y u = x := by
  simp [place]

private theorem place_right {u v : Nat} (ne : u ≠ v) (x y : Value) : place u v x y v = y := by
  simp [place,Ne.symm ne]

private theorem place_wire {u v : Nat} (ne : u ≠ v) (k x : Value) :
    eval (wire u v) (place u v x (partner k x)) = true := by
  apply (wire_exact _ _ _).mpr
  rw [place_left,place_right ne]
  by_cases hx : x = k ∨ x = escape
  · rcases hx with same | on
    · exact .inr (.inr (by simp [partner,same]))
    · exact .inl on
  · exact .inr (.inl (by simp [partner,hx]))

theorem full_wire_left_tie {op : Operations} {u v : Nat} (ne : u ≠ v)
    (closed : TableClosedBy op (wire u v)) : EscapeTie op u := by
  intro a b c ab ac bc
  have forces (k : Value) (off : k ≠ escape) :
      op.apply u a b c = escape ∨ op.apply u a b c = k := by
    have joined := closed _ _ _ (place_wire ne k a) (place_wire ne k b) (place_wire ne k c)
    have reads := (wire_exact _ _ _).mp joined
    have repeated := vote_two op v (partner_two off ab ac bc)
    simp only [combineBy,place_left,place_right ne,repeated] at reads
    exact reads.elim Or.inl (fun h => .inr (h.resolve_left off))
  rcases forces before (by decide) with on | first
  · exact on
  rcases forces after (by decide) with on | last
  · exact on
  · exact ((by decide : before ≠ after) (first.symm.trans last)).elim

private theorem wire_symm (u v : Nat) (a : Assignment) :
    eval (wire u v) a = true ↔ eval (wire v u) a = true := by
  rw [wire_exact,wire_exact]
  constructor <;> rintro (one | two | same)
  · exact .inr (.inl one)
  · exact .inl two
  · exact .inr (.inr same.symm)
  · exact .inr (.inl one)
  · exact .inl two
  · exact .inr (.inr same.symm)

theorem full_wire_right_tie {op : Operations} {u v : Nat} (ne : u ≠ v)
    (closed : TableClosedBy op (wire u v)) : EscapeTie op v := by
  exact full_wire_left_tie (Ne.symm ne) (fun a b c ha hb hc =>
    (wire_symm u v _).mp (closed a b c ((wire_symm u v a).mpr ha)
      ((wire_symm u v b).mpr hb) ((wire_symm u v c).mpr hc)))

theorem phaseRule_escape_tie (p : Nat) : EscapeTie phaseRule p := by
  intro a b c ab ac bc
  simp [phaseRule,Ties.rule,Ties.chooseTie,ab,ac,bc]

private theorem bool_majority_repeated (a b c : Bool) :
    twoOf a b c (BoundaryStates.majority a b c) := by
  unfold twoOf
  cases a <;> cases b <;> cases c <;> decide

private theorem true_vote (op : Operations) (p : Nat) {a b c : Value}
    (h : twoOf (decode a) (decode b) (decode c) true) : op.apply p a b c = escape := by
  apply vote_two
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact .inl ⟨(decode_true _).mp h,(decode_true _).mp k⟩
  · exact .inr (.inl ⟨(decode_true _).mp h,(decode_true _).mp k⟩)
  · exact .inr (.inr ⟨(decode_true _).mp h,(decode_true _).mp k⟩)

def ComplementAt (R : Assignment → Prop) (p n : Nat) : Prop :=
  ∀ a, R a → decode (a n) = !(decode (a p))

theorem complement_false_codes_agree {R : Assignment → Prop} {op : Operations} {p n : Nat}
    (closed : ClosedBy op R) (tie : EscapeTie op p) (opposite : ComplementAt R p n)
    {a b c : Assignment} (ha : R a) (hb : R b) (hc : R c)
    (offA : decode (a p) = false) (offB : decode (b p) = false) (onC : decode (c p) = true) :
    a p = b p := by
  by_contra different
  have ac : a p ≠ c p := fun same => by rw [same,onC] at offA; contradiction
  have bc : b p ≠ c p := fun same => by rw [same,onC] at offB; contradiction
  have an := (decode_true _).mp (by rw [opposite a ha,offA]; rfl : decode (a n) = true)
  have bn := (decode_true _).mp (by rw [opposite b hb,offB]; rfl : decode (b n) = true)
  have conflict := opposite _ (closed a b c ha hb hc)
  simp only [combineBy,tie _ _ _ different ac bc,an,bn,op.left,decode_escape] at conflict
  contradiction

theorem complement_decoded_vote {R : Assignment → Prop} {op : Operations} {p n : Nat}
    (closed : ClosedBy op R) (opposite : ComplementAt R p n)
    {a b c : Assignment} (ha : R a) (hb : R b) (hc : R c) :
    decode (combineBy op a b c p) = BoundaryStates.majority (decode (a p)) (decode (b p)) (decode (c p)) := by
  have repeated := bool_majority_repeated (decode (a p)) (decode (b p)) (decode (c p))
  cases tally : BoundaryStates.majority (decode (a p)) (decode (b p)) (decode (c p))
  · rw [tally] at repeated
    have mate {d : Assignment} (ok : R d) (off : decode (d p) = false) : decode (d n) = true := by
      rw [opposite d ok,off]
      rfl
    have partnerVotes : twoOf (decode (a n)) (decode (b n)) (decode (c n)) true := by
      rcases repeated with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
      · exact .inl ⟨mate ha h,mate hb k⟩
      · exact .inr (.inl ⟨mate ha h,mate hc k⟩)
      · exact .inr (.inr ⟨mate hb h,mate hc k⟩)
    have joined := opposite _ (closed a b c ha hb hc)
    change decode (op.apply n (a n) (b n) (c n)) = _ at joined
    rw [true_vote op n partnerVotes,decode_escape] at joined
    cases h : decode (combineBy op a b c p)
    · rfl
    · rw [h] at joined
      contradiction
  · rw [tally] at repeated
    exact (decode_true _).mpr (true_vote op p repeated)

def Projected (R : Assignment → Prop) (pos : Nat → Nat) (scope : List Nat) (b : Nat → Bool) : Prop :=
  ∃ a,R a ∧ ∀ x ∈ scope,decode (a (pos x)) = b x

theorem projected_majority {R : Assignment → Prop} {op : Operations} {pos neg : Nat → Nat}
    {scope : List Nat} (closed : ClosedBy op R)
    (opposite : ∀ x ∈ scope,ComplementAt R (pos x) (neg x)) :
    BoundaryStates.MajorityClosed (Projected R pos scope) := by
  rintro a b c ⟨aa,ha,readA⟩ ⟨bb,hb,readB⟩ ⟨cc,hc,readC⟩
  refine ⟨combineBy op aa bb cc,closed _ _ _ ha hb hc,fun x hx => ?_⟩
  rw [complement_decoded_vote closed (opposite x hx) ha hb hc,
    readA x hx,readB x hx,readC x hx]

theorem projected_pair_tests {R : Assignment → Prop} {op : Operations} {pos neg : Nat → Nat}
    {scope : List Nat} (closed : ClosedBy op R)
    (opposite : ∀ x ∈ scope,ComplementAt R (pos x) (neg x)) (b : Nat → Bool) :
    Projected R pos scope b ↔
      BoundaryStates.PairTests (Projected R pos scope) (scope.map fun x => (x,b x)) := by
  constructor
  · intro yes sub _ inside
    refine ⟨b,yes,fun p used => ?_⟩
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (inside p used)
    rfl
  · intro localTests
    obtain ⟨d,⟨extended,yes,reads⟩,agrees⟩ := BoundaryStates.extendFromPairTests _
      (projected_majority closed opposite) _ localTests
    refine ⟨extended,yes,fun x hx => (reads x hx).trans ?_⟩
    exact agrees (x,b x) (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem projection_obstruction {R : Assignment → Prop} {op : Operations} {pos neg : Nat → Nat}
    {scope : List Nat} (closed : ClosedBy op R)
    (opposite : ∀ x ∈ scope,ComplementAt R (pos x) (neg x)) {target : (Nat → Bool) → Prop}
    (failure : ¬ BoundaryStates.MajorityClosed target) :
    ¬ ∀ b,Projected R pos scope b ↔ target b := by
  intro exactProjection
  apply failure
  intro a b c ha hb hc
  exact (exactProjection _).mp (projected_majority closed opposite a b c
    ((exactProjection a).mpr ha) ((exactProjection b).mpr hb) ((exactProjection c).mpr hc))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedBarrier
