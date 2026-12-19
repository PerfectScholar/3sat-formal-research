import ResidualChoiceFrontierMajorityValueSplitSync

/-! An exact disjunction needs two false codes at all but at most two visible names. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def UniqueFalse (d : Value → Bool) : Prop :=
  ∀ a b,d a = false → d b = false → a = b

private theorem false_from_three {op : Operations} {v : Nat} {d : Value → Bool} {a b c : Value}
    (ha : d a = false) (hb : d b = false) (hc : d c = false) :
    d (op.apply v a b c) = false := by
  rcases Ordered.majority_conservative op v (a,b,c) with same | same | same
  · exact (congrArg d same).trans ha
  · exact (congrArg d same).trans hb
  · exact (congrArg d same).trans hc

theorem disjunction_no_three_unique_false {op : Operations} {ts : Network} {d : Nat → Value → Bool}
    {ns : List Nat} {x y z : Nat} (hx : x ∈ ns) (hy : y ∈ ns) (hz : z ∈ ns)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (closed : ∀ t ∈ ts,TableClosedBy op t)
    (exactOn : ∀ b,Decoded ts d ns b ↔ ∃ v ∈ ns,b v = true)
    (oneX : UniqueFalse (d x)) (oneY : UniqueFalse (d y)) (oneZ : UniqueFalse (d z)) : False := by
  let mark (k v : Nat) := v == k
  have off (v k : Nat) (different : v ≠ k) : mark k v = false :=
    beq_eq_false_iff_ne.mpr different
  have allowed (k : Nat) (hk : k ∈ ns) : Decoded ts d ns (mark k) :=
    (exactOn _).mpr ⟨k,hk,by simp [mark]⟩
  obtain ⟨a,ha,ra⟩ := allowed x hx
  obtain ⟨b,hb,rb⟩ := allowed y hy
  obtain ⟨c,hc,rc⟩ := allowed z hz
  have zero : Decoded ts d ns (fun _ => false) := by
    refine ⟨combineBy op a b c,holds_closed_by closed a b c ha hb hc,fun v hv => ?_⟩
    change d v (op.apply v (a v) (b v) (c v)) = false
    by_cases vx : v = x
    · subst v
      have offB := (rb x hx).trans (off x y xy)
      have offC := (rc x hx).trans (off x z xz)
      rw [oneX (b x) (c x) offB offC,op.right]
      exact offC
    by_cases vy : v = y
    · subst v
      have offA := (ra y hy).trans (off y x vx)
      have offC := (rc y hy).trans (off y z yz)
      rw [oneY (a y) (c y) offA offC,op.middle]
      exact offC
    by_cases vz : v = z
    · subst v
      have offA := (ra z hz).trans (off z x vx)
      have offB := (rb z hz).trans (off z y vy)
      rw [oneZ (a z) (b z) offA offB,op.left]
      exact offB
    · exact false_from_three (op := op) (v := v)
        ((ra v hv).trans (off v x vx)) ((rb v hv).trans (off v y vy)) ((rc v hv).trans (off v z vz))
  obtain ⟨_,_,bad⟩ := (exactOn _).mp zero
  contradiction

theorem disjunction_unique_false_bound {op : Operations} {ts : Network} {d : Nat → Value → Bool}
    {ns marks : List Nat} (sub : marks ⊆ ns) (unique : marks.Nodup)
    (closed : ∀ t ∈ ts,TableClosedBy op t)
    (exactOn : ∀ b,Decoded ts d ns b ↔ ∃ v ∈ ns,b v = true)
    (single : ∀ v ∈ marks,UniqueFalse (d v)) : marks.length ≤ 2 := by
  rcases marks with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · simp
  · simp
  · simp
  · have ⟨freshX,next⟩ := List.nodup_cons.mp unique
    have ⟨freshY,_⟩ := List.nodup_cons.mp next
    have yIn : y ∈ x::y::z::rest := by simp
    have zIn : z ∈ x::y::z::rest := by simp
    have xy : x ≠ y := fun h => freshX (by simp [h])
    have xz : x ≠ z := fun h => freshX (by simp [h])
    have yz : y ≠ z := fun h => freshY (by simp [h])
    exact (disjunction_no_three_unique_false (sub List.mem_cons_self) (sub yIn) (sub zIn) xy xz yz
      closed exactOn (single _ List.mem_cons_self) (single _ yIn) (single _ zIn)).elim

theorem disjunction_split_count {op : Operations} {ts : Network} {d : Nat → Value → Bool}
    {ns : List Nat} (distinctNames : ns.Nodup) (closed : ∀ t ∈ ts,TableClosedBy op t)
    (exactOn : ∀ b,Decoded ts d ns b ↔ ∃ v ∈ ns,b v = true) :
    ∃ split : List Nat,split ⊆ ns ∧ split.Nodup ∧ ns.length-2 ≤ split.length ∧
      ∀ v ∈ split,∃ a b,d v a = false ∧ d v b = false ∧ a ≠ b := by
  classical
  let single (v : Nat) : Bool := decide (UniqueFalse (d v))
  let marks := ns.filter single
  let split := ns.filter fun v => !single v
  have markSub : marks ⊆ ns := fun _ h => (List.mem_filter.mp h).1
  have small : marks.length ≤ 2 := disjunction_unique_false_bound markSub
    (distinctNames.filter single) closed exactOn
    (fun _ h => of_decide_eq_true ((List.mem_filter.mp h).2))
  have count : ns.length = marks.length + split.length := by
    simpa only [marks,split,List.countP_eq_length_filter,decide_not,Bool.decide_coe] using
      (List.length_eq_countP_add_countP single (l := ns))
  refine ⟨split,fun _ h => (List.mem_filter.mp h).1,distinctNames.filter _,by omega,?_⟩
  intro v hv
  have bad : (!single v) = true := (List.mem_filter.mp hv).2
  have no : ¬ UniqueFalse (d v) := fun h => by simp [single,h] at bad
  unfold UniqueFalse at no
  push Not at no
  exact no

def endDecode (u v x : Nat) (a : Value) : Bool :=
  if x = u then a != before else if x = v then a != after else decode a

theorem endDecode_left (u v : Nat) : UniqueFalse (endDecode u v u) := by
  intro a b ha hb
  have ea : a = before := by simpa [endDecode] using ha
  have eb : b = before := by simpa [endDecode] using hb
  exact ea.trans eb.symm

theorem endDecode_right {u v : Nat} (different : v ≠ u) : UniqueFalse (endDecode u v v) := by
  intro a b ha hb
  have ea : a = after := by simpa [endDecode,different] using ha
  have eb : b = after := by simpa [endDecode,different] using hb
  exact ea.trans eb.symm

theorem endDecode_interior {u v x : Nat} (left : x ≠ u) (right : x ≠ v) :
    ¬ UniqueFalse (endDecode u v x) := by
  intro h
  have eq := h before after (by simp [endDecode,left,right]) (by simp [endDecode,left,right])
  contradiction

theorem endDecode_exactly_two {u v : Nat} (different : v ≠ u) (x : Nat) :
    UniqueFalse (endDecode u v x) ↔ x = u ∨ x = v := by
  constructor
  · intro h
    by_cases left : x = u
    · exact .inl left
    by_cases right : x = v
    · exact .inr right
    exact (endDecode_interior left right h).elim
  · rintro (left | right)
    · rw [left]
      exact endDecode_left u v
    · rw [right]
      exact endDecode_right different

theorem endDecode_agrees (u v : Nat) (middle : List Nat) {a : Assignment}
    (valid : Holds (ladder (u::(middle++[v]))) a) :
    ∀ x,endDecode u v x (a x) = decode (a x) := by
  intro x
  by_cases left : x = u
  · subst x
    rcases (leftEnd_exact u a).mp (valid _ List.mem_cons_self) with h | h <;>
      simp [h,endDecode,decode,before,escape]
  by_cases right : x = v
  · subst x
    have used : rightEnd v ∈ chain u (middle++[v]) := by
      rw [chain_zip,show u::(middle++[v]) = (u::middle)++[v] from rfl,List.getLastD_concat]
      exact List.mem_append_right _ List.mem_cons_self
    rcases (rightEnd_exact v a).mp (valid _ (List.mem_cons_of_mem _ used)) with h | h <;>
      simp [h,endDecode,left,decode,after,escape]
  · simp [endDecode,left,right]

theorem ladder_sharp_pointwise {u v : Nat} {middle : List Nat}
    (distinctNames : (u::(middle++[v])).Nodup) (b : Nat → Bool) :
    Decoded (ladder (u::(middle++[v]))) (endDecode u v) (u::(middle++[v])) b ↔
      ∃ x ∈ u::(middle++[v]),b x = true := by
  have agreement :
      Decoded (ladder (u::(middle++[v]))) (endDecode u v) (u::(middle++[v])) b ↔
      Decoded (ladder (u::(middle++[v]))) (fun _ => decode) (u::(middle++[v])) b := by
    constructor <;> rintro ⟨a,good,reads⟩ <;> refine ⟨a,good,fun x hx => ?_⟩
    · exact (endDecode_agrees u v middle good x).symm.trans (reads x hx)
    · exact (endDecode_agrees u v middle good x).trans (reads x hx)
  exact agreement.trans (ladder_scope_pointwise distinctNames b)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
