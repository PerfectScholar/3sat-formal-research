import ResidualChoiceFrontierMajorityValueSplit

/-! Full synchronization of decoded bits forces the decoder to preserve majority. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def bitVote (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

def Commutes (op : Operations) (v : Nat) (d : Value → Bool) : Prop :=
  ∀ x y z,d (op.apply v x y z) = bitVote (d x) (d y) (d z)

def PairImage (ts : Network) (u v : Nat) (x y : Value) : Prop :=
  ∃ a : Assignment,Holds ts a ∧ a u = x ∧ a v = y

theorem pair_image_closed {op : Operations} {ts : Network} (closed : ∀ t ∈ ts,TableClosedBy op t)
    {u v : Nat} {a b c x y z : Value}
    (first : PairImage ts u v a x) (mid : PairImage ts u v b y) (last : PairImage ts u v c z) :
    PairImage ts u v (op.apply u a b c) (op.apply v x y z) := by
  obtain ⟨i,hi,il,ir⟩ := first
  obtain ⟨j,hj,jl,jr⟩ := mid
  obtain ⟨k,hk,kl,kr⟩ := last
  exact ⟨combineBy op i j k,holds_closed_by closed i j k hi hj hk,
    by simp [combineBy,il,jl,kl],by simp [combineBy,ir,jr,kr]⟩

theorem majority_of_representatives (op : Operations) (v : Nat) (rep : Bool → Value)
    (a b c : Bool) :
    op.apply v (rep a) (rep b) (rep c) = rep (bitVote a b c) := by
  cases a <;> cases b <;> cases c <;> simp [bitVote,op.left,op.middle,op.right]

theorem sync_forces_commutation {op : Operations} {ts : Network} {u v : Nat} {d e : Value → Bool}
    (closed : ∀ t ∈ ts,TableClosedBy op t)
    (exactSync : ∀ x y,PairImage ts u v x y ↔ d x = e y)
    (rep : Bool → Value) (rightInverse : ∀ bit,e (rep bit) = bit) :
    Commutes op u d := by
  intro x y z
  have lift (s : Value) : PairImage ts u v s (rep (d s)) :=
    (exactSync _ _).mpr (rightInverse (d s)).symm
  have joined := pair_image_closed closed (lift x) (lift y) (lift z)
  have same := (exactSync _ _).mp joined
  rwa [majority_of_representatives,rightInverse] at same

theorem sync_forces_both {op : Operations} {ts : Network} {u v : Nat} {d e : Value → Bool}
    (closed : ∀ t ∈ ts,TableClosedBy op t)
    (exactSync : ∀ x y,PairImage ts u v x y ↔ d x = e y)
    (repD repE : Bool → Value) (sectionD : ∀ bit,d (repD bit) = bit)
    (sectionE : ∀ bit,e (repE bit) = bit) :
    Commutes op u d ∧ Commutes op v e := by
  refine ⟨sync_forces_commutation closed exactSync repE sectionE,
    sync_forces_commutation (v := u) closed ?_ repD sectionD⟩
  intro y x
  have swap : PairImage ts v u y x ↔ PairImage ts u v x y := by
    constructor <;> rintro ⟨a,valid,one,two⟩ <;> exact ⟨a,valid,two,one⟩
  exact swap.trans ((exactSync x y).trans eq_comm)

def Decoded (ts : Network) (d : Nat → Value → Bool) (ns : List Nat) (b : Nat → Bool) : Prop :=
  ∃ a : Assignment,Holds ts a ∧ ∀ v ∈ ns,d v (a v) = b v

theorem decoded_majority {op : Operations} {ts : Network} {d : Nat → Value → Bool} {ns : List Nat}
    (closed : ∀ t ∈ ts,TableClosedBy op t) (preserve : ∀ v ∈ ns,Commutes op v (d v))
    {a b c : Nat → Bool} (ha : Decoded ts d ns a) (hb : Decoded ts d ns b) (hc : Decoded ts d ns c) :
    Decoded ts d ns (fun v => bitVote (a v) (b v) (c v)) := by
  obtain ⟨x,hx,rx⟩ := ha
  obtain ⟨y,hy,ry⟩ := hb
  obtain ⟨z,hz,rz⟩ := hc
  refine ⟨combineBy op x y z,holds_closed_by closed x y z hx hy hz,fun v hv => ?_⟩
  change d v (op.apply v (x v) (y v) (z v)) = _
  rw [preserve v hv (x v) (y v) (z v),rx v hv,ry v hv,rz v hv]

theorem disjunction_no_commuting_representation {op : Operations} {ts : Network} {d : Nat → Value → Bool}
    {ns : List Nat} {x y z : Nat} (hx : x ∈ ns) (hy : y ∈ ns) (hz : z ∈ ns)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (closed : ∀ t ∈ ts,TableClosedBy op t) (compatible : ∀ v ∈ ns,Commutes op v (d v))
    (exactOn : ∀ b,Decoded ts d ns b ↔ ∃ v ∈ ns,b v = true) : False := by
  let one (k v : Nat) := v == k
  have allowed (k : Nat) (hk : k ∈ ns) : Decoded ts d ns (one k) :=
    (exactOn _).mpr ⟨k,hk,by simp [one]⟩
  have combined := decoded_majority closed compatible (allowed x hx) (allowed y hy) (allowed z hz)
  obtain ⟨v,_,impossible⟩ := (exactOn _).mp combined
  by_cases vx : v = x
  · subst v
    simp [one,bitVote,xy,xz] at impossible
  by_cases vy : v = y
  · subst v
    simp [one,bitVote,vx,yz] at impossible
  · simp [one,bitVote,vx,vy] at impossible

theorem disjunction_no_full_synchronization {op : Operations} {ts : Network}
    {d : Nat → Value → Bool} {ns : List Nat} {x y z : Nat} (hx : x ∈ ns) (hy : y ∈ ns) (hz : z ∈ ns)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (closed : ∀ t ∈ ts,TableClosedBy op t)
    (synchronizers : ∀ u ∈ ns,∃ link : Network,∃ v : Nat,∃ e : Value → Bool,
      (∀ t ∈ link,TableClosedBy op t) ∧ (∀ a b,PairImage link u v a b ↔ d u a = e b) ∧
        ∃ rep : Bool → Value,∀ bit,e (rep bit) = bit)
    (exactOn : ∀ b,Decoded ts d ns b ↔ ∃ v ∈ ns,b v = true) : False := by
  apply disjunction_no_commuting_representation hx hy hz xy xz yz closed _ exactOn
  intro u hu
  obtain ⟨link,v,e,safe,same,rep,repOK⟩ := synchronizers u hu
  exact sync_forces_commutation safe same rep repOK

theorem ladder_scope_pointwise {ns : List Nat} (distinctNames : ns.Nodup) (b : Nat → Bool) :
    Decoded (ladder ns) (fun _ => decode) ns b ↔ ∃ v ∈ ns,b v = true := by
  constructor
  · rintro ⟨a,valid,agrees⟩
    obtain ⟨v,hv,h⟩ := ladder_reads valid
    exact ⟨v,hv,(agrees v hv).symm.trans h⟩
  · intro yes
    obtain ⟨a,valid,agrees⟩ := ladder_lifts distinctNames b yes
    exact ⟨a,valid,fun v _ => congrFun agrees v⟩

theorem ladder_signed_pointwise {ns : List Nat} (distinctNames : ns.Nodup) (sign b : Nat → Bool) :
    Decoded (ladder ns) (fun v x => decode x == sign v) ns b ↔ ∃ v ∈ ns,b v = sign v := by
  have changeSigns (x s y : Bool) : (x == s) = y ↔ x = (y == s) := by
    cases x <;> cases s <;> cases y <;> decide
  have same :
      Decoded (ladder ns) (fun v x => decode x == sign v) ns b ↔
        Decoded (ladder ns) (fun _ => decode) ns (fun v => b v == sign v) := by
    constructor <;> rintro ⟨a,valid,agrees⟩
    · exact ⟨a,valid,fun v hv => (changeSigns ..).mp (agrees v hv)⟩
    · exact ⟨a,valid,fun v hv => (changeSigns ..).mpr (agrees v hv)⟩
  rw [same,ladder_scope_pointwise distinctNames]
  simp

theorem phase_rule_changes_decoded_majority (v : Nat) : ¬ Commutes phaseRule v decode := by
  intro h
  have fail : true = false := h before after escape
  exact (by decide : true ≠ false) fail

theorem phase_rule_no_full_same_bit {ts : Network} {u v : Nat}
    (closed : ∀ t ∈ ts,TableClosedBy phaseRule t)
    (exactSync : ∀ x y,PairImage ts u v x y ↔ decode x = decode y) : False := by
  apply phase_rule_changes_decoded_majority u
  exact sync_forces_commutation closed exactSync (fun b => if b then escape else before)
    (by intro b; cases b <;> rfl)

theorem shared_false_endpoints_unsat (v u w : Nat) :
    ¬ Sat (ladder [v,u] ++ ladder [w,v] ++ [falsePin v]) := by
  rintro ⟨a,valid⟩
  have leftUsed : leftEnd v ∈ ladder [v,u] ++ ladder [w,v] ++ [falsePin v] :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have atRight : rightEnd v ∈ ladder [w,v] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have rightUsed : rightEnd v ∈ ladder [v,u] ++ ladder [w,v] ++ [falsePin v] :=
    List.mem_append_left _ (List.mem_append_right _ atRight)
  have test : eval (falsePin v) a = true :=
    valid _ (List.mem_append_right _ List.mem_cons_self)
  have stays : a v ≠ escape := fun h => by
    have fail := (falsePin_exact v a).mp test
    rw [h,decode_escape] at fail
    exact (by decide : true ≠ false) fail
  have low := ((leftEnd_exact v a).mp (valid _ leftUsed)).resolve_right stays
  have high := ((rightEnd_exact v a).mp (valid _ rightUsed)).resolve_right stays
  have impossible : before = after := low.symm.trans high
  contradiction

theorem independent_clauses_share_decoded_model :
    ∃ b : Nat → Bool,b 0 = false ∧ Decoded (ladder [0,1]) (fun _ => decode) [0,1] b ∧
      Decoded (ladder [2,0]) (fun _ => decode) [2,0] b := by
  let b (v : Nat) := v != 0
  refine ⟨b,rfl,(ladder_scope_pointwise (by decide) b).mpr ?_,
    (ladder_scope_pointwise (by decide) b).mpr ?_⟩
  · exact ⟨1,by simp,rfl⟩
  · exact ⟨2,by simp,rfl⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
