import ResidualChoiceFrontierMajorityWideNative

/-! Two representations of false let a majority-closed path encode disjunction. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

open SemanticScope (overwrite)

def before : Value := none
def after : Value := some false
def escape : Value := some true

def decode (x : Value) : Bool := x == escape

@[simp] theorem decode_before : decode before = false := rfl
@[simp] theorem decode_after : decode after = false := rfl
@[simp] theorem decode_escape : decode escape = true := rfl

theorem decode_true (x : Value) : decode x = true ↔ x = escape := by
  simp [decode]

def leftEnd (u : Nat) : Table := ([u],[[before],[escape]])
def rightEnd (u : Nat) : Table := ([u],[[after],[escape]])
def falsePin (u : Nat) : Table := ([u],[[before],[after]])

theorem leftEnd_exact (u : Nat) (a : Assignment) :
    eval (leftEnd u) a = true ↔ a u = before ∨ a u = escape := by
  rcases h : a u with _ | (_ | _) <;> simp [h,leftEnd,eval,before,escape]

theorem rightEnd_exact (u : Nat) (a : Assignment) :
    eval (rightEnd u) a = true ↔ a u = after ∨ a u = escape := by
  rcases h : a u with _ | (_ | _) <;> simp [h,rightEnd,eval,after,escape]

theorem falsePin_exact (u : Nat) (a : Assignment) :
    eval (falsePin u) a = true ↔ decode (a u) = false := by
  rcases h : a u with _ | (_ | _) <;> simp [h,falsePin,eval,decode,before,after,escape]

def allowed (p : Ties.Point) : Bool := p.1 == escape || p.2 == escape || p.1 == p.2
def wireRows : List Ties.Point := Ties.grid.filter allowed
def wire (u v : Nat) : Table := ([u,v],wireRows.map Ties.word)

theorem wire_exact (u v : Nat) (a : Assignment) :
    eval (wire u v) a = true ↔ a u = escape ∨ a v = escape ∨ a u = a v := by
  have grid (p : Ties.Point) : p ∈ Ties.grid := by
    rcases p with ⟨(_ | (_ | _)),(_ | (_ | _))⟩ <;> decide
  rw [wire,Ties.pair_eval]
  simp [wireRows,grid,allowed,or_assoc]

def phaseRule : Operations := Ties.rule fun _ => escape

theorem wire_closed (u v : Nat) : TableClosedBy phaseRule (wire u v) := by
  have finite : Ties.checked (Ties.pointVote (escape,escape)) wireRows = true := by decide +kernel
  have eq (a : Assignment) : eval (wire u v) a = true ↔ (a u,a v) ∈ wireRows :=
    Ties.pair_eval u v wireRows a
  intro a b c ha hb hc
  exact (eq _).mpr ((Ties.checked_iff ..).mp finite _ ((eq a).mp ha)
    _ ((eq b).mp hb) _ ((eq c).mp hc))

private theorem unary_closed {op : Operations} {t : Table} {v : Nat} (single : t.1 = [v]) :
    TableClosedBy op t :=
  Ties.mono_scope_closed v (by simp [single])
    (fun a b c => Ordered.majority_conservative op v (a v,b v,c v))

def chain (u : Nat) : List Nat → Network
  | [] => [rightEnd u]
  | v::rest => wire u v :: chain v rest

def ladder : List Nat → Network
  | [] => [([],[])]
  | u::rest => leftEnd u :: chain u rest

theorem chain_zip (u : Nat) (rest : List Nat) :
    chain u rest = (((u::rest).zip rest).map fun p => wire p.1 p.2) ++
      [rightEnd ((u::rest).getLastD 0)] := by
  induction rest generalizing u with
  | nil => rfl
  | cons v rest ih =>
    rw [chain,ih v]
    simp only [List.zip_cons_cons,List.map_cons,List.cons_append,List.getLastD_cons]

theorem ladder_count (u : Nat) (rest : List Nat) : (ladder (u::rest)).length = (u::rest).length+1 := by
  have size (v : Nat) (tail : List Nat) : (chain v tail).length = tail.length+1 := by
    induction tail generalizing v with
    | nil => rfl
    | cons y tail ih => simp [chain,ih]
  simp [ladder,size]

theorem chain_scope {u : Nat} {rest : List Nat} {t : Table} (used : t ∈ chain u rest) : t.1 ⊆ u::rest := by
  induction rest generalizing u with
  | nil =>
    have eq := List.mem_singleton.mp used
    rw [eq]
    exact fun _ h => h
  | cons v rest ih =>
    rcases List.mem_cons.mp used with rfl | fromTail
    · intro x hx
      simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at hx
      exact List.mem_cons.mpr (hx.imp_right fun same => List.mem_cons.mpr (.inl same))
    · exact fun x hx => List.mem_cons_of_mem _ (ih fromTail hx)

theorem ladder_rank (ns : List Nat) : ∀ t ∈ ladder ns,t.1.length ≤ 2 := by
  have sub (u : Nat) (rest : List Nat) : ∀ t ∈ chain u rest,t.1.length ≤ 2 := by
    induction rest generalizing u with
    | nil =>
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact show 1 ≤ 2 by decide
    | cons v rest ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | incl
      · exact le_rfl
      · exact ih v t incl
  cases ns with
  | nil =>
    intro t ht
    rw [List.mem_singleton.mp ht]
    decide
  | cons u rest =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | incl
    · exact show 1 ≤ 2 by decide
    · exact sub u rest t incl

theorem ladder_closed (ns : List Nat) : ∀ t ∈ ladder ns,TableClosedBy phaseRule t := by
  have suffix (u : Nat) (rest : List Nat) : ∀ t ∈ chain u rest,TableClosedBy phaseRule t := by
    induction rest generalizing u with
    | nil =>
      intro t ht
      rw [List.mem_singleton.mp ht]
      exact unary_closed (v := u) rfl
    | cons v rest ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | incl
      · exact wire_closed u v
      · exact ih v t incl
  cases ns with
  | nil =>
    intro t ht
    rw [List.mem_singleton.mp ht]
    intro a b c ha
    contradiction
  | cons u rest =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | incl
    · exact unary_closed (v := u) rfl
    · exact suffix u rest t incl

private theorem all_after {u : Nat} {rest : List Nat} {a : Assignment}
    (good : ∀ v ∈ u::rest,a v = after ∨ a v = escape) : Holds (chain u rest) a := by
  induction rest generalizing u with
  | nil =>
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact (rightEnd_exact u a).mpr (good u List.mem_cons_self)
  | cons v rest ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | incl
    · obtain hu | hu := good u List.mem_cons_self
      · obtain hv | hv := good v (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact (wire_exact u v a).mpr (.inr (.inr (hu.trans hv.symm)))
        · exact (wire_exact u v a).mpr (.inr (.inl hv))
      · exact (wire_exact u v a).mpr (.inl hu)
    · exact ih (fun q hq => good q (List.mem_cons_of_mem _ hq)) t incl

theorem ladder_nonempty_sat (u : Nat) (rest : List Nat) : Sat (ladder (u::rest)) := by
  refine ⟨fun _ => escape,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | tail
  · exact (leftEnd_exact u _).mpr (.inr rfl)
  · exact all_after (fun _ _ => .inr rfl) t tail

private theorem no_escape_forces_after {u : Nat} {rest : List Nat} {a : Assignment}
    (good : Holds (chain u rest) a) (off : ∀ v ∈ u::rest,a v ≠ escape) : a u = after := by
  induction rest generalizing u with
  | nil => exact ((rightEnd_exact u a).mp (good _ List.mem_cons_self)).resolve_right (off u List.mem_cons_self)
  | cons v rest ih =>
    have notU := off u List.mem_cons_self
    have notV := off v (List.mem_cons_of_mem _ List.mem_cons_self)
    have same := (((wire_exact u v a).mp (good _ List.mem_cons_self)).resolve_left notU).resolve_left notV
    exact same.trans (ih (fun t ht => good t (List.mem_cons_of_mem _ ht))
      (fun q hq => off q (List.mem_cons_of_mem _ hq)))

theorem ladder_reads {ns : List Nat} {a : Assignment} (valid : Holds (ladder ns) a) :
    ∃ v ∈ ns,decode (a v) = true := by
  classical
  cases ns with
  | nil =>
    have no := valid ([],[]) List.mem_cons_self
    contradiction
  | cons u rest =>
    by_contra none
    have off (v : Nat) (hv : v ∈ u::rest) : a v ≠ escape :=
      fun h => none ⟨v,hv,(decode_true _).mpr h⟩
    have start := ((leftEnd_exact u a).mp (valid _ List.mem_cons_self)).resolve_right (off u List.mem_cons_self)
    have finish := no_escape_forces_after (fun t ht => valid t (List.mem_cons_of_mem _ ht)) off
    have impossible : before = after := start.symm.trans finish
    contradiction

theorem ladder_lifts {ns : List Nat} (distinctNames : ns.Nodup) (b : Nat → Bool)
    (yes : ∃ v ∈ ns,b v = true) :
    ∃ a : Assignment,Holds (ladder ns) a ∧ (fun v => decode (a v)) = b := by
  induction ns with
  | nil => simp at yes
  | cons u rest ih =>
    have ⟨fresh,others⟩ := List.nodup_cons.mp distinctNames
    cases head : b u with
    | true =>
      let a (v : Nat) : Value := if b v then escape else after
      have phases (v : Nat) : a v = after ∨ a v = escape := by
        cases h : b v <;> simp [a,h]
      refine ⟨a,?_,funext (fun v => by cases h : b v <;> simp [a,h])⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | fromTail
      · exact (leftEnd_exact u a).mpr (.inr (by simp [a,head]))
      · exact all_after (fun v _ => phases v) t fromTail
    | false =>
      have inTail : ∃ v ∈ rest,b v = true := by
        obtain ⟨v,hv,hb⟩ := yes
        rcases List.mem_cons.mp hv with rfl | later
        · rw [head] at hb
          contradiction
        · exact ⟨v,later,hb⟩
      cases rest with
      | nil => simp at inTail
      | cons v rest =>
        obtain ⟨a,valid,reads⟩ := ih others inTail
        let lifted := overwrite a u before
        have noTouch (w : Nat) (hw : w ∈ v::rest) : lifted w = a w := by
          have different : w ≠ u := fun same => fresh (same ▸ hw)
          simp [lifted,overwrite,different]
        have remains : Holds (chain v rest) lifted := by
          intro t ht
          exact (eval_congr (fun w hw => noTouch w (chain_scope ht hw))).trans
            (valid t (List.mem_cons_of_mem _ ht))
        refine ⟨lifted,?_,?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | later
          · exact (leftEnd_exact u lifted).mpr (.inl (by simp [lifted,overwrite]))
          · rcases List.mem_cons.mp later with rfl | tail
            · have start := (leftEnd_exact v a).mp (valid _ List.mem_cons_self)
              apply (wire_exact u v lifted).mpr
              rw [noTouch v List.mem_cons_self,show lifted u = before by simp [lifted,overwrite]]
              exact start.elim (fun h => .inr (.inr h.symm)) (fun h => .inr (.inl h))
            · exact remains t tail
        · funext w
          by_cases same : w = u
          · simp [lifted,overwrite,same,head]
          · simpa [lifted,overwrite,same] using congrFun reads w

theorem ladder_pointwise {ns : List Nat} (distinctNames : ns.Nodup) (b : Nat → Bool) :
    (∃ a : Assignment,Holds (ladder ns) a ∧ (fun v => decode (a v)) = b) ↔
      ∃ v ∈ ns,b v = true := by
  constructor
  · rintro ⟨a,valid,reads⟩
    obtain ⟨v,hv,h⟩ := ladder_reads valid
    exact ⟨v,hv,(congrFun reads v).symm.trans h⟩
  · exact ladder_lifts distinctNames b

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
