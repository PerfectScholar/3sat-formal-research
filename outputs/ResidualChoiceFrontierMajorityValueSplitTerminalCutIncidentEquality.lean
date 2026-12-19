import ResidualChoiceFrontierMajorityValueSplitTerminalCutWiresNative
import ResidualScopeGuardImplicationTableNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Form Triple Source rowHolds complement_source)
open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope

def clause (p : Nat) (r : Triple) : Clause Nat :=
  if r.1 = p then [(r.2.1,false),(r.2.2,false)]
  else if r.2.1 = p then [(r.1,false),(r.2.2,true)]
  else [(r.1,false),(r.2.1,true)]

theorem clause_width (p : Nat) (r : Triple) : (clause p r).length = 2 := by
  by_cases h : r.1 = p <;> by_cases k : r.2.1 = p <;> simp [clause,h,k]

theorem clause_exact {p : Nat} {r : Triple} {a : Nat → Bool}
    (incident : Pivot.mentions r p = true) (pin : a p = false) :
    (clause p r).eval a = true ↔ rowHolds r a := by
  have place := (Pivot.mentions_exact r p).mp incident
  by_cases first : r.1 = p
  · cases y : a r.2.1 <;> cases z : a r.2.2 <;>
      simp [clause,first,rowHolds,pin,y,z,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  by_cases second : r.2.1 = p
  · cases x : a r.1 <;> cases y : a r.2.2 <;>
      simp [clause,first,second,rowHolds,pin,x,y,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  have last := (place.resolve_left first).resolve_left second
  cases x : a r.1 <;> cases y : a r.2.1 <;>
    simp [clause,first,second,last,rowHolds,pin,x,y,Clause.eval_cons,Clause.eval_nil,Literal.eval]

def encode (p : Nat) (rows : Form) : CNF Nat := [(p,false)] :: rows.map (clause p)

theorem encode_narrow (p : Nat) (rows : Form) : ∀ c ∈ encode p rows,c.length ≤ 2 := by
  intro c used
  rcases List.mem_cons.mp used with rfl | found
  · simp
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp found
  rw [clause_width]

theorem encode_exact (f : Form) (p : Nat) (a : Nat → Bool) :
    (encode p (Pivot.incident f p)).eval a = true ↔ a p = false ∧ Source (Pivot.incident f p) a := by
  simp only [encode,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,Clause.eval_nil,Bool.or_false,
    Literal.eval,beq_iff_eq,CNF.eval_eq_true_iff,List.forall_mem_map]
  exact and_congr_right fun pin => forall_congr' fun r => forall_congr' fun hr =>
    clause_exact (List.mem_filter.mp hr).2 pin

def table (p : Nat) (rows : Form) : GuardImplicationTable.Rows :=
  GuardImplicationTable.collect (GuardImplicationTable.graph (encode p rows))

def forces (t : GuardImplicationTable.Rows) (x : Nat) : Bool := GuardImplicationTable.path t (x,true) (x,false)

def recognizes (f : Form) (p x : Nat) : Bool := forces (table p (Pivot.incident f p)) x

theorem recognizes_fixed (f : Form) (p x : Nat) :
    recognizes f p x = true ↔ ∀ a, Source (Pivot.incident f p) a → a p = false → a x = false := by
  let c := encode p (Pivot.incident f p)
  have width := encode_narrow p (Pivot.incident f p)
  have live : c.Satisfiable := ⟨fun _ => false,(encode_exact ..).mpr ⟨rfl,fun _ _ => .inl rfl⟩⟩
  have safe : GuardImplicationTable.conflict c (GuardImplicationTable.collect (GuardImplicationTable.graph c)) = false :=
    Bool.eq_false_iff.mpr (fun dead => (GuardImplicationTable.conflict_exact width).mp dead live)
  have equivalent : GuardImplicationTable.precedes (GuardImplicationTable.build c) (x,true) (x,false) = recognizes f p x := by
    unfold GuardImplicationTable.precedes GuardImplicationTable.build recognizes table forces
    change (GuardImplicationTable.conflict c (GuardImplicationTable.collect (GuardImplicationTable.graph c)) || _ || _ || _) = _
    simp [safe,Std.Sat.Literal.negate]
    rfl
  rw [← equivalent,GuardImplicationTable.precedes_exact width]
  constructor
  · intro h a source pin
    have valid : c.eval a = true := (encode_exact ..).mpr ⟨pin,source⟩
    by_cases xBit : a x = true
    · have impossible := h a valid (by simp [Literal.eval,xBit])
      simp [Literal.eval,xBit] at impossible
    · exact Bool.eq_false_iff.mpr xBit
  · intro h a valid _
    obtain ⟨pin,source⟩ := (encode_exact f p a).mp valid
    simp [Literal.eval,h a source pin]

theorem recognizes_exact (f : Form) (p x : Nat) :
    recognizes f p x = true ↔ ∀ a, Source (Pivot.incident f p) a → a p = a x := by
  rw [recognizes_fixed]
  constructor
  · intro fixed a model
    cases pin : a p with
    | false => exact (fixed a model pin).symm
    | true =>
      have other := fixed (fun v => !a v) (complement_source model) (by simp [pin])
      simpa using other.symm
  · intro equal a model pin
    exact (equal a model).symm.trans pin

def targets (f : Form) (p : Nat) : List Nat := (Pivot.names (Pivot.incident f p)).dedup

def search (p : Nat) (names : List Nat) (paths : GuardImplicationTable.Rows) : Option Nat :=
  names.find? fun x => p != x && forces paths x

def candidate (f : Form) (p : Nat) : Option (Nat × Nat) :=
  let rows := Pivot.incident f p
  (search p (Pivot.names rows).dedup (table p rows)).map fun x => (p,x)

def first (f : Form) : Option (Nat × Nat) := (Pivot.names f).dedup.findSome? (candidate f)

theorem candidate_none (f : Form) (p : Nat) :
    candidate f p = none ↔ ∀ x ∈ targets f p,p ≠ x → recognizes f p x = false := by
  unfold candidate
  rw [Option.map_eq_none_iff,search,List.find?_eq_none]
  constructor
  · intro no x hx apart
    exact Bool.eq_false_iff.mpr (fun yes => no x hx (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr apart,yes⟩))
  · intro no x hx yes
    obtain ⟨apart,hit⟩ := Bool.and_eq_true_iff.mp yes
    exact (Bool.eq_false_iff.mp (no x hx (bne_iff_ne.mp apart))) hit

theorem first_none (f : Form) :
    first f = none ↔ ∀ p ∈ Pivot.names f,∀ x ∈ targets f p,p ≠ x → recognizes f p x = false := by
  simp only [first,List.findSome?_eq_none_iff,List.mem_dedup,candidate_none]

theorem first_hit {f : Form} {p x : Nat} (result : first f = some (p,x)) :
    p ∈ Pivot.names f ∧ x ∈ targets f p ∧ p ≠ x ∧ recognizes f p x = true := by
  obtain ⟨v,used,found⟩ := List.exists_of_findSome?_eq_some result
  change ((targets f v).find? (fun u => v != u && recognizes f v u)).map (fun u => (v,u)) = some (p,x) at found
  cases hs : (targets f v).find? (fun u => v != u && recognizes f v u) with
  | none => simp [hs] at found
  | some u =>
    have eq : (v,u) = (p,x) := by simpa [hs] using found
    cases eq
    have yes := List.find?_some hs
    simp only [Bool.and_eq_true,bne_iff_ne] at yes
    exact ⟨List.mem_dedup.mp used,List.mem_of_find?_eq_some hs,yes⟩

theorem target_in_row {f : Form} {p x : Nat} (found : x ∈ targets f p) :
    ∃ r ∈ f,p ∈ Pivot.rowNames r ∧ x ∈ Pivot.rowNames r := by
  obtain ⟨r,used,seen⟩ := List.mem_flatMap.mp (List.mem_dedup.mp found)
  obtain ⟨original,h⟩ := List.mem_filter.mp used
  refine ⟨r,original,?_,seen⟩
  simpa only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false,eq_comm (a := p)]
    using (Pivot.mentions_exact ..).mp h

theorem recognizes_source {f : Form} {p x : Nat} {a : Nat → Bool} (hit : recognizes f p x = true)
    (model : Source f a) : a p = a x :=
  (recognizes_exact ..).mp hit a (fun r hr => model r (List.mem_filter.mp hr).1)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
