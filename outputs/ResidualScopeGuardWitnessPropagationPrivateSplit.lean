import ResidualScopeGuardWitnessPropagationPairDenials

/-! A one-bit private split of each original clause, with no dependency between hidden bits. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit

open Cslib.Logic.PL Cslib.Complexity
open Envelope (Good head liveRules)

set_option maxHeartbeats 800000

def visible (v : Nat) : Nat := 2*v
def wire (i : Nat) : Nat := 2*i+1

def front (r : Clause Nat) : Clause Nat := Clause.relabel visible (r.take 2)
def back (r : Clause Nat) : Clause Nat := Clause.relabel visible (r.drop 2)

def fact (r : Clause Nat) (i : Nat) : Record := (front r,[(wire i,true)])
def denial (r : Clause Nat) (i : Nat) : Record := (back r,[(wire i,false)])

def board (f : CNF Nat) : Board := f.zipIdx.flatMap fun (r,i) => [fact r i,denial r i]
def scope (f : CNF Nat) : List Nat := f.zipIdx.map fun p => wire p.2

def emit (r : Record) : Clause Nat := r.1 ++ r.2.map Std.Sat.Literal.negate
def encode (f : CNF Nat) : Obligations.Input := ((board f).map emit,scope f)

private theorem wire_injective : Function.Injective wire := by
  intro x y eq
  unfold wire at eq
  omega

theorem board_mem {f : CNF Nat} {d : Record} : d ∈ board f ↔
    ∃ r i, (r,i) ∈ f.zipIdx ∧ (d = fact r i ∨ d = denial r i) := by
  simp only [board,List.mem_flatMap]
  constructor
  · rintro ⟨⟨r,i⟩,used,h⟩
    exact ⟨r,i,used,by simpa [eq_comm] using h⟩
  · rintro ⟨r,i,used,rfl | rfl⟩ <;> exact ⟨(r,i),used,by simp⟩

private theorem wire_mem {f : CNF Nat} {r : Clause Nat} {i : Nat} (seen : (r,i) ∈ f.zipIdx) :
    wire i ∈ scope f := List.mem_map_of_mem seen

private theorem outside (f : CNF Nat) (v : Nat) : visible v ∉ scope f := by
  intro used
  obtain ⟨⟨_,i⟩,_,eq⟩ := List.mem_map.mp used
  change 2*i+1 = 2*v at eq
  omega

private theorem relabel_outside (f : CNF Nat) (r : Clause Nat) : ∀ l ∈ r.relabel visible, l.1 ∉ scope f := by
  intro l hl
  obtain ⟨⟨v,s⟩,_,rfl⟩ := List.mem_map.mp hl
  exact outside f v

private theorem part_emit (hs : List Nat) (d : Record) (outer : ∀ l ∈ d.1, l.1 ∉ hs)
    (inner : ∀ l ∈ d.2, l.1 ∈ hs) : part hs (emit d) = d := by
  obtain ⟨ext,int⟩ := d
  have o : ext.filter (fun l : Literal Nat => !hs.contains l.1) = ext :=
    List.filter_eq_self.mpr fun l hl => by simp [outer l hl]
  have n : ext.filter (fun l : Literal Nat => hs.contains l.1) = [] :=
    List.filter_eq_nil_iff.mpr fun l hl => by simp [outer l hl]
  have i : (int.map Std.Sat.Literal.negate).filter (fun l : Literal Nat => hs.contains l.1) =
      int.map Std.Sat.Literal.negate := by
    apply List.filter_eq_self.mpr
    intro l hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    exact List.contains_iff_mem.mpr (inner q hq)
  have z : (int.map Std.Sat.Literal.negate).filter (fun l : Literal Nat => !hs.contains l.1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro l hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    have yes : q.negate.1 ∈ hs := inner q hq
    simp [yes]
  have twice : int.map ((fun l : Literal Nat => (l.1,!l.2)) ∘ Std.Sat.Literal.negate) = int := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id int)
    intro q _
    rcases q with ⟨v,s⟩
    cases s <;> rfl
  simp only [emit,part,List.filter_append,o,n,i,z,List.append_nil,List.nil_append,List.map_map,twice]

private theorem part_encode {f : CNF Nat} {d : Record} (used : d ∈ board f) :
    part (scope f) (emit d) = d := by
  obtain ⟨r,i,seen,rfl | rfl⟩ := board_mem.mp used
  · exact part_emit _ _ (relabel_outside f (r.take 2)) (fun _ h => by simpa only [List.mem_singleton.mp h] using wire_mem seen)
  · exact part_emit _ _ (relabel_outside f (r.drop 2)) (fun _ h => by simpa only [List.mem_singleton.mp h] using wire_mem seen)

theorem board_good (f : CNF Nat) : Good (board f) := by
  intro d used
  obtain ⟨r,i,_,rfl | rfl⟩ := board_mem.mp used <;> simp [fact,denial,Clause.IsHorn]

theorem compile_encode (f : CNF Nat) : compile (encode f) = some (board f) := by
  have check : ∀ q ∈ (encode f).1, localOK (encode f).2 q = true := by
    intro q h
    obtain ⟨d,used,rfl⟩ := List.mem_map.mp h
    exact localOK_iff.mpr ((part_encode used).symm ▸ board_good f d used)
  rw [compile_of_local check]
  congr 1
  rw [show (encode f).1 = (board f).map emit by rfl,List.map_map]
  exact (List.map_congr_left fun _ used => part_encode used).trans (List.map_id _)

theorem encode_size (f : CNF Nat) : (encode f).1.length = 2*f.length ∧ (encode f).2.length = f.length := by
  have count (xs : List (Clause Nat × Nat)) :
      (xs.flatMap fun (r,i) => [fact r i,denial r i]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      cases p
      simp [ih,Nat.mul_succ]
  constructor
  · change ((board f).map emit).length = _
    rw [List.length_map,board,count,List.length_zipIdx]
  · simp [encode,scope]

theorem board_shape {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ d ∈ board f, d.1.length ≤ 2 ∧ d.2.length = 1 := by
  intro d used
  obtain ⟨r,i,seen,rfl | rfl⟩ := board_mem.mp used
  · simp [fact,front]
  · have cap := width r (List.fst_mem_of_mem_zipIdx seen)
    simp [denial,back]
    omega

theorem encode_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ c ∈ (encode f).1, c.length ≤ 3 := by
  intro c used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
  obtain ⟨out,ins⟩ := board_shape width d hd
  simp [emit,ins]
  omega

theorem denials_mem {f : CNF Nat} {d : Record} : d ∈ Signals.denials (board f) ↔
    ∃ r i, (r,i) ∈ f.zipIdx ∧ d = denial r i := by
  rw [Signals.denials,List.mem_filter,board_mem]
  constructor
  · rintro ⟨⟨r,i,seen,rfl | rfl⟩,quiet⟩
    · simp [fact,head] at quiet
    · exact ⟨r,i,seen,rfl⟩
  · rintro ⟨r,i,seen,rfl⟩
    exact ⟨⟨r,i,seen,.inr rfl⟩,by simp [denial,head]⟩

private theorem live_mem {f : CNF Nat} {a : Nat → Bool} {c : Clause Nat} : c ∈ liveRules (board f) a ↔
    ∃ r i, (r,i) ∈ f.zipIdx ∧ (front r).eval a = false ∧ c = [(wire i,true)] := by
  rw [liveRules,List.mem_map]
  constructor
  · rintro ⟨d,used,rfl⟩
    obtain ⟨hd,needed⟩ := List.mem_filter.mp used
    obtain ⟨r,i,seen,rfl | rfl⟩ := board_mem.mp hd
    · exact ⟨r,i,seen,by simpa [fact,head] using needed,rfl⟩
    · simp [denial,head] at needed
  · rintro ⟨r,i,seen,failed,rfl⟩
    exact ⟨fact r i,List.mem_filter.mpr ⟨board_mem.mpr ⟨r,i,seen,.inl rfl⟩,by simp [fact,head,failed]⟩,rfl⟩

private theorem assignment_wire {f : CNF Nat} {r : Clause Nat} {i : Nat} (seen : (r,i) ∈ f.zipIdx) (a : Nat → Bool) :
    HornSAT.assignment (liveRules (board f) a) (wire i) = !(front r).eval a := by
  have horn : (liveRules (board f) a).IsHorn := by
    intro c hc
    obtain ⟨r,j,_,_,rfl⟩ := live_mem.mp hc
    simp [Clause.IsHorn]
  let forced (v : Nat) : Bool := decide ([(v,true)] ∈ liveRules (board f) a)
  have witness : (liveRules (board f) a).eval forced = true := (CNF.eval_eq_true_iff ..).mpr (by
    intro c hc
    obtain ⟨_,j,_,_,rfl⟩ := live_mem.mp hc
    simpa [Clause.eval_cons,Clause.eval_nil,forced] using hc)
  cases h : (front r).eval a with
  | false =>
    have atWire : [(wire i,true)] ∈ liveRules (board f) a := live_mem.mpr ⟨r,i,seen,h,rfl⟩
    have model := HornSAT.eval_assignment_of_satisfiable horn ⟨forced,witness⟩
    simpa [Clause.eval_cons,Clause.eval_nil,h] using (CNF.eval_eq_true_iff ..).mp model _ atWire
  | true =>
    have off : [(wire i,true)] ∉ liveRules (board f) a := by
      intro active
      obtain ⟨s,j,other,failed,same⟩ := live_mem.mp active
      have index : i = j := wire_injective (by simpa using congrArg (fun c : Clause Nat => (c.getD 0 (0,false)).1) same)
      subst j
      have row : s = r := Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp other).symm.trans (List.mem_zipIdx_iff_getElem?.mp seen))
      simp [row,h] at failed
    have smaller := HornSAT.assignment_le_of_eval horn witness (wire i)
    have bound : HornSAT.assignment (liveRules (board f) a) (wire i) ≤ false := by
      simpa [forced,off] using smaller
    exact le_antisymm bound (Bool.false_le _)

private theorem split_eval (r : Clause Nat) (a : Nat → Bool) :
    ((front r).eval a || (back r).eval a) = (r.relabel visible).eval a := by
  rw [front,back,Clause.eval_relabel,Clause.eval_relabel,Clause.eval_relabel]
  have combined := congrArg (Clause.eval (a ∘ visible)) (List.take_append_drop 2 r)
  simpa only [Clause.eval,List.any_append] using combined

theorem status_exact {f : CNF Nat} {r : Clause Nat} {i : Nat} (seen : (r,i) ∈ f.zipIdx) (a : Nat → Bool) :
    PairDenials.status (board f) a (denial r i) = (r.relabel visible).eval a := by
  have bit := assignment_wire seen a
  rw [← split_eval r a]
  cases x : (front r).eval a <;> cases y : (back r).eval a <;>
    simp [PairDenials.status,denial,Clause.eval_cons,Clause.eval_nil,bit,x,y]

theorem board_exact (f : CNF Nat) (a : Nat → Bool) : eval (board f) a = (f.relabel visible).eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [Envelope.live_exact (board_good f),Envelope.demands_exact,CNF.eval_relabel,CNF.eval_eq_true_iff]
  constructor
  · intro all r used
    obtain ⟨i,seen⟩ : ∃ i, (r,i) ∈ f.zipIdx := by
      obtain ⟨j,listed⟩ := List.mem_iff_getElem?.mp used
      exact ⟨j,List.mem_zipIdx_iff_getElem?.mpr listed⟩
    rw [← Clause.eval_relabel,← status_exact seen a,PairDenials.status]
    cases h : (denial r i).2.eval (HornSAT.assignment (liveRules (board f) a))
    · exact Bool.or_eq_true_iff.mpr (.inl (all _ (board_mem.mpr ⟨r,i,seen,.inr rfl⟩) rfl h))
    · exact Bool.or_eq_true_iff.mpr (.inr rfl)
  · intro all d used quiet off
    obtain ⟨r,i,seen,rfl | rfl⟩ := board_mem.mp used
    · simp [fact,head] at quiet
    · have yes := all r (List.fst_mem_of_mem_zipIdx seen)
      rw [← Clause.eval_relabel,← status_exact seen a,PairDenials.status,off] at yes
      simpa using yes

theorem encode_sat (f : CNF Nat) : (encode f).1.Satisfiable ↔ f.Satisfiable := by
  have source : (encode f).1.Satisfiable ↔ ∃ a : Nat → Bool, eval (board f) a = true := by
    constructor
    · rintro ⟨a,model⟩
      exact ⟨a,(projection_exact (compile_encode f) a).mpr ⟨a,fun _ _ => rfl,model⟩⟩
    · rintro ⟨a,h⟩
      obtain ⟨b,_,model⟩ := (projection_exact (compile_encode f) a).mp h
      exact ⟨b,model⟩
  rw [source]
  simp only [board_exact]
  change (f.relabel visible).Satisfiable ↔ f.Satisfiable
  exact CNF.satisfiable_relabel (by intro v w eq; unfold visible at eq; omega) f

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit
