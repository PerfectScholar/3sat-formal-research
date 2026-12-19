import ResidualConditionalHornFeedbackDecision

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored

open Cslib.Logic.PL

set_option maxRecDepth 19500
set_option maxHeartbeats 3950000

def external (v : Nat) : Nat := 2*v

def extLit (l : Lit) : Lit := (external l.1,l.2)

def path (r : Row) : Row :=
  r.filter Prod.snd ++ (r.filter (fun l => !l.2)).reverse

theorem path_perm (r : Row) : (path r).Perm r :=
  ((List.reverse_perm _).append_left _).trans (List.filter_append_perm Prod.snd r)

theorem path_eval (r : Row) (a : Nat → Bool) : (path r).eval a = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff,(path_perm r).mem_iff]

/-- In the reversed path, a proper suffix represents a shared prefix of a denial. -/
def keys (r : Row) : List Row := (List.range (r.length-2)).map (fun i => r.drop (i+1))

theorem mem_keys {r k : Row} :
    k ∈ keys r ↔ k <:+ r ∧ 2 ≤ k.length ∧ k.length < r.length := by
  constructor
  · intro found
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp found
    have small := List.mem_range.mp hi
    refine ⟨List.drop_suffix ..,?_⟩
    simp only [List.length_drop]
    omega
  · rintro ⟨suffix,large,proper⟩
    have shape := List.suffix_iff_eq_drop.mp suffix
    refine List.mem_map.mpr ⟨r.length-k.length-1,List.mem_range.mpr (by omega),?_⟩
    rw [show r.length-k.length-1+1 = r.length-k.length by omega]
    exact shape.symm

def wideKeys (r : Row) : List Row := if 3 < r.length then keys (path r) else []

def table (f : Rows) : List Row := (f.flatMap wideKeys).dedup

theorem table_entries {f : Rows} {k : Row} :
    k ∈ table f ↔ ∃ r ∈ f,3 < r.length ∧ k ∈ keys (path r) := by
  simp [table,wideKeys,List.mem_flatMap]

theorem table_count (f : Rows) :
    (table f).length ≤ (f.map (fun r => if 3 < r.length then r.length-2 else 0)).sum := by
  have count (r : Row) : (wideKeys r).length = if 3 < r.length then r.length-2 else 0 := by
    simp only [wideKeys]
    split
    · simp [keys,(path_perm r).length_eq]
    · rfl
  exact (List.dedup_sublist _).length_le.trans (by simp [List.length_flatMap,count])

theorem table_shares {r s : Row} (longR : 3 < r.length) (longS : 3 < s.length)
    (same : (path r).tail = (path s).tail) : table [r,s] = table [r] := by
  have paths : keys (path r) = keys (path s) := by
    cases hr : path r with
    | nil => have := (path_perm r).length_eq; simp [hr] at this; omega
    | cons a t =>
      cases hs : path s with
      | nil => have := (path_perm s).length_eq; simp [hs] at this; omega
      | cons b q =>
        simp [hr,hs] at same
        simp [keys,same]
  simp only [table,List.flatMap_cons,List.flatMap_nil,List.append_nil,wideKeys,ite_eq_left longR,
    ite_eq_left longS,← paths,List.dedup_append]
  exact List.Subset.union_eq_right (fun _ seen => List.mem_dedup.mpr seen)

private theorem key_tail {f : Rows} {q : Row} (used : q ∈ table f) (long : 2 < q.length) :
    q.tail ∈ table f := by
  obtain ⟨r,hr,wide,key⟩ := table_entries.mp used
  obtain ⟨suffix,_,short⟩ := mem_keys.mp key
  apply table_entries.mpr
  refine ⟨r,hr,wide,mem_keys.mpr ⟨(List.tail_suffix _).trans suffix,?_⟩⟩
  simp only [List.length_tail]
  omega

private theorem key_root {f : Rows} {r : Row} (used : r ∈ f) (wide : 3 < r.length) :
    (path r).tail ∈ table f := by
  apply table_entries.mpr
  have len := (path_perm r).length_eq
  refine ⟨r,used,wide,mem_keys.mpr ⟨List.tail_suffix _,?_⟩⟩
  simp only [List.length_tail]
  omega

def gate (t : List Row) (q : Row) : Nat := 2*t.idxOf q+1

def rule (t : List Row) (q : Row) : Row :=
  if q.length ≤ 2 then q.relabel external ++ [(gate t q,true)]
  else [extLit (q.headD (0,false)),(gate t q.tail,false),(gate t q,true)]

def top (t : List Row) (r : Row) : Row :=
  if 3 < r.length then [extLit ((path r).headD (0,false)),(gate t (path r).tail,false)]
  else r.relabel external

def pack (f : Rows) : Rows :=
  let t := table f
  (t.map (rule t)) ++ (f.map (top t))

theorem pack_width (f : Rows) : WidthThree (pack f) := by
  intro r used
  rcases List.mem_append.mp used with gateRow | topRow
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp gateRow
    simp only [rule]
    split
    next small => simpa [Clause.relabel] using Nat.succ_le_succ small
    next => exact le_rfl
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp topRow
    unfold top
    split
    · exact (by decide : 2 ≤ 3)
    next small => simpa [Clause.relabel] using Nat.le_of_not_gt small

theorem pack_size (f : Rows) : (pack f).length = f.length + (table f).length := by
  simp [pack,Nat.add_comm]

private theorem clause_append_eval (u v : Row) (a : Nat → Bool) :
    Clause.eval a (u ++ v) = (u.eval a || v.eval a) := by
  simp [Clause.eval,List.any_append]

private theorem eval_ext (a : Nat → Bool) (l : Lit) : (extLit l).eval a = l.eval (a ∘ external) := rfl

private theorem assert_gate {f : Rows} {a : Nat → Bool}
    (rules : CNF.eval a ((table f).map (rule (table f))) = true) (q : Row)
    (used : q ∈ table f) (off : q.eval (a ∘ external) = false) : a (gate (table f) q) = true := by
  induction q with
  | nil =>
    obtain ⟨r,_,_,key⟩ := table_entries.mp used
    have len := (mem_keys.mp key).2.1
    simp at len
  | cons x q ih =>
    let t := table f
    have holds := (CNF.eval_eq_true_iff ..).mp rules _ (List.mem_map_of_mem used)
    by_cases small : (x::q).length ≤ 2
    · rw [rule,ite_eq_left small,clause_append_eval,Clause.eval_relabel,off] at holds
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using holds
    · have split := Bool.or_eq_false_iff.mp (show (x.eval (a ∘ external) || Clause.eval (a ∘ external) q) = false from off)
      have tail := ih (key_tail used (Nat.lt_of_not_ge small)) split.2
      rw [rule,ite_eq_right small] at holds
      change ((extLit x).eval a || ((a (gate (table f) q) == false) ||
        ((a (gate (table f) (x::q)) == true) || false))) = true at holds
      rw [eval_ext,split.1,tail] at holds
      simpa using holds

private theorem top_reflects {f : Rows} {a : Nat → Bool}
    (rules : CNF.eval a ((table f).map (rule (table f))) = true)
    {r : Row} (used : r ∈ f) (yes : (top (table f) r).eval a = true) : r.eval (a ∘ external) = true := by
  by_cases big : 3 < r.length
  · apply Bool.eq_true_of_not_eq_false
    intro off
    have no : (path r).eval (a ∘ external) = false := (path_eval ..).trans off
    cases shape : path r with
    | nil =>
      have length := (path_perm r).length_eq
      simp [shape] at length
      omega
    | cons x rest =>
      rw [shape] at no
      have split := Bool.or_eq_false_iff.mp (show (x.eval (a ∘ external) || Clause.eval (a ∘ external) rest) = false from no)
      have tailIn : rest ∈ table f := by simpa only [shape,List.tail_cons] using key_root used big
      have guard := assert_gate rules rest tailIn split.2
      rw [top,ite_eq_left big,shape] at yes
      change ((extLit x).eval a || ((a (gate (table f) rest) == false) || false)) = true at yes
      rw [eval_ext,split.1,guard] at yes
      cases yes
  · simpa [top,big] using yes

def lift (t : List Row) (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then a (v/2) else !Clause.eval a (t[v/2]?.getD [])

theorem lift_external (t : List Row) (a : Nat → Bool) : lift t a ∘ external = a := by
  funext v
  have even : external v % 2 = 0 := by unfold external; omega
  have recover : external v / 2 = v := by unfold external; omega
  simp [Function.comp_apply,lift,even,recover]

private theorem lift_literal (t : List Row) (a : Nat → Bool) (l : Lit) :
    (extLit l).eval (lift t a) = l.eval a := by rw [eval_ext,lift_external]

private theorem lift_gate {t : List Row} {q : Row} (used : q ∈ t) (a : Nat → Bool) :
    lift t a (gate t q) = !(q.eval a) := by
  have odd : gate t q % 2 = 1 := by unfold gate; omega
  have recover : gate t q / 2 = t.idxOf q := by unfold gate; omega
  simp [lift,odd,recover,List.getElem?_idxOf used]

private theorem rule_lift {f : Rows} {q : Row} (used : q ∈ table f) (a : Nat → Bool) :
    (rule (table f) q).eval (lift (table f) a) = true := by
  by_cases small : q.length ≤ 2
  · have same := lift_gate used a
    rw [rule,ite_eq_left small,clause_append_eval,Clause.eval_relabel,lift_external]
    change (q.eval a || ((lift (table f) a (gate (table f) q) == true) || false)) = true
    rw [same]
    cases q.eval a <;> rfl
  · have same := lift_gate used a
    have previous := lift_gate (key_tail used (Nat.lt_of_not_ge small)) a
    cases q with
    | nil => simp at small
    | cons x rest =>
      rw [rule,ite_eq_right small]
      change ((extLit x).eval (lift (table f) a) ||
        ((lift (table f) a (gate (table f) rest) == false) ||
          ((lift (table f) a (gate (table f) (x::rest)) == true) || false))) = true
      have prev : lift (table f) a (gate (table f) rest) = !Clause.eval a rest := previous
      rw [lift_literal,prev,same,Clause.eval_cons]
      cases x.eval a <;> cases Clause.eval a rest <;> rfl

private theorem top_lift {f : Rows} {r : Row} (used : r ∈ f) {a : Nat → Bool}
    (model : r.eval a = true) : (top (table f) r).eval (lift (table f) a) = true := by
  by_cases big : 3 < r.length
  · have key := lift_gate (key_root used big) a
    have yes := (path_eval r a).trans model
    cases shape : path r with
    | nil => simp [shape,Clause.eval_nil] at yes
    | cons x tail =>
      rw [shape,List.tail_cons] at key
      rw [top,ite_eq_left big,shape]
      change ((extLit x).eval (lift (table f) a) ||
        ((lift (table f) a (gate (table f) tail) == false) || false)) = true
      rw [lift_literal,key]
      rw [shape,Clause.eval_cons] at yes
      simpa using yes
  · simp [top,big,Clause.eval_relabel,lift_external,model]

theorem pack_reflects {f : Rows} {a : Nat → Bool} (yes : (pack f).eval a = true) :
    f.eval (a ∘ external) = true := by
  have both : CNF.eval a ((table f).map (rule (table f))) = true ∧
      CNF.eval a (f.map (top (table f))) = true := by simpa [pack,CNF.eval_append,Bool.and_eq_true] using yes
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => top_reflects both.1 hr
    ((CNF.eval_eq_true_iff ..).mp both.2 _ (List.mem_map_of_mem hr))

theorem pack_extends {f : Rows} {a : Nat → Bool} (yes : f.eval a = true) :
    (pack f).eval (lift (table f) a) = true := by
  simp only [pack,CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff,List.forall_mem_map]
  exact ⟨fun q hq => rule_lift hq a,fun r hr => top_lift hr ((CNF.eval_eq_true_iff ..).mp yes r hr)⟩

theorem pack_projection (f : Rows) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b,(pack f).eval b = true ∧ b ∘ external = a := by
  constructor
  · intro yes
    exact ⟨_,pack_extends yes,lift_external ..⟩
  · rintro ⟨b,yes,rfl⟩
    exact pack_reflects yes

#print axioms mem_keys
#print axioms table_count
#print axioms table_shares
#print axioms pack_width
#print axioms pack_size
#print axioms pack_reflects
#print axioms pack_projection

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored
