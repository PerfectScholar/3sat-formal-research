import ResidualChoiceFrontierMajorityNative

/-! Discover compatible symmetric majority operations on binary tables. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ties

abbrev Point := Value × Value

def chooseTie (k x y z : Value) : Value :=
  if x == y || x == z then x else if y == z then y else k

def rule (a : Assignment) : Operations where
  apply v := chooseTie (a v)
  left := by intro v x y; simp [chooseTie]
  middle := by intro v x y; simp [chooseTie]
  right := by intro v x y; by_cases same : x = y <;> simp [chooseTie,same]

def firstOnTie (x y z : Value) : Value := if y == z then y else x

def firstRule : Operations where
  apply _ := firstOnTie
  left := by intro v x y; by_cases same : x = y <;> simp [firstOnTie,same]
  middle := by intro v x y; by_cases same : x = y <;> simp [firstOnTie,same,Ne.symm]
  right := by intro v x y; simp [firstOnTie]

def grid : List Point := palette.flatMap fun x => palette.map fun y => (x,y)
def word (p : Point) : Word := [p.1,p.2]
def active (t : Table) : List Point := grid.filter fun p => t.2.contains (word p)

def checked (op : Point → Point → Point → Point) (rs : List Point) : Bool :=
  rs.all fun a => rs.all fun b => rs.all fun c => rs.contains (op a b c)

theorem checked_iff (op : Point → Point → Point → Point) (rs : List Point) :
    checked op rs = true ↔ ∀ a ∈ rs,∀ b ∈ rs,∀ c ∈ rs,op a b c ∈ rs := by
  simp [checked,List.all_eq_true]

def pointVote (p a b c : Point) : Point :=
  (chooseTie p.1 a.1 b.1 c.1,chooseTie p.2 a.2 b.2 c.2)

def firstPair (a b c : Point) : Point :=
  (firstOnTie a.1 b.1 c.1,firstOnTie a.2 b.2 c.2)

def admissible (rs : List Point) : List Point := grid.filter fun p => checked (pointVote p) rs

private theorem value_grid (p : Point) : p ∈ grid := by
  rcases p with ⟨(_ | (_ | _)),(_ | (_ | _))⟩ <;> decide

private theorem active_iff (t : Table) (p : Point) : p ∈ active t ↔ word p ∈ t.2 := by
  simp [active,value_grid]

theorem allowed_iff (rs : List Point) (p : Point) :
    p ∈ admissible rs ↔ checked (pointVote p) rs = true := by
  simp [admissible,value_grid]

-- Use small independent batches so the finite proof can be replayed in the kernel.
private def batch (i : Nat) : Bool :=
  ((grid.sublists.drop (32*i)).take 32).all fun rs => checked firstPair (admissible rs)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem batches_pass (i : Fin 16) : batch i = true := by
  fin_cases i <;> decide +kernel

theorem admissible_closed {rs : List Point} (sub : rs.Sublist grid) :
    checked firstPair (admissible rs) = true := by
  have hr := List.mem_sublists.mpr sub
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  have count : grid.sublists.length = 512 := by rw [List.length_sublists]; rfl
  let block : Fin 16 := ⟨i/32,by omega⟩
  apply List.all_eq_true.mp (batches_pass block) rs
  apply List.mem_iff_getElem?.mpr
  refine ⟨i%32,?_⟩
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ (by decide)),List.getElem?_drop]
  have idx : 32*(block : Nat)+i%32 = i := by
    change 32*(i/32)+i%32 = i
    omega
  rw [idx,List.getElem?_eq_getElem hi,eq]

def trivial : Table := ([],[[]])

def constraints (t : Table) : Table :=
  match t.1 with
  | [u,v] => if u == v then trivial else ([u,v],(admissible (active t)).map word)
  | _ => trivial

def carrier (ts : Network) : Network := ts.map constraints

theorem pair_eval (u v : Nat) (rs : List Point) (a : Assignment) :
    eval ([u,v],rs.map word) a = true ↔ (a u,a v) ∈ rs := by
  rw [eval,List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,hx,eq⟩
    have h : x = a u ∧ y = a v := by simpa [word] using eq
    simpa [h.1,h.2] using hx
  · intro h
    exact ⟨(a u,a v),h,rfl⟩

theorem original_eval {t : Table} {u v : Nat} (cols : t.1 = [u,v]) (a : Assignment) :
    eval t a = true ↔ (a u,a v) ∈ active t := by
  simp [eval,cols,active_iff,word]

theorem mono_scope_closed {op : Operations} {t : Table} (v : Nat)
    (one : ∀ x ∈ t.1,x = v)
    (conservative : ∀ a b c,combineBy op a b c v = a v ∨
      combineBy op a b c v = b v ∨ combineBy op a b c v = c v) :
    TableClosedBy op t := by
  intro a b c ha hb hc
  rcases conservative a b c with first | mid | last
  · exact (eval_congr (fun x hx => by rw [one x hx,first])).trans ha
  · exact (eval_congr (fun x hx => by rw [one x hx,mid])).trans hb
  · exact (eval_congr (fun x hx => by rw [one x hx,last])).trans hc

private theorem tie_conservative (k x y z : Value) :
    chooseTie k x y z = x ∨ chooseTie k x y z = y ∨ chooseTie k x y z = z := by
  rcases k with _ | (_ | _) <;> rcases x with _ | (_ | _) <;>
    rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> decide

theorem at_pair {u v : Nat} (diff : u ≠ v) (p : Point) :
    let a : Assignment := fun x => if x = u then p.1 else p.2
    (a u,a v) = p := by
  simp [Ne.symm diff]

theorem table_closed_iff {t : Table} {u v : Nat} (cols : t.1 = [u,v]) (diff : u ≠ v)
    (k : Assignment) :
    TableClosedBy (rule k) t ↔ checked (pointVote (k u,k v)) (active t) = true := by
  rw [checked_iff]
  constructor
  · intro h a ha b hb c hc
    let extend (p : Point) (x : Nat) : Value := if x = u then p.1 else p.2
    have agree (p : Point) : (extend p u,extend p v) = p := at_pair diff p
    have yes (p : Point) (hp : p ∈ active t) : eval t (extend p) = true :=
      (original_eval cols _).mpr ((agree p).symm ▸ hp)
    have found := (original_eval cols _).mp (h (extend a) (extend b) (extend c)
      (yes a ha) (yes b hb) (yes c hc))
    change pointVote (k u,k v) (extend a u,extend a v) (extend b u,extend b v)
      (extend c u,extend c v) ∈ active t at found
    rwa [agree,agree,agree] at found
  · intro h a b c ha hb hc
    exact (original_eval cols _).mpr
      (h _ ((original_eval cols a).mp ha) _ ((original_eval cols b).mp hb)
        _ ((original_eval cols c).mp hc))

theorem constraints_exact {t : Table} (rank : t.1.length ≤ 2) (k : Assignment) :
    eval (constraints t) k = true ↔ TableClosedBy (rule k) t := by
  rcases hs : t.1 with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · have h : TableClosedBy (rule k) t := mono_scope_closed 0 (by simp [hs])
      (fun a b c => tie_conservative (k 0) (a 0) (b 0) (c 0))
    simp [constraints,hs,trivial,eval,h]
  · have h : TableClosedBy (rule k) t := mono_scope_closed u (by simp [hs])
      (fun a b c => tie_conservative (k u) (a u) (b u) (c u))
    simp [constraints,hs,trivial,eval,h]
  · by_cases same : u = v
    · have h : TableClosedBy (rule k) t := mono_scope_closed u (by simp [hs,same])
        (fun a b c => tie_conservative (k u) (a u) (b u) (c u))
      simp [constraints,hs,trivial,eval,h,same]
    · rw [table_closed_iff hs same,← allowed_iff,← pair_eval u v]
      simp [constraints,hs,same]
  · rw [hs] at rank
    simp at rank

theorem constraints_closed (t : Table) : TableClosedBy firstRule (constraints t) := by
  rcases hs : t.1 with _ | ⟨u,_ | ⟨v,_ | ⟨w,tail⟩⟩⟩
  · simp [constraints,hs,trivial,TableClosedBy,ClosedBy,eval]
  · simp [constraints,hs,trivial,TableClosedBy,ClosedBy,eval]
  · by_cases same : u = v
    · simp [constraints,hs,same,trivial,TableClosedBy,ClosedBy,eval]
    · have form : constraints t = ([u,v],(admissible (active t)).map word) := by
        simp [constraints,hs,same]
      rw [form]
      intro a b c ha hb hc
      exact (pair_eval u v _ _).mpr
        ((checked_iff ..).mp (admissible_closed (List.filter_sublist ..))
          _ ((pair_eval u v _ a).mp ha) _ ((pair_eval u v _ b).mp hb) _ ((pair_eval u v _ c).mp hc))
  · simp [constraints,hs,trivial,TableClosedBy,ClosedBy,eval]

theorem carrier_exact {ts : Network} (rank : ∀ t ∈ ts,t.1.length ≤ 2) (k : Assignment) :
    Holds (carrier ts) k ↔ ∀ t ∈ ts,TableClosedBy (rule k) t := by
  constructor
  · intro h t ht
    exact (constraints_exact (rank t ht) k).mp (h _ (List.mem_map_of_mem ht))
  · intro h t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact (constraints_exact (rank s hs) k).mpr (h s hs)

def recognizes (ts : Network) : Bool := BlockSummary.check (sweep (carrier ts)) [] []

theorem recognizes_exact {ts : Network} (rank : ∀ t ∈ ts,t.1.length ≤ 2) :
    recognizes ts = true ↔ ∃ k,∀ t ∈ ts,TableClosedBy (rule k) t :=
  (finish_exact_by (op := firstRule) (fun _ ht => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact constraints_closed t)).trans (exists_congr (carrier_exact rank))

def decideSymmetric (ts : Network) : Option Bool :=
  if (ts.all fun t => decide (t.1.length ≤ 2)) && recognizes ts then
    some (BlockSummary.check (sweep ts) [] [])
  else none

theorem decideSymmetric_total {ts : Network} :
    (∃ b,decideSymmetric ts = some b) ↔
      (∀ t ∈ ts,t.1.length ≤ 2) ∧ ∃ k,∀ t ∈ ts,TableClosedBy (rule k) t := by
  have rank : (ts.all fun t => decide (t.1.length ≤ 2)) = true ↔ ∀ t ∈ ts,t.1.length ≤ 2 :=
    by simp [List.all_eq_true]
  by_cases small : ∀ t ∈ ts,t.1.length ≤ 2
  · rw [and_iff_right small,← recognizes_exact small]
    cases h : recognizes ts <;> simp [decideSymmetric,rank.mpr small,h]
  · have large := mt rank.mp small
    constructor
    · simp [decideSymmetric,large]
    · exact fun h => (small h.1).elim

theorem decideSymmetric_exact {ts : Network} {b : Bool} (hit : decideSymmetric ts = some b) :
    b = true ↔ Sat ts := by
  obtain ⟨rank,k,closed⟩ := decideSymmetric_total.mp ⟨b,hit⟩
  have narrow : (ts.all fun t => decide (t.1.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun t ht => decide_eq_true (rank t ht))
  have known := (recognizes_exact rank).mpr ⟨k,closed⟩
  have answer : BlockSummary.check (sweep ts) [] [] = b := by
    simpa [decideSymmetric,narrow,known] using hit
  rw [← answer]
  exact finish_exact_by (op := rule k) closed

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ties
