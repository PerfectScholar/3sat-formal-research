import ResidualScopeGuardAnchorPolarityNative

/-! Store relative polarities once and compile the exact constraints on selected names. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector

open Cslib.Logic.PL
open GuardAnchorOrder (TotalOn)
open GuardAnchorPolarity (Input Comparable Fixed Orientable comparable fixed signed)

abbrev Pair := Nat × Nat
abbrev Triple := Nat × (Nat × Nat)
abbrev Table := List (Pair × Option Bool)
abbrev Prepared := List Nat × Table

def tag (b : CNF Nat) (u v : Nat) : Option Bool :=
  if comparable b (u,true) (v,true) then some true
  else if comparable b (u,true) (v,false) then some false else none

def free (p : Input) : List Nat := p.2.filter fun v => !(fixed p.1 v)

def table (p : Input) : Table := p.2.flatMap fun u => p.2.map fun v => ((u,v),tag p.1 u v)

def prepare (p : Input) : Prepared :=
  let ns := free p
  (ns,table (p.1,ns))

def read (t : Table) (u v : Nat) : Option Bool := (t.find? fun e => e.1 == (u,v)).bind Prod.snd

def triples (ns : List Nat) : List Triple := ns.flatMap fun u => ns.flatMap fun v => ns.map fun w => (u,v,w)

def pairClause (e : Pair × Option Bool) : Clause Nat := [(e.1.1,false),(e.1.2,false)]

def tripleClause (t : Triple) : Clause Nat := [(t.1,false),(t.2.1,false),(t.2.2,false)]

def triangleBad (t : Table) (q : Triple) : Bool :=
  let uv := read t q.1 q.2.1
  let uw := read t q.1 q.2.2
  let vw := read t q.2.1 q.2.2
  (uv.isSome && uw.isSome && vw.isSome) && ((uv.getD true == uw.getD true) != vw.getD true)

def bans (s : Prepared) : CNF Nat :=
  (s.2.filter (fun e => !e.2.isSome)).map pairClause ++
    ((triples s.1).filter (triangleBad s.2)).map tripleClause

def require (ns : List Nat) : Clause Nat := ns.map (·,true)

def query (constraints : CNF Nat) (rows : List (List Nat)) : CNF Nat := constraints ++ rows.map require

def selected (ns : List Nat) (s : Nat → Bool) : List Nat := ns.filter s

theorem tag_positive (b : CNF Nat) (u v : Nat)
    (h : comparable b (u,true) (v,true) = true) : tag b u v = some true := by simp [tag,h]

theorem tag_exact {b : CNF Nat} (width : ∀ c ∈ b, c.length ≤ 2) {u v : Nat}
    (fu : ¬ Fixed b u) (fv : ¬ Fixed b v) (s t : Bool) :
    tag b u v = some (s == t) ↔ Comparable b (u,s) (v,t) := by
  have cannot (pos : comparable b (u,true) (v,true) = true) (neg : comparable b (u,true) (v,false) = true) : False :=
    (GuardAnchorPolarity.both_forces_endpoint ((GuardAnchorPolarity.comparable_exact width _ _).mp pos)
      (show Comparable b (u,true) (ProjectionWidth.Unate.flip (v,true)) from
        (GuardAnchorPolarity.comparable_exact width _ _).mp neg)).elim fu fv
  have same : tag b u v = some true ↔ Comparable b (u,true) (v,true) := by
    rw [← GuardAnchorPolarity.comparable_exact width]
    cases h : comparable b (u,true) (v,true) <;>
      cases k : comparable b (u,true) (v,false) <;> simp [tag,h,k]
  have opp : tag b u v = some false ↔ Comparable b (u,true) (v,false) := by
    rw [← GuardAnchorPolarity.comparable_exact width]
    cases h : comparable b (u,true) (v,true) <;>
      cases k : comparable b (u,true) (v,false) <;> simp_all [tag]
  cases s <;> cases t
  · exact same.trans (GuardAnchorPolarity.comparable_compl b (u,true) (v,true)).symm
  · exact opp.trans (GuardAnchorPolarity.comparable_compl b (u,true) (v,false)).symm
  · exact opp
  · exact same

theorem free_mem {p : Input} (width : ∀ c ∈ p.1, c.length ≤ 2) {v : Nat} : v ∈ free p ↔ v ∈ p.2 ∧ ¬ Fixed p.1 v := by
  rw [free,List.mem_filter]
  have off : (!(fixed p.1 v)) = true ↔ ¬ fixed p.1 v = true := by cases fixed p.1 v <;> simp
  exact and_congr_right fun _ => off.trans (not_congr (GuardAnchorPolarity.fixed_exact width v))

theorem table_mem {p : Input} {e : Pair × Option Bool} : e ∈ table p ↔
    e.1.1 ∈ p.2 ∧ e.1.2 ∈ p.2 ∧ e.2 = tag p.1 e.1.1 e.1.2 := by
  constructor
  · intro h
    obtain ⟨u,hu,who⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp who
    exact ⟨hu,hv,rfl⟩
  · obtain ⟨⟨u,v⟩,m⟩ := e
    rintro ⟨hu,hv,eq⟩
    change m = tag p.1 u v at eq
    subst m
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩

theorem read_exact {p : Input} {u v : Nat} (hu : u ∈ p.2) (hv : v ∈ p.2) :
    read (table p) u v = tag p.1 u v := by
  unfold read
  cases h : (table p).find? (fun e => e.1 == (u,v)) with
  | none =>
    have inTable : ((u,v),tag p.1 u v) ∈ table p := table_mem.mpr ⟨hu,hv,rfl⟩
    exact ((List.find?_eq_none.mp h _ inTable) (by simp)).elim
  | some e =>
    have hit := List.find?_some (p := fun e : Pair × Option Bool => e.1 == (u,v)) h
    obtain ⟨_,_,data⟩ := table_mem.mp (List.mem_of_find?_eq_some h)
    have eq := beq_iff_eq.mp hit
    change e.2 = tag p.1 u v
    simpa only [eq] using data

theorem triples_mem {ns : List Nat} {t : Triple} : t ∈ triples ns ↔ t.1 ∈ ns ∧ t.2.1 ∈ ns ∧ t.2.2 ∈ ns := by
  constructor
  · intro ht
    obtain ⟨u,hu,first⟩ := List.mem_flatMap.mp ht
    obtain ⟨v,hv,second⟩ := List.mem_flatMap.mp first
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp second
    exact ⟨hu,hv,hw⟩
  · obtain ⟨u,v,w⟩ := t
    rintro ⟨hu,hv,hw⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hw⟩⟩

private theorem parities (a b c : Bool) : ((a == b) == (a == c)) = (b == c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bans_exact {p : Input} (width : ∀ c ∈ p.1, c.length ≤ 2) (choose : Nat → Bool) :
    (bans (prepare p)).eval choose = true ↔ Orientable (p.1,selected p.2 choose) := by
  let q : Input := (p.1,free p)
  have candidate (u : Nat) : u ∈ selected p.2 choose ↔ u ∈ p.2 ∧ choose u = true := List.mem_filter
  have unforced {u : Nat} (hu : u ∈ q.2) := (free_mem width).mp hu
  have pick_ok {u : Nat} (hu : u ∈ selected p.2 choose) (fu : ¬ Fixed p.1 u) : u ∈ q.2 :=
    (free_mem width).mpr ⟨((candidate u).mp hu).1,fu⟩
  have keys {u v : Nat} (hu : u ∈ q.2) (hv : v ∈ q.2) : read (table q) u v = tag p.1 u v := read_exact hu hv
  constructor
  · intro yes
    let usable := selected q.2 choose
    cases hu : usable with
    | nil =>
      have force (v : Nat) (hv : v ∈ selected p.2 choose) : Fixed p.1 v := by
        by_contra fv
        have live : v ∈ usable := List.mem_filter.mpr ⟨pick_ok hv fv,((candidate v).mp hv).2⟩
        simp [hu] at live
      refine ⟨fun _ => true,?_⟩
      intro a ha b _
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact GuardAnchorPolarity.fixed_comparable (force v hv)
    | cons u later =>
      have start : u ∈ usable := hu.symm ▸ List.mem_cons_self
      obtain ⟨uFree,uOn⟩ := List.mem_filter.mp start
      have pair_ok {v w : Nat} (hv : v ∈ q.2) (hw : w ∈ q.2) (vOn : choose v = true) (wOn : choose w = true) :
          ∃ m, tag p.1 v w = some m := by
        cases m : tag p.1 v w with
        | some bit => exact ⟨bit,rfl⟩
        | none =>
          have entry : ((v,w),none) ∈ table q := table_mem.mpr ⟨hv,hw,m.symm⟩
          have fails : ([(v,false),(w,false)] : Clause Nat) ∈ bans (prepare p) :=
            List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨entry,rfl⟩))
          have eval := (CNF.eval_eq_true_iff ..).mp yes _ fails
          simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,vOn,wOn] at eval
      let sign (v : Nat) := (tag p.1 u v).getD true
      refine ⟨sign,?_⟩
      intro a ha b hb
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
      by_cases fv : Fixed p.1 v
      · exact GuardAnchorPolarity.fixed_comparable fv
      by_cases fw : Fixed p.1 w
      · exact (GuardAnchorPolarity.fixed_comparable (r := (v,sign v)) fw).symm
      have vFree := pick_ok hv fv
      have wFree := pick_ok hw fw
      have vOn := ((candidate v).mp hv).2
      have wOn := ((candidate w).mp hw).2
      obtain ⟨uv,uvEq⟩ := pair_ok uFree vFree uOn vOn
      obtain ⟨uw,uwEq⟩ := pair_ok uFree wFree uOn wOn
      obtain ⟨vw,vwEq⟩ := pair_ok vFree wFree vOn wOn
      have eval_bad (bad : triangleBad (table q) (u,v,w) = true) : False := by
        have coords : ((u,v,w) : Triple) ∈ triples q.2 := triples_mem.mpr ⟨uFree,vFree,wFree⟩
        have fails : tripleClause (u,v,w) ∈ bans (prepare p) :=
          List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨coords,bad⟩))
        have eval := (CNF.eval_eq_true_iff ..).mp yes _ fails
        simp [tripleClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,uOn,vOn,wOn] at eval
      have no : triangleBad (table q) (u,v,w) = false := Bool.eq_false_iff.mpr eval_bad
      have reduced : ((uv == uw) != vw) = false := by
        simpa only [triangleBad,keys uFree vFree,keys uFree wFree,keys vFree wFree,uvEq,uwEq,vwEq,
          Option.isSome_some,Option.getD_some,Bool.true_and] using no
      have parity : (uv == uw) = vw := by
        cases par : (uv == uw) <;> cases vw <;> simp_all
      exact (tag_exact width fv fw _ _).mp (by simpa only [sign,uvEq,uwEq,Option.getD_some,parity] using vwEq)
  · rintro ⟨s,good⟩
    have relative {u v : Nat} (hu : u ∈ q.2) (hv : v ∈ q.2) (uOn : choose u = true) (vOn : choose v = true) :
        tag p.1 u v = some (s u == s v) := by
      apply (tag_exact width (unforced hu).2 (unforced hv).2 _ _).mpr
      exact good _ (List.mem_map_of_mem ((candidate u).mpr ⟨(unforced hu).1,uOn⟩))
        _ (List.mem_map_of_mem ((candidate v).mpr ⟨(unforced hv).1,vOn⟩))
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row hr
    rcases List.mem_append.mp hr with pair | triangle
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp pair
      obtain ⟨seen,blocked⟩ := List.mem_filter.mp he
      obtain ⟨first,second,eq⟩ := table_mem.mp seen
      cases a : choose e.1.1 <;> cases b : choose e.1.2 <;>
        simp [pairClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,a,b]
      have contrad := relative first second a b
      simp [eq,contrad] at blocked
    · have tri : row ∈ ((triples q.2).filter (triangleBad (table q))).map tripleClause := triangle
      obtain ⟨r,listed,rfl⟩ := List.mem_map.mp tri
      obtain ⟨seen,blocked⟩ := List.mem_filter.mp listed
      obtain ⟨a,b,c⟩ := triples_mem.mp seen
      cases u : choose r.1 <;> cases v : choose r.2.1 <;> cases w : choose r.2.2 <;>
        simp [tripleClause,Clause.eval_cons,Clause.eval_nil,Literal.eval,u,v,w]
      simp [triangleBad,keys a b,keys a c,keys b c,relative a b u v,relative a c u w,relative b c v w,parities] at blocked

theorem query_exact {p : Input} (width : ∀ c ∈ p.1, c.length ≤ 2) (rows : List (List Nat)) (choose : Nat → Bool) :
    (query (bans (prepare p)) rows).eval choose = true ↔
      Orientable (p.1,selected p.2 choose) ∧ ∀ r ∈ rows, ∃ v ∈ r, choose v = true := by
  rw [query,CNF.eval_append,Bool.and_eq_true,bans_exact width,CNF.eval_map_eq_true_iff]
  simp [require,Clause.eval_eq_true_iff]

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector
