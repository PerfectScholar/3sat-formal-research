import ResidualSameScopeCache

/-! An exact four-state interface for each choice of two inputs of a ternary scope. -/
namespace CanonicalResidual.ScopeInterface

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table scope group table value equalScope cache)

abbrev Phase := Bool × Bool
abbrev Mask := List Phase
abbrev Key := Nat × Nat
abbrev Index := Key × Nat
abbrev Port := Index × (Mask × Mask)

def phases : Mask := [(false,false),(false,true),(true,false),(true,true)]

theorem in_phases (p : Phase) : p ∈ phases := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

def inputPair (x y : Nat) : Key := if x ≤ y then (x,y) else (y,x)

def tests (t : Table) (i : Index) (b : Bool) (p : Phase) (w : List Bool) : Bool :=
  (value t.1 w i.1.1 == p.1) && (value t.1 w i.1.2 == p.2) && (value t.1 w i.2 == b)

def supports (t : Table) (i : Index) (b : Bool) : Mask :=
  phases.filter fun p => t.2.any (tests t i b p)

def mask (p : Port) (b : Bool) : Mask := if b then p.2.2 else p.2.1

def portAt (t : Table) (x y z : Nat) : Port :=
  let i := (inputPair x y,z)
  (i,supports t i false,supports t i true)

def ports (t : Table) : List Port :=
  match t.1 with
  | [x,y,z] =>
    if (x != y) && (x != z) && (y != z) then
      [portAt t x y z,portAt t x z y,portAt t y z x]
    else []
  | _ => []

def reports (f : CNF Nat) : List Port := (cache f).flatMap (fun e => ports e.2)

def ScopeOf (i : Index) (v : Nat) : Prop := v = i.1.1 ∨ v = i.1.2 ∨ v = i.2

def Extends (f : CNF Nat) (r : Clause Nat) (i : Index) (p : Phase) (b : Bool) : Prop :=
  ∃ a : Nat → Bool, (group f r).eval a = true ∧ (a i.1.1,a i.1.2) = p ∧ a i.2 = b

structure Describes (f : CNF Nat) (r : Clause Nat) (p : Port) : Prop where
  belongs : r ∈ f
  visible : ∀ v, v ∈ scope r ↔ ScopeOf p.1 v
  apart : p.1.1.1 ≠ p.1.1.2 ∧ p.1.1.1 ≠ p.1.2 ∧ p.1.1.2 ≠ p.1.2
  exactMask : ∀ b h, h ∈ mask p b ↔ Extends f r p.1 h b

private theorem table_word {f : CNF Nat} {r : Clause Nat} (width : r.length ≤ 3) {a : Nat → Bool}
    (model : (group f r).eval a = true) :
    ∃ w ∈ (table f r).2, ∀ v ∈ scope r, value (scope r) w v = a v := by
  obtain ⟨w,hw,agree⟩ := SameScopeTrim.words_complete (scope r) (by simpa [scope] using width) a
  have restricted : ∀ v ∈ (group f r).vars, value (scope r) w v = a v := by
    intro v seen
    obtain ⟨row,hr,b,used⟩ := CNF.mem_vars.mp seen
    have same := SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp hr).2
    exact agree v ((same v).mpr (List.mem_map_of_mem used))
  exact ⟨w,List.mem_filter.mpr ⟨hw,(CNF.eval_congr restricted).trans model⟩,agree⟩

theorem supports_exact (f : CNF Nat) {r : Clause Nat} (width : r.length ≤ 3) (i : Index)
    (placed : ∀ v, ScopeOf i v → v ∈ scope r) (b : Bool) (p : Phase) :
    p ∈ supports (table f r) i b ↔ Extends f r i p b := by
  have expand : p ∈ supports (table f r) i b ↔
      ∃ w ∈ (table f r).2, (value (scope r) w i.1.1,value (scope r) w i.1.2) = p ∧
        value (scope r) w i.2 = b := by
    cases p
    simp only [supports,List.mem_filter,in_phases,true_and,List.any_eq_true,tests,
      Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq,and_assoc]
    rfl
  rw [expand]
  constructor
  · rintro ⟨w,allowed,inputs,output⟩
    exact ⟨value (scope r) w,(List.mem_filter.mp allowed).2,inputs,output⟩
  · rintro ⟨a,model,inputs,output⟩
    obtain ⟨w,found,agree⟩ := table_word width model
    refine ⟨w,found,?_,?_⟩
    · rw [agree _ (placed _ (Or.inl rfl)),agree _ (placed _ (Or.inr (Or.inl rfl))),inputs]
    · exact (agree _ (placed _ (Or.inr (Or.inr rfl)))).trans output

private theorem describe_at {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) (width : r.length ≤ 3)
    {x y z : Nat} (placed : ∀ v, v ∈ scope r ↔ v = x ∨ v = y ∨ v = z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Describes f r (portAt (table f r) x y z) := by
  have visible : ∀ v, v ∈ scope r ↔ ScopeOf (inputPair x y,z) v := by
    intro v
    rw [placed]
    by_cases h : x ≤ y <;> simp [ScopeOf,inputPair,h,or_left_comm]
  refine ⟨used,visible,?_,?_⟩
  · change (inputPair x y).1 ≠ (inputPair x y).2 ∧
      (inputPair x y).1 ≠ z ∧ (inputPair x y).2 ≠ z
    by_cases h : x ≤ y <;> simp [inputPair,h,xy,Ne.symm xy,xz,yz]
  · intro b a
    have v : ∀ v, ScopeOf (inputPair x y,z) v → v ∈ scope r := fun w => (visible w).mpr
    cases b <;> exact supports_exact f width (inputPair x y,z) v _ a

private theorem describe_ports {f : CNF Nat} {r : Clause Nat} (used : r ∈ f) {p : Port}
    (hit : p ∈ ports (table f r)) : Describes f r p := by
  unfold ports at hit
  change p ∈ (match scope r with
    | [x,y,z] => if (x != y) && (x != z) && (y != z) then
        [portAt (table f r) x y z,portAt (table f r) x z y,portAt (table f r) y z x] else []
    | _ => []) at hit
  rcases h : scope r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩
  all_goals simp only [h] at hit
  all_goals try contradiction
  have width : r.length ≤ 3 := by
    have len := congrArg List.length h
    simp [scope] at len
    omega
  by_cases valid : x ≠ y ∧ x ≠ z ∧ y ≠ z
  · have yes : ((x != y) && (x != z) && (y != z)) = true := by
      simp [valid.1,valid.2.1,valid.2.2]
    simp only [yes,ite_true,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    · exact describe_at used width (by intro v; simp [h]) valid.1 valid.2.1 valid.2.2
    · exact describe_at used width (by intro v; simp [h,or_comm]) valid.2.1 valid.1 (Ne.symm valid.2.2)
    · exact describe_at used width (by intro v; simp [h,or_left_comm,or_comm])
        valid.2.2 (Ne.symm valid.1) (Ne.symm valid.2.1)
  · have no : ((x != y) && (x != z) && (y != z)) ≠ true := by
      intro h
      exact valid (by simpa [Bool.and_eq_true,and_assoc] using h)
    simp [no] at hit

theorem reports_exact {f : CNF Nat} {p : Port} (used : p ∈ reports f) :
    ∃ r, Describes f r p := by
  obtain ⟨e,inside,hit⟩ := List.mem_flatMap.mp used
  obtain ⟨original,old,rfl⟩ := SameScopeTrim.entry_source inside
  have source := (SameScopeTrim.headOfScope_mem old).1
  exact ⟨_,describe_ports source hit⟩

def overlap (p q : Mask) : Bool := p.any q.contains

theorem overlap_exact {p q : Mask} : overlap p q = true ↔ ∃ w ∈ p, w ∈ q := by
  simp [overlap,List.any_eq_true]

def phaseOf (a : Nat → Bool) (k : Key) : Phase := (a k.1,a k.2)

def uses (a : Nat → Bool) (p : Port) (s : Phase) : Bool := (mask p (a p.1.2)).contains s

def common (ps : List Port) (a : Nat → Bool) : Mask :=
  phases.filter (fun s => ps.all (fun p => uses a p s))

private theorem vars_visible {f : CNF Nat} {r : Clause Nat} {p : Port} (desc : Describes f r p) :
    ∀ v ∈ (group f r).vars, ScopeOf p.1 v := by
  intro v used
  obtain ⟨rr,inGroup,b,lit⟩ := CNF.mem_vars.mp used
  exact (desc.visible v).mp ((SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp inGroup).2 v).mpr
    (List.mem_map_of_mem lit))

theorem common_exact (f : CNF Nat) (rs : List (Clause Nat × Port)) (k : Key) (a : Nat → Bool)
    (sound : ∀ e ∈ rs, Describes f e.1 e.2 ∧ e.2.1.1 = k) :
    (∃ p, p ∈ common (rs.map Prod.snd) a) ↔
      ∃ b : Nat → Bool, ∀ e ∈ rs, (group f e.1).eval b = true ∧ b e.2.1.2 = a e.2.1.2 := by
  constructor
  · rintro ⟨s,inPhases⟩
    have hit := (List.mem_filter.mp inPhases).2
    let b : Nat → Bool := fun v => if v = k.1 then s.1 else if v = k.2 then s.2 else a v
    refine ⟨b,?_⟩
    intro e used
    obtain ⟨desc,key⟩ := sound e used
    have usesPhase := List.all_eq_true.mp hit e.2 (List.mem_map_of_mem used)
    obtain ⟨w,model,phase,bits⟩ :=
      (desc.exactMask _ _).mp (List.contains_iff_mem.mp usesPhase)
    have valueOut : b e.2.1.2 = a e.2.1.2 := by
      have left : k.1 ≠ e.2.1.2 := key ▸ desc.apart.2.1
      have right : k.2 ≠ e.2.1.2 := key ▸ desc.apart.2.2
      simp [b,Ne.symm left,Ne.symm right]
    refine ⟨(CNF.eval_congr (fun v hv => ?_)).trans model,valueOut⟩
    rcases vars_visible desc v hv with h | h | h
    · subst v
      have step : e.2.1.1.1 = k.1 := congrArg Prod.fst key
      exact (by simp [b,step] : b e.2.1.1.1 = s.1).trans (congrArg Prod.fst phase).symm
    · subst v
      have one : e.2.1.1.1 = k.1 := congrArg Prod.fst key
      have two : e.2.1.1.2 = k.2 := congrArg Prod.snd key
      have apart : k.2 ≠ k.1 := by simpa only [one,two] using Ne.symm desc.apart.1
      exact (by simp [b,two,apart] : b e.2.1.1.2 = s.2).trans (congrArg Prod.snd phase).symm
    · subst v
      exact valueOut.trans bits.symm
  · rintro ⟨b,model⟩
    refine ⟨phaseOf b k,List.mem_filter.mpr ⟨in_phases _,List.all_eq_true.mpr ?_⟩⟩
    intro p used
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    obtain ⟨desc,key⟩ := sound e he
    obtain ⟨yes,bits⟩ := model e he
    apply List.contains_iff_mem.mpr
    apply (desc.exactMask _ _).mpr
    exact ⟨b,yes,by simp [phaseOf,key],bits⟩

end CanonicalResidual.ScopeInterface
