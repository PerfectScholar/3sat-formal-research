import ResidualJointBoundaryUnateFourEntry
import ResidualIncidenceAutarky

/-! Read independent two-clause selectors without forming a joint phase product. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits

open Cslib.Logic.PL

set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

abbrev Wing := Clause Nat × Clause Nat
abbrev Packet := Nat × Wing
abbrev Catalog := List Packet
abbrev Assignment := Nat → Bool

def incident (f : CNF Nat) (x : Nat) : CNF Nat :=
  f.filter (IncidenceAutarky.touch [x])

def without (x : Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => l.1 != x)

private theorem mem_without {x : Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ without x r ↔ l ∈ r ∧ l.1 ≠ x := by simp [without]

def join (p : Packet) : Clause Nat := p.2.1 ++ p.2.2

def pivots (ps : Catalog) : List Nat := ps.map Prod.fst

def board (ps : Catalog) : CNF Nat := ps.map join

def exterior (f : CNF Nat) (ps : Catalog) : CNF Nat :=
  f.filter fun r => !IncidenceAutarky.touch (pivots ps) r

def ready (x : Nat) (src : Wing) : Bool :=
  src.1.contains (x,true) && !src.1.contains (x,false) &&
  src.2.contains (x,false) && !src.2.contains (x,true) &&
  (src.1.length == 3) && (src.2.length == 3) &&
  ((without x src.1).length == 2) && ((without x src.2).length == 2)

def finishRead (x : Nat) (src : Wing) : Option Wing :=
  if ready x src then some (without x src.1,without x src.2) else none

def orient (x : Nat) (src : Wing) : Wing :=
  if src.1.contains (x,true) then src else src.swap

def read (x : Nat) (rs : CNF Nat) : Option Wing :=
  if rs.length == 2 then finishRead x (orient x (rs.getD 0 [],rs.getD 1 []))
  else none

def extract (f : CNF Nat) (x : Nat) : Option Wing := read x (incident f x)

private theorem tagged_eval {x : Nat} {bit : Bool} {r : Clause Nat}
    (inside : (x,bit) ∈ r) (other : (x,!bit) ∉ r) (a : Assignment) :
    r.eval a = true ↔ a x = bit ∨ (without x r).eval a = true := by
  constructor
  · intro model
    obtain ⟨⟨v,s⟩,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp model
    by_cases which : v = x
    · subst v
      have same : s = bit := by
        by_contra apart
        have different := Bool.eq_not_of_ne apart
        exact other (different ▸ used)
      exact Or.inl (hit.trans same)
    · exact Or.inr ((Clause.eval_eq_true_iff ..).mpr
        ⟨(v,s),mem_without.mpr ⟨used,which⟩,hit⟩)
  · rintro (direct | indirect)
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(x,bit),inside,direct⟩
    · obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp indirect
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(mem_without.mp used).1,hit⟩

private theorem ready_exact (x : Nat) (s : Wing) :
    ready x s = true ↔ (x,true) ∈ s.1 ∧ (x,false) ∉ s.1 ∧ (x,false) ∈ s.2 ∧
      (x,true) ∉ s.2 ∧ s.1.length = 3 ∧ s.2.length = 3 ∧
      (without x s.1).length = 2 ∧ (without x s.2).length = 2 := by
  simp [ready,Bool.and_eq_true,and_assoc]

private theorem width_check {x : Nat} {rs : CNF Nat} {o : Wing} (hit : read x rs = some o) :
    ∃ src : Wing, ready x src = true ∧ (∀ r, r ∈ rs ↔ r = src.1 ∨ r = src.2) ∧
      o = (without x src.1,without x src.2) := by
  unfold read at hit
  split at hit
  · rename_i len
    have two : rs.length = 2 := beq_iff_eq.mp len
    obtain ⟨first,second,rfl⟩ : ∃ a b : Clause Nat,rs = [a,b] := by
      rcases rs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> simp_all
    let src := orient x (first,second)
    have seen (r : Clause Nat) : r ∈ [first,second] ↔ r = src.1 ∨ r = src.2 := by
      unfold src orient
      split <;> simp [or_comm]
    change finishRead x src = some o at hit
    unfold finishRead at hit
    split at hit
    · rename_i ok
      exact ⟨src,ok,seen,(Option.some.inj hit).symm⟩
    · contradiction
  · contradiction

theorem read_exact {x : Nat} {rs : CNF Nat} {o : Wing} (hit : read x rs = some o) :
    o.1.length = 2 ∧ o.2.length = 2 ∧
    (∀ l ∈ o.1 ++ o.2, l.1 ≠ x ∧ ∃ r ∈ rs,l ∈ r) ∧
    ∀ a : Assignment,rs.eval a = true ↔
      (a x = true ∨ o.1.eval a = true) ∧ (a x = false ∨ o.2.eval a = true) := by
  obtain ⟨src,ok,seen,rfl⟩ := width_check hit
  obtain ⟨plus,notMinus,minus,notPlus,_,_,first,second⟩ := (ready_exact _ _).mp ok
  refine ⟨first,second,?_,?_⟩
  · intro l used
    rcases List.mem_append.mp used with left | right
    · have here := mem_without.mp left
      exact ⟨here.2,src.1,(seen _).mpr (Or.inl rfl),here.1⟩
    · have here := mem_without.mp right
      exact ⟨here.2,src.2,(seen _).mpr (Or.inr rfl),here.1⟩
  · intro a
    rw [← tagged_eval plus notMinus,← tagged_eval minus notPlus,CNF.eval_eq_true_iff]
    constructor
    · intro model
      exact ⟨model _ ((seen _).mpr (Or.inl rfl)),model _ ((seen _).mpr (Or.inr rfl))⟩
    · rintro ⟨first,second⟩ r used
      rcases (seen r).mp used with rfl | rfl
      · exact first
      · exact second

def Verified (f : CNF Nat) (ps : Catalog) : Prop := ∀ p ∈ ps,extract f p.1 = some p.2

def Independent (ps : Catalog) : Prop :=
  ∀ p ∈ ps,∀ l ∈ join p,l.1 ∉ pivots ps

theorem exterior_off {f : CNF Nat} {ps : Catalog} {v : Nat} (used : v ∈ (exterior f ps).vars) :
    v ∉ pivots ps := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  intro found
  have on : IncidenceAutarky.touch (pivots ps) r = true :=
    List.any_eq_true.mpr ⟨(v,s),hl,List.contains_iff_mem.mpr found⟩
  have notOn := (List.mem_filter.mp hr).2
  simp [on] at notOn

theorem board_off {ps : Catalog} (separate : Independent ps) {v : Nat}
    (used : v ∈ (board ps).vars) : v ∉ pivots ps := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  exact separate p hp (v,s) hl

theorem board_source_names {f : CNF Nat} {ps : Catalog} (known : Verified f ps) :
    (board ps).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  obtain ⟨_,_,scope,_⟩ := read_exact (known p hp)
  obtain ⟨_,row,seen,inside⟩ := scope (v,b) hl
  exact CNF.mem_vars.mpr ⟨row,(List.mem_filter.mp seen).1,b,inside⟩

private theorem partition (f : CNF Nat) (ps : Catalog) (a : Assignment) :
    f.eval a = true ↔ (exterior f ps).eval a = true ∧
      ∀ p ∈ ps,(incident f p.1).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro model
    exact ⟨fun r hr => model r (List.mem_filter.mp hr).1,
      fun p _ r hr => model r (List.mem_filter.mp hr).1⟩
  · rintro ⟨outside,inside⟩ r hr
    by_cases active : IncidenceAutarky.touch (pivots ps) r = true
    · obtain ⟨l,hl,tag⟩ := List.any_eq_true.mp active
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp tag)
      have touching : IncidenceAutarky.touch [p.1] r = true := List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
      exact inside p hp r (List.mem_filter.mpr ⟨hr,touching⟩)
    · have h : !IncidenceAutarky.touch (pivots ps) r = true := by cases h : IncidenceAutarky.touch (pivots ps) r <;> simp_all
      exact outside r (List.mem_filter.mpr ⟨hr,h⟩)

private theorem append_row (p : Packet) (a : Assignment) :
    (join p).eval a = true ↔ p.2.1.eval a = true ∨ p.2.2.eval a = true := by
  simp only [join,Clause.eval,List.any_append,Bool.or_eq_true]

private theorem same_tag {f : CNF Nat} {ps : Catalog} (verified : Verified f ps)
    {p q : Packet} (hp : p ∈ ps) (hq : q ∈ ps) (same : p.1 = q.1) : p = q := by
  refine Prod.ext same ?_
  exact Option.some.inj ((verified p hp).symm.trans (same.symm ▸ verified q hq))

theorem project_exact {f : CNF Nat} {ps : Catalog} (verified : Verified f ps)
    (independent : Independent ps) (a : Assignment) :
    ExtendsBy f (pivots ps).toFinset a ↔ (exterior f ps).eval a = true ∧ (board ps).eval a = true := by
  have same (b : Assignment) (agrees : ∀ v ∉ (pivots ps).toFinset,b v = a v) :
      (exterior f ps).eval b = (exterior f ps).eval a :=
    CNF.eval_congr fun _ used => agrees _ fun hv => exterior_off used (List.mem_toFinset.mp hv)
  have sameWings (b : Assignment) (agrees : ∀ v ∉ (pivots ps).toFinset,b v = a v)
      (p : Packet) (used : p ∈ ps) :
      p.2.1.eval b = p.2.1.eval a ∧ p.2.2.eval b = p.2.2.eval a := by
    constructor <;> apply Clause.eval_congr
    · intro l hl
      exact agrees _ (fun hv => independent p used l (List.mem_append_left _ hl) (List.mem_toFinset.mp hv))
    · intro l hl
      exact agrees _ (fun hv => independent p used l (List.mem_append_right _ hl) (List.mem_toFinset.mp hv))
  constructor
  · rintro ⟨b,agree,model⟩
    obtain ⟨outside,inside⟩ := (partition f ps b).mp model
    refine ⟨(same b agree).symm ▸ outside,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have both := (read_exact (verified p hp)).2.2.2 b |>.mp (inside p hp)
    obtain ⟨left,right⟩ := sameWings b agree p hp
    apply (append_row p a).mpr
    rw [left,right] at both
    cases bit : b p.1 <;> simp [bit] at both ⊢ <;> tauto
  · rintro ⟨outside,inside⟩
    classical
    let b (v : Nat) := if h : ∃ p ∈ ps,p.1 = v then !(Classical.choose h).2.1.eval a else a v
    have agrees (v : Nat) (off : v ∉ (pivots ps).toFinset) : b v = a v := by
      have none : ¬ ∃ p ∈ ps,p.1 = v := fun ⟨p,used,eq⟩ =>
        off (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,used,eq⟩))
      unfold b
      rw [dite_eq_right none]
    refine ⟨b,agrees,(partition f ps b).mpr ⟨(same b agrees).trans outside,?_⟩⟩
    intro p used
    let h : ∃ q ∈ ps,q.1 = p.1 := ⟨p,used,rfl⟩
    obtain ⟨chosen,eq⟩ := Classical.choose_spec h
    have bit : b p.1 = !p.2.1.eval a := by
      have unique := same_tag verified chosen used eq
      unfold b
      rw [dite_eq_left h,unique]
    obtain ⟨left,right⟩ := sameWings b agrees p used
    have one := (append_row p a).mp ((CNF.eval_eq_true_iff ..).mp inside _ (List.mem_map_of_mem used))
    apply ((read_exact (verified p used)).2.2.2 b).mpr
    rw [bit,left,right]
    cases yes : p.2.1.eval a <;> simp_all

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits
