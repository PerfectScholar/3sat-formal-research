import ModThreeResiduePairs

/-! Independent Boolean blocks realize ternary residues. Projecting a
private Boolean pivot between two such readouts emits two pair denials. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts

open ResiduePairs (Entry Ban State)
open ParallelPivot (Table lookup)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

abbrev Input := List (List F) × List Ban

def first : Table := (true,false,false)

def add (c : F) (t : Table) : Table :=
  let yes (v : F) := lookup t v || lookup t (v-c)
  (yes 0,yes 1,yes 2)

def reachable (cs : List F) : Table := cs.foldr add first

def block (q : Input) (v : Nat) : List F := q.1.getD v []

def read (q : Input) (v : Nat) (bs : List Bool) : F := dot (block q v) (bs.map bit)

def holes (e : Ban) : State :=
  [(e.1,(e.2.1,e.2.2-1)),((e.1.1,e.1.2-1),e.2)]

def unsupported (q : Input) (v : Nat) : State :=
  let t := reachable (block q v)
  (PlanePivot.residues.filter (fun c => !lookup t c)).map (fun c => ((v,c),(v,c)))

def denials (q : Input) : State :=
  (ResiduePairs.names q.2).flatMap (unsupported q) ++ q.2.flatMap holes

def board (q : Input) : State := (denials q).dedup

def Realizes (q : Input) (words : Nat → List Bool) : Prop :=
  (∀ v ∈ ResiduePairs.names q.2,(words v).length = (block q v).length) ∧
  ∀ e ∈ q.2,∃ b : Bool,
    read q e.1.1 (words e.1.1) + bit b ≠ e.1.2 ∧
    read q e.2.1 (words e.2.1) + bit b ≠ e.2.2

def Satisfiable (q : Input) : Prop := ∃ w,Realizes q w

def solve (q : Input) : Option Bool := ResiduePairs.solve (board q)

private theorem lookup_first : ∀ v : F,lookup first v = true ↔ v = 0 := by decide +kernel

private theorem lookup_add : ∀ (c : F) (t : Table) (v : F),
    lookup (add c t) v = (lookup t v || lookup t (v-c)) := by decide +kernel

theorem reachable_exact (cs : List F) (v : F) :
    lookup (reachable cs) v = true ↔ ∃ bs : List Bool,bs.length = cs.length ∧ dot cs (bs.map bit) = v := by
  induction cs generalizing v with
  | nil =>
    rw [show reachable [] = first from rfl,lookup_first]
    constructor
    · intro h
      exact ⟨[],rfl,h.symm⟩
    · rintro ⟨bs,_,h⟩
      change 0 = v at h
      exact h.symm
  | cons c cs ih =>
    change lookup (add c (reachable cs)) v = true ↔ _
    rw [lookup_add,Bool.or_eq_true,ih v,ih (v-c)]
    constructor
    · rintro (⟨bs,size,eq⟩ | ⟨bs,size,eq⟩)
      · exact ⟨false::bs,by simp [size],by simpa [dot,bit] using eq⟩
      · refine ⟨true::bs,by simp [size],?_⟩
        simp only [List.map_cons,bit,ite_true,mul_one,dot]
        linear_combination eq
    · rintro ⟨bs,size,eq⟩
      cases bs with
      | nil => simp at size
      | cons b bs =>
        have dims : bs.length = cs.length := by simpa using size
        cases b
        · exact Or.inl ⟨bs,dims,by simpa [dot,bit] using eq⟩
        · refine Or.inr ⟨bs,dims,?_⟩
          simp only [List.map_cons,dot,bit,ite_true,mul_one] at eq
          linear_combination eq

private theorem holes_arithmetic : ∀ (u v a b : F),
    (u ≠ a ∨ v ≠ b-1) ∧ (u ≠ a-1 ∨ v ≠ b) ↔
      ∃ z : Bool,u + bit z ≠ a ∧ v + bit z ≠ b := by
  decide +kernel

theorem holes_exact (e : Ban) (f : Nat → F) :
    (∀ r ∈ holes e,ResiduePairs.Holds r f) ↔
      ∃ b : Bool,f e.1.1 + bit b ≠ e.1.2 ∧ f e.2.1 + bit b ≠ e.2.2 := by
  simpa [holes,ResiduePairs.Holds] using holes_arithmetic (f e.1.1) (f e.2.1) e.1.2 e.2.2

theorem unsupported_exact (q : Input) (v : Nat) (f : Nat → F) :
    (∀ r ∈ unsupported q v,ResiduePairs.Holds r f) ↔ lookup (reachable (block q v)) (f v) = true := by
  simp only [unsupported,List.forall_mem_map,List.mem_filter,ResiduePairs.Holds,or_self,Bool.not_eq_true']
  constructor
  · intro good
    by_contra bad
    have mem : ∀ c : F,c ∈ PlanePivot.residues := by decide +kernel
    exact good (f v) ⟨mem _,Bool.eq_false_iff.mpr bad⟩ rfl
  · intro good c h same
    have denied := h.2
    rw [← same,good] at denied
    contradiction

theorem board_exact (q : Input) (f : Nat → F) :
    (∀ r ∈ board q,ResiduePairs.Holds r f) ↔
      (∀ v ∈ ResiduePairs.names q.2,∃ w : List Bool,w.length = (block q v).length ∧ read q v w = f v) ∧
      (∀ e ∈ q.2,∃ b : Bool,f e.1.1 + bit b ≠ e.1.2 ∧ f e.2.1 + bit b ≠ e.2.2) := by
  simp only [board,List.mem_dedup,denials,List.forall_mem_append,List.forall_mem_flatMap]
  refine and_congr (forall₂_congr fun v _ => ?_) (forall₂_congr fun r _ => holes_exact r f)
  exact (unsupported_exact q v f).trans (reachable_exact (block q v) (f v))

theorem board_preserves (q : Input) : ResiduePairs.Models (board q) ↔ Satisfiable q := by
  constructor
  · rintro ⟨f,model⟩
    obtain ⟨domain,edges⟩ := (board_exact q f).mp model
    classical
    let w (v : Nat) := if h : ∃ a : List Bool,a.length = (block q v).length ∧ read q v a = f v
      then Classical.choose h else []
    have chosen (v : Nat) (hv : v ∈ ResiduePairs.names q.2) :
        (w v).length = (block q v).length ∧ read q v (w v) = f v := by
      simpa only [w,dite_eq_left (domain v hv)] using Classical.choose_spec (domain v hv)
    refine ⟨w,fun v hv => (chosen v hv).1,fun e he => ?_⟩
    have left := (chosen e.1.1 (ResiduePairs.names_exact.mpr ⟨e,he,Or.inl rfl⟩)).2
    have right := (chosen e.2.1 (ResiduePairs.names_exact.mpr ⟨e,he,Or.inr rfl⟩)).2
    rw [left,right]
    exact edges e he
  · rintro ⟨w,words,edges⟩
    exact ⟨fun v => read q v (w v),(board_exact q _).mpr
      ⟨fun v hv => ⟨w v,words v hv,rfl⟩,edges⟩⟩

theorem solve_exact {q : Input} {b : Bool} (hit : solve q = some b) :
    b = true ↔ Satisfiable q := (ResiduePairs.solve_exact hit).trans (board_preserves q)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts
