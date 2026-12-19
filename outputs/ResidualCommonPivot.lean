import ResidualBinaryPairEntry

/-! A single shared name provides a two-branch binary cover. -/
namespace CanonicalResidual.CommonPivot

open Cslib.Logic.PL Cslib.Complexity

def touches (v : Nat) (r : Clause Nat) : Bool := r.any fun l => l.1 == v

def common (todo : CNF Nat) (v : Nat) : Bool := todo.all (touches v)

theorem touches_iff (v : Nat) (r : Clause Nat) :
    touches v r = true ↔ ∃ l ∈ r, l.1 = v := by
  simp [touches, List.any_eq_true]

theorem common_iff (todo : CNF Nat) (v : Nat) :
    common todo v = true ↔ ∀ r ∈ todo, ∃ l ∈ r, l.1 = v := by
  simp [common, List.all_eq_true, touches_iff]

def find (todo : CNF Nat) : Option (Literal Nat) :=
  (todo.getD 0 []).find? fun l => common todo l.1

theorem find_sound {todo : CNF Nat} {l : Literal Nat} (h : find todo = some l) :
    common todo l.1 = true := by
  exact List.find?_some (p := fun r : Literal Nat => common todo r.1) h

theorem find_exists {r : Clause Nat} {rest : CNF Nat} {v : Nat}
    (h : common (r :: rest) v = true) : (find (r :: rest)).isSome = true := by
  obtain ⟨l, seen, eq⟩ := (common_iff _ _).mp h r List.mem_cons_self
  unfold find
  rw [List.isSome_find?]
  exact List.any_eq_true.mpr ⟨l,seen,by simpa [eq] using h⟩

def hasSign (v : Nat) (b : Bool) (r : Clause Nat) : Bool :=
  r.any fun l => (l.1 == v) && (l.2 == b)

theorem hasSign_iff (v : Nat) (b : Bool) (r : Clause Nat) :
    hasSign v b r = true ↔ (v,b) ∈ r := by
  simp only [hasSign, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨w,c⟩, inRow, rfl, rfl⟩
    exact inRow
  · intro inRow
    exact ⟨(v,b),inRow,rfl,rfl⟩

def erase (v : Nat) (r : Clause Nat) : Clause Nat :=
  r.filter fun l => l.1 != v

def restrict (todo : CNF Nat) (v : Nat) (b : Bool) : CNF Nat :=
  (todo.filter (fun r => !hasSign v b r)).map (erase v)

def branch (todo : CNF Nat) (v : Nat) (b : Bool) : CNF Nat := [(v,b)] :: restrict todo v b

theorem restrict_eval {a : Nat → Bool} {v : Nat} {b : Bool} (pin : a v = b) (todo : CNF Nat) :
    (restrict todo v b).eval a = true ↔ todo.eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro h r used
    cases seen : hasSign v b r with
    | true => exact (Clause.eval_eq_true_iff _ _).mpr ⟨(v,b),(hasSign_iff _ _ _).mp seen,pin⟩
    | false =>
      have hit := h _ (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨used,by simp [seen]⟩,rfl⟩)
      obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff _ _).mp hit
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,(List.mem_filter.mp hl).1,ok⟩
  · intro h s used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have hr' := List.mem_filter.mp hr
    obtain ⟨⟨w,c⟩,hl,ok⟩ := (Clause.eval_eq_true_iff _ _).mp (h r hr'.1)
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨(w,c),List.mem_filter.mpr ⟨hl,?_⟩,ok⟩
    have ne : w ≠ v := by
      intro eq
      subst w
      change a v = c at ok
      have : c = b := ok.symm.trans pin
      have inRow : (v,b) ∈ r := by simpa only [this] using hl
      have found := (hasSign_iff _ _ _).mpr inRow
      simp [found] at hr'
    simpa using ne

theorem branch_eval (todo : CNF Nat) (v : Nat) (b : Bool) (a : Nat → Bool) :
    (branch todo v b).eval a = true ↔ a v = b ∧ todo.eval a = true := by
  have unit : Clause.eval a [(v,b)] = true ↔ a v = b := by simp
  simp only [branch,CNF.eval_cons,Bool.and_eq_true,unit]
  exact and_congr_right fun pin => restrict_eval pin todo

private theorem erase_shorter {v : Nat} {r : Clause Nat} (h : touches v r = true) :
    (erase v r).length < r.length := by
  obtain ⟨l,used,eq⟩ := (touches_iff _ _).mp h
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨l,used,by simp [eq]⟩

theorem branch_binary {todo : CNF Nat} {v : Nat} (ok : common todo v = true)
    (width : ∀ r ∈ todo, r.length ≤ 3) (b : Bool) : LocalBinary.Binary (branch todo v b) := by
  intro row used
  rcases List.mem_cons.mp used with rfl | rest
  · simp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp rest
    have mem := (List.mem_filter.mp hr).1
    have touch := (touches_iff _ _).mpr ((common_iff _ _).mp ok r mem)
    have small := erase_shorter touch
    have bound := width r mem
    omega

def pool (todo : CNF Nat) (v : Nat) : BatchBinary.Pool := [branch todo v false,branch todo v true]

theorem pool_covers (todo : CNF Nat) (v : Nat) : BatchBinary.Covers (pool todo v) todo := by
  intro a
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,rfl | rfl,model⟩
    · exact ((branch_eval ..).mp model).2
    · exact ((branch_eval ..).mp model).2
  · intro model
    cases h : a v
    · exact ⟨_,Or.inl rfl,(branch_eval ..).mpr ⟨h,model⟩⟩
    · exact ⟨_,Or.inr rfl,(branch_eval ..).mpr ⟨h,model⟩⟩

theorem pool_binary {todo : CNF Nat} {v : Nat} (ok : common todo v = true)
    (width : ∀ r ∈ todo, r.length ≤ 3) :
    ∀ f ∈ pool todo v, LocalBinary.Binary f := by
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false]
  rintro _ (rfl | rfl) <;> exact branch_binary ok width _

def solveAt (q : BatchBinary.Batch) (v : Nat) : Bool :=
  TwoSAT.solve (q.1 ++ branch q.2 v false) || TwoSAT.solve (q.1 ++ branch q.2 v true)

theorem solveAt_correct {q : BatchBinary.Batch} {v : Nat}
    (base : LocalBinary.Binary q.1) (ok : common q.2 v = true)
    (width : ∀ r ∈ q.2, r.length ≤ 3) :
    solveAt q v = true ↔ (q.1 ++ q.2 : CNF Nat).Satisfiable := by
  have phase (b : Bool) :
      TwoSAT.solve (q.1 ++ branch q.2 v b) = true ↔
        ∃ a : Nat → Bool, a v = b ∧ (q.1 ++ q.2 : CNF Nat).eval a = true := by
    rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    have narrow : LocalBinary.Binary (q.1 ++ branch q.2 v b) := by
      intro r hr
      exact (List.mem_append.mp hr).elim (base r) (branch_binary ok width b r)
    rw [and_iff_right (show ∀ c ∈ (q.1 ++ branch q.2 v b : CNF Nat), c.length ≤ 2 from narrow)]
    apply exists_congr
    intro a
    simp only [CNF.eval_append,Bool.and_eq_true,branch_eval]
    exact ⟨fun ⟨h,p,t⟩ => ⟨p,h,t⟩,fun ⟨p,h,t⟩ => ⟨h,p,t⟩⟩
  simp only [solveAt,Bool.or_eq_true,phase]
  constructor
  · rintro (⟨a,_,model⟩ | ⟨a,_,model⟩) <;> exact ⟨a,model⟩
  · rintro ⟨a,model⟩
    cases h : a v
    · exact Or.inl ⟨a,h,model⟩
    · exact Or.inr ⟨a,h,model⟩

theorem collect_iff {q : BatchBinary.Batch} {v : Nat}
    (base : LocalBinary.Binary q.1) (ok : common q.2 v = true)
    (width : ∀ r ∈ q.2, r.length = 3) :
    (∃ g, BatchBinary.collect q (pool q.2 v) = some g) ↔
      BoundaryStates.MajorityClosed (fun a => (q.1 ++ q.2 : CNF Nat).eval a = true) := by
  have narrow := pool_binary ok (fun r hr => (width r hr).le)
  constructor
  · rintro ⟨g,good⟩
    have spec := BatchBinary.collect_sound base narrow (pool_covers _ _) good
    intro a b c ha hb hc
    simpa only [spec.2] using BinaryCoreSummary.widthTwo_majority g spec.1 a b c
      ((spec.2 _).trans ha) ((spec.2 _).trans hb) ((spec.2 _).trans hc)
  · exact BatchBinary.collect_complete base narrow (pool_covers _ _) width

end CanonicalResidual.CommonPivot

#print axioms CanonicalResidual.CommonPivot.solveAt_correct
#print axioms CanonicalResidual.CommonPivot.collect_iff
