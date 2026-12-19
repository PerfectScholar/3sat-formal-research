import ResidualBinaryBatchChoices
import ResidualSemanticBinaryVerifier

/-! An exact binary summary can be selected from the pairs of the original rows. -/
namespace CanonicalResidual.BatchBinary

open BoundaryStates Cslib.Logic.PL Cslib.Complexity

abbrev Batch := CNF Nat × CNF Nat
private abbrev Lit := Literal Nat
private abbrev flip (l : Lit) : Lit := Std.Sat.Literal.negate l

def pairPossible (base : CNF Nat) (pool : Pool) (a b : Lit) : Bool :=
  pool.any fun units => TwoSAT.solve (base ++ ([flip a] :: [flip b] :: units))

theorem pairPossible_iff {base todo : CNF Nat} {pool : Pool}
    (baseWidth : LocalBinary.Binary base) (unitWidth : ∀ u ∈ pool, LocalBinary.Binary u)
    (cover : Covers pool todo) (a b : Lit) :
    pairPossible base pool a b = true ↔ ∃ x : Nat → Bool,
      CNF.eval x (base ++ todo) = true ∧ Literal.eval x a = false ∧ Literal.eval x b = false := by
  have width {units : CNF Nat} (used : units ∈ pool) :
      LocalBinary.Binary (base ++ ([flip a] :: [flip b] :: units)) := by
    intro r hr
    rcases List.mem_append.mp hr with left | right
    · exact baseWidth r left
    · simp only [List.mem_cons] at right
      rcases right with rfl | rfl | rest
      · simp
      · simp
      · exact unitWidth units used r rest
  have eval (x : Nat → Bool) (units : CNF Nat) :
      CNF.eval x (base ++ ([flip a] :: [flip b] :: units)) = true ↔
        base.eval x = true ∧ Literal.eval x a = false ∧ Literal.eval x b = false ∧ units.eval x = true := by
    simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Bool.and_eq_true]
  rw [pairPossible,List.any_eq_true]
  constructor
  · rintro ⟨units,used,yes⟩
    obtain ⟨_,x,h⟩ := (mem_TwoSAT.mp ((TwoSAT.solve_eq_true_iff_mem _).mp yes))
    obtain ⟨baseYes,ha,hb,unitYes⟩ := (eval x units).mp h
    have todoYes := (cover x).mp ⟨units,used,unitYes⟩
    exact ⟨x,by simp [CNF.eval_append,baseYes,todoYes],ha,hb⟩
  · rintro ⟨x,yes,ha,hb⟩
    have parts : base.eval x = true ∧ todo.eval x = true := by simpa [CNF.eval_append] using yes
    obtain ⟨units,used,unitYes⟩ := (cover x).mpr parts.2
    refine ⟨units,used,(TwoSAT.solve_eq_true_iff_mem _).mpr ?_⟩
    exact mem_TwoSAT.mpr ⟨width used,x,(eval x units).mpr ⟨parts.1,ha,hb,unitYes⟩⟩

def select (base : CNF Nat) (pool : Pool) : Clause Nat → Option (Clause Nat)
  | [a,b,c] =>
    if pairPossible base pool a b then
      if pairPossible base pool a c then
        if pairPossible base pool b c then none else some [b,c]
      else some [a,c]
    else some [a,b]
  | _ => none

private theorem pair_holds {base todo : CNF Nat} {pool : Pool}
    (baseWidth : LocalBinary.Binary base) (unitWidth : ∀ u ∈ pool, LocalBinary.Binary u)
    (cover : Covers pool todo) {a b : Lit} (absent : pairPossible base pool a b = false)
    {x : Nat → Bool} (model : CNF.eval x (base ++ todo) = true) :
    Clause.eval x [a,b] = true := by
  cases av : Literal.eval x a <;> cases bv : Literal.eval x b <;>
    simp only [Clause.eval_cons,Clause.eval_nil,av,bv,Bool.or_false,Bool.false_or,Bool.true_or]
  have impossible := (pairPossible_iff baseWidth unitWidth cover a b).mpr ⟨x,model,av,bv⟩
  simp [absent] at impossible

private theorem select_holds {base todo : CNF Nat} {pool : Pool}
    (baseWidth : LocalBinary.Binary base) (unitWidth : ∀ u ∈ pool, LocalBinary.Binary u)
    (cover : Covers pool todo) {row pair : Clause Nat} (ok : select base pool row = some pair) :
    (pair.length = 2 ∧ pair ⊆ row) ∧
      ∀ x, CNF.eval x (base ++ todo) = true → pair.eval x = true := by
  rcases row with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp only [select,reduceCtorEq] at ok
  cases ab : pairPossible base pool a b
  · simp only [ab,Bool.false_eq_true,ite_false,Option.some.injEq] at ok
    subst pair
    exact ⟨⟨rfl,by simp [List.subset_def]⟩,fun _ => pair_holds baseWidth unitWidth cover ab⟩
  · cases ac : pairPossible base pool a c
    · simp only [ab,ac,ite_true,Bool.false_eq_true,ite_false,Option.some.injEq] at ok
      subst pair
      exact ⟨⟨rfl,by simp [List.subset_def]⟩,fun _ => pair_holds baseWidth unitWidth cover ac⟩
    · cases bc : pairPossible base pool b c
      · simp only [ab,ac,bc,ite_true,Bool.false_eq_true,ite_false,Option.some.injEq] at ok
        subst pair
        exact ⟨⟨rfl,by simp [List.subset_def]⟩,fun _ => pair_holds baseWidth unitWidth cover bc⟩
      · simp [ab,ac,bc] at ok

private theorem lit_majority (l : Lit) (x y z : Nat → Bool) :
    Literal.eval (fun v => BoundaryStates.majority (x v) (y v) (z v)) l =
      BoundaryStates.majority (Literal.eval x l) (Literal.eval y l) (Literal.eval z l) := by
  rcases l with ⟨v,s⟩
  simp only [Literal.eval]
  cases s <;> cases x v <;> cases y v <;> cases z v <;> simp [BoundaryStates.majority]

theorem select_exists {base todo : CNF Nat} {pool : Pool}
    (baseWidth : LocalBinary.Binary base) (unitWidth : ∀ u ∈ pool, LocalBinary.Binary u)
    (cover : Covers pool todo) (closed : MajorityClosed (fun x => CNF.eval x (base ++ todo) = true))
    {row : Clause Nat} (member : row ∈ todo) (exact_ : row.length = 3) :
    ∃ pair, select base pool row = some pair := by
  rcases row with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp at exact_
  cases ab : pairPossible base pool a b
  · exact ⟨[a,b],by simp [select,ab]⟩
  cases ac : pairPossible base pool a c
  · exact ⟨[a,c],by simp [select,ab,ac]⟩
  cases bc : pairPossible base pool b c
  · exact ⟨[b,c],by simp [select,ab,ac,bc]⟩
  obtain ⟨x,mx,xa,xb⟩ := (pairPossible_iff baseWidth unitWidth cover a b).mp ab
  obtain ⟨y,my,ya,yc⟩ := (pairPossible_iff baseWidth unitWidth cover a c).mp ac
  obtain ⟨z,mz,zb,zc⟩ := (pairPossible_iff baseWidth unitWidth cover b c).mp bc
  let mid v := BoundaryStates.majority (x v) (y v) (z v)
  have model : CNF.eval mid (base ++ todo) = true := closed x y z mx my mz
  have rowModel := (CNF.eval_eq_true_iff _ _).mp model _ (List.mem_append_right _ member)
  have noA : Literal.eval mid a = false := by
    rw [show mid = _ from rfl,lit_majority]
    exact majorityFirstSecond _ _ _ _ xa ya
  have noB : Literal.eval mid b = false := by
    rw [show mid = _ from rfl,lit_majority]
    exact majorityFirstThird _ _ _ _ xb zb
  have noC : Literal.eval mid c = false := by
    rw [show mid = _ from rfl,lit_majority]
    exact majoritySecondThird _ _ _ _ yc zc
  simp only [Clause.eval_cons,Clause.eval_nil,noA,noB,noC,Bool.false_or,Bool.false_eq_true] at rowModel

def collect (q : Batch) (pool : Pool) : Option (CNF Nat) :=
  let offered := q.2.map (select q.1 pool)
  if offered.all Option.isSome then some (q.1 ++ offered.map (·.getD [])) else none

theorem collect_sound {q : Batch} {pool : Pool}
    (baseWidth : LocalBinary.Binary q.1) (unitWidth : ∀ u ∈ pool, LocalBinary.Binary u)
    (cover : Covers pool q.2) {g : CNF Nat} (good : collect q pool = some g) :
    LocalBinary.Binary g ∧ (∀ x : Nat → Bool, g.eval x = CNF.eval x (q.1 ++ q.2)) := by
  let offered := q.2.map (select q.1 pool)
  have all : offered.all Option.isSome = true := by
    cases h : offered.all Option.isSome
    · change (if offered.all Option.isSome then some (q.1 ++ offered.map (·.getD [])) else none) = some g at good
      simp [h] at good
    · rfl
  have resolved : q.1 ++ offered.map (·.getD []) = g := by
    change (if offered.all Option.isSome then some (q.1 ++ offered.map (·.getD [])) else none) = some g at good
    simpa [all] using good
  have lookup (r : Clause Nat) (hr : r ∈ q.2) :
      ∃ p, select q.1 pool r = some p := by
    have live := List.all_eq_true.mp all _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    cases c : select q.1 pool r
    · simp [c] at live
    · exact ⟨_,rfl⟩
  have fromPair (p : Clause Nat) (used : p ∈ offered.map (·.getD [])) :
      ∃ r ∈ q.2, select q.1 pool r = some p := by
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
    obtain ⟨pair,chosen⟩ := lookup r hr
    exact ⟨r,hr,by simp [chosen]⟩
  subst g
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with before | after
    · exact baseWidth r before
    · obtain ⟨source,_,step⟩ := fromPair r after
      exact (select_holds baseWidth unitWidth cover step).1.1.le
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [CNF.eval_append,Bool.and_eq_true]
    apply and_congr_right
    intro yes
    rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    constructor
    · intro accepts r hr
      obtain ⟨p,chosen⟩ := lookup r hr
      have used : p ∈ offered.map (·.getD []) :=
        List.mem_map.mpr ⟨some p,List.mem_map.mpr ⟨r,hr,chosen⟩,rfl⟩
      obtain ⟨l,hl,eq⟩ := (Clause.eval_eq_true_iff _ _).mp (accepts p used)
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨l,(select_holds baseWidth unitWidth cover chosen).1.2 hl,eq⟩
    · intro accepts p hp
      obtain ⟨r,_,chosen⟩ := fromPair p hp
      exact (select_holds baseWidth unitWidth cover chosen).2 x
        (by simp [CNF.eval_append,yes,(CNF.eval_eq_true_iff _ _).mpr accepts])

theorem collect_complete {q : Batch} {pool : Pool}
    (baseWidth : LocalBinary.Binary q.1) (unitWidth : ∀ u ∈ pool, LocalBinary.Binary u)
    (cover : Covers pool q.2) (width : ∀ r ∈ q.2, r.length = 3)
    (closed : MajorityClosed (fun x => CNF.eval x (q.1 ++ q.2) = true)) :
    ∃ g, collect q pool = some g := by
  have all : (q.2.map (select q.1 pool)).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro o used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    obtain ⟨p,eq⟩ := select_exists baseWidth unitWidth cover closed hr (width r hr)
    simp [eq]
  exact ⟨q.1 ++ (q.2.map (select q.1 pool)).map (·.getD []),by simp [collect,all]⟩

def summarize (limit : Nat) (q : Batch) : Option (CNF Nat) :=
  (enumerate limit q.2).elim none (collect q)

theorem summarize_sound {limit : Nat} {q : Batch} {g : CNF Nat}
    (width : LocalBinary.Binary q.1) (good : summarize limit q = some g) :
    LocalBinary.Binary g ∧ (∀ x : Nat → Bool, g.eval x = CNF.eval x (q.1 ++ q.2)) := by
  cases found : enumerate limit q.2 with
  | none => simp [summarize,found] at good
  | some pool =>
    have same := enumerate_same limit q.2 found
    subst pool
    exact collect_sound width (choices_binary _) (choices_cover _) (by simpa [summarize,found] using good)

theorem summarize_iff {limit : Nat} {q : Batch} (width : LocalBinary.Binary q.1)
    (ternary : ∀ r ∈ q.2, r.length = 3) (fits : 3^q.2.length ≤ limit) :
    (∃ g, summarize limit q = some g) ↔
      (∃ g : CNF Nat, LocalBinary.Binary g ∧
        ∀ a, GuardedCoreProjection.Projects g (q.1 ++ q.2 : CNF Nat).vars a ↔
          CNF.eval a (q.1 ++ q.2) = true) := by
  refine Iff.trans ?_ (SemanticBinary.exact_binary_iff (q.1 ++ q.2)).symm
  constructor
  · rintro ⟨g,ok⟩
    have exact_ := summarize_sound width ok
    intro a b c ha hb hc
    exact (exact_.2 _).symm.trans (BinaryCoreSummary.widthTwo_majority g exact_.1 a b c
      ((exact_.2 a).trans ha) ((exact_.2 b).trans hb) ((exact_.2 c).trans hc))
  · intro closed
    have obtained := enumerate_fits limit q.2 (fun r hr => (ternary r hr).le) fits
    obtain ⟨g,done⟩ := collect_complete width (choices_binary _) (choices_cover _) ternary closed
    exact ⟨g,by simp [summarize,obtained,done]⟩

end CanonicalResidual.BatchBinary

#print axioms CanonicalResidual.BatchBinary.summarize_sound
#print axioms CanonicalResidual.BatchBinary.summarize_iff
