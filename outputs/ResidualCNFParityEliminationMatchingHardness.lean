import ResidualCNFParityEliminationMatchingControls
import ResidualBinaryBankHullBarrierNative

/-! A triangle selects a literal occurrence; positive binary clauses prohibit opposite selections. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3500000
set_option maxRecDepth 10300

abbrev Slot := Nat × Nat
abbrev Occurrence := Slot × Literal Nat

def support (p : Slot) : List Nat :=
  let x := 3*p.1
  if p.2 = 0 then [x,x+1] else if p.2 = 1 then [x,x+2] else [x+1,x+2]

def row (p q : Slot) : List ParityLiteral := [(support p,true),(support q,true)]

def triangleRows (i : Nat) : ParityCNF := [row (i,0) (i,1),row (i,0) (i,2),row (i,1) (i,2)]

def occurrences (f : CNF Nat) : List Occurrence :=
  f.zipIdx.flatMap fun d => d.1.zipIdx.map fun l => ((d.2,l.2),l.1)

def opposite (p q : Occurrence) : Bool :=
  (decide (p.1.1 < q.1.1) && (p.2.1 == q.2.1)) && (p.2.2 != q.2.2)

def cross (f : CNF Nat) : ParityCNF :=
  let ds := occurrences f
  ds.flatMap fun p => (ds.filter (opposite p)).map fun q => row p.1 q.1

def emit (f : CNF Nat) : ParityCNF :=
  cross f ++ f.zipIdx.flatMap fun d => triangleRows d.2

theorem occurrences_mem {f : CNF Nat} {p : Occurrence} :
    p ∈ occurrences f ↔
      ∃ hi : p.1.1 < f.length, ∃ hj : p.1.2 < (f[p.1.1]).length, f[p.1.1][p.1.2] = p.2 := by
  rcases p with ⟨⟨i,j⟩,l⟩
  constructor
  · intro used
    obtain ⟨⟨d,k⟩,outer,second⟩ := List.mem_flatMap.mp used
    obtain ⟨⟨v,t⟩,inner,eq⟩ := List.mem_map.mp second
    have eq1 := congrArg (fun p : Occurrence => p.1.1) eq
    have eq2 := congrArg (fun p : Occurrence => p.1.2) eq
    have eq3 := congrArg Prod.snd eq
    change k = i at eq1
    change t = j at eq2
    change v = l at eq3
    subst k
    subst t
    subst v
    obtain ⟨hi,atI⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp outer)
    change f[i]'hi = d at atI
    have located : (l,j) ∈ (f[i]).zipIdx := by rw [atI]; exact inner
    obtain ⟨hj,atJ⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp located)
    exact ⟨hi,hj,atJ⟩
  · rintro ⟨hi,hj,eq⟩
    have hd : (f[i],i) ∈ f.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have hl : (f[i][j],j) ∈ (f[i]).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj)
    have used : ((i,j),f[i][j]) ∈ occurrences f :=
      List.mem_flatMap.mpr ⟨_,hd,List.mem_map_of_mem hl⟩
    rwa [eq] at used

theorem cross_mem {f : CNF Nat} {r : List ParityLiteral} :
    r ∈ cross f ↔ ∃ p ∈ occurrences f, ∃ q ∈ occurrences f, opposite p q = true ∧ row p.1 q.1 = r := by
  simp only [cross,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨p,hp,q,⟨hq,h⟩,rfl⟩
    exact ⟨p,hp,q,hq,h,rfl⟩
  · rintro ⟨p,hp,q,hq,h,rfl⟩
    exact ⟨p,hp,q,⟨hq,h⟩,rfl⟩

theorem opposite_exact (p q : Occurrence) :
    opposite p q = true ↔ p.1.1 < q.1.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2 := by
  simp [opposite,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]

theorem emit_shape (f : CNF Nat) : Shape (emit f) := by
  have short (p q : Slot) : (row p q).length ≤ 2 ∧
      ∀ l ∈ row p q,l.1.length ≤ 2 ∧ l.1.Nodup := by
    rcases p with ⟨i,c⟩
    rcases q with ⟨j,d⟩
    by_cases hc : c = 0 <;> by_cases hc1 : c = 1 <;>
      by_cases hd : d = 0 <;> by_cases hd1 : d = 1 <;> simp [row,support,hc,hc1,hd,hd1]
  intro r used
  rcases List.mem_append.mp used with first | second
  · obtain ⟨p,_,q,_,_,rfl⟩ := cross_mem.mp first
    exact short p.1 q.1
  · obtain ⟨d,_,here⟩ := List.mem_flatMap.mp second
    simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl <;> exact short _ _

theorem row_eval (p q : Slot) (a : Potential) :
    parityEval [row p q] a = true ↔ evalSupport (support p) a = true ∨ evalSupport (support q) a = true := by
  simp [row,parityEval,Bool.or_eq_true]

theorem triangle_has_low (a : Potential) (i : Nat) :
    ∃ c : Fin 3, evalSupport (support (i,c.val)) a = false := by
  by_cases first : evalSupport (support (i,0)) a = false
  · exact ⟨0,first⟩
  by_cases second : evalSupport (support (i,1)) a = false
  · exact ⟨1,second⟩
  refine ⟨2,?_⟩
  change evalSupport (support (i,2)) a = false
  cases u : a (3*i) <;> cases v : a (3*i+1) <;> cases w : a (3*i+2) <;>
    simp_all [support,evalSupport,Bool.add_eq_xor]

def vertexCut (pick : Nat → Fin 3) (v : Nat) : Bool :=
  v % 3 == (2-(pick (v/3)).val)

private theorem vertex_at (pick : Nat → Fin 3) (i j : Nat) (small : j < 3) :
    vertexCut pick (3*i+j) = (j == 2-(pick i).val) := by
  have d : (3*i+j)/3 = i := by omega
  have m : (3*i+j)%3 = j := by omega
  simp [vertexCut,d,m]

theorem support_cut (pick : Nat → Fin 3) (i : Nat) (j : Fin 3) :
    evalSupport (support (i,j.val)) (vertexCut pick) = decide (j ≠ pick i) := by
  have atZero : vertexCut pick (3*i) = (0 == 2-(pick i).val) := by
    simpa only [Nat.add_zero] using vertex_at pick i 0 (by decide)
  fin_cases j
  all_goals
    simp [support,evalSupport,Bool.add_eq_xor,atZero,
      vertex_at pick i 1 (by decide),vertex_at pick i 2 (by decide)]
    generalize pick i = j
    fin_cases j <;> decide

def WidthThree (f : CNF Nat) : Prop := ∀ r ∈ f,r.length ≤ 3

theorem width_of_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) : WidthThree f :=
  fun r used => (shape r used).length_eq.le

def UnusedHigh (f : CNF Nat) (a : Potential) : Prop :=
  ∀ (i : Fin f.length) (j : Fin 3), f[i.val].length ≤ j.val →
    evalSupport (support (i.val,j.val)) a = true

theorem emit_forward_width {f : CNF Nat} (width : WidthThree f) (sat : f.Satisfiable) :
    ∃ p : Potential, parityEval (emit f) p = true ∧ UnusedHigh f p := by
  classical
  obtain ⟨a,model⟩ := sat
  have target (i : Fin f.length) : ∃ j : Fin 3,
      j.val < f[i.val].length ∧
        a ((f[i.val]).getD j.val (0,false)).1 = ((f[i.val]).getD j.val (0,false)).2 := by
    have yes := (CNF.eval_eq_true_iff ..).mp model _ (List.getElem_mem i.isLt)
    obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨j,small,eq⟩ := List.mem_iff_getElem.mp used
    have three := width _ (List.getElem_mem i.isLt)
    refine ⟨⟨j,by omega⟩,small,?_⟩
    change a ((f[i.val]).getD j (0,false)).1 = ((f[i.val]).getD j (0,false)).2
    rw [List.getD_eq_getElem _ _ small,eq]
    exact value
  let pick (i : Nat) : Fin 3 := if hi : i < f.length then Classical.choose (target ⟨i,hi⟩) else 0
  have chosen (i : Nat) (hi : i < f.length) :
      (pick i).val < f[i].length ∧
        a ((f[i]).getD (pick i).val (0,false)).1 = ((f[i]).getD (pick i).val (0,false)).2 := by
    simpa [pick,hi] using Classical.choose_spec (target ⟨i,hi⟩)
  have slotSize (p : Occurrence) (used : p ∈ occurrences f) : p.1.2 < 3 := by
    obtain ⟨hi,hj,_⟩ := occurrences_mem.mp used
    have three := width _ (List.getElem_mem hi)
    omega
  have trueLit (p : Occurrence) (used : p ∈ occurrences f) (eq : p.1.2 = (pick p.1.1).val) :
      a p.2.1 = p.2.2 := by
    obtain ⟨hi,hj,lit⟩ := occurrences_mem.mp used
    have evaluated := (chosen p.1.1 hi).2
    rw [← eq,List.getD_eq_getElem _ _ hj,lit] at evaluated
    exact evaluated
  have legal (p q : Slot) (hp : p.2 < 3) (hq : q.2 < 3)
      (separate : ¬ (p.2 = (pick p.1).val ∧ q.2 = (pick q.1).val)) :
      parityEval [row p q] (vertexCut pick) = true := by
    apply (row_eval _ _ _).mpr
    have readP := support_cut pick p.1 ⟨p.2,hp⟩
    have readQ := support_cut pick q.1 ⟨q.2,hq⟩
    change evalSupport (support p) (vertexCut pick) = decide ((⟨p.2,hp⟩ : Fin 3) ≠ pick p.1) at readP
    change evalSupport (support q) (vertexCut pick) = decide ((⟨q.2,hq⟩ : Fin 3) ≠ pick q.1) at readQ
    rw [readP,readQ]
    simp only [decide_eq_true_eq]
    exact not_and_or.mp (fun ⟨left,right⟩ => separate ⟨congrArg Fin.val left,congrArg Fin.val right⟩)
  have unused : UnusedHigh f (vertexCut pick) := by
    intro i j absent
    rw [support_cut]
    exact decide_eq_true fun same =>
      Nat.not_lt_of_ge absent ((congrArg Fin.val same).symm ▸ (chosen i.val i.isLt).1)
  refine ⟨vertexCut pick,?_,unused⟩
  unfold parityEval
  apply List.all_eq_true.mpr
  intro r used
  have hit : parityEval [r] (vertexCut pick) = true := by
    rcases List.mem_append.mp used with across | inside
    · obtain ⟨p,hp,q,hq,denied,rfl⟩ := cross_mem.mp across
      obtain ⟨_,same,signs⟩ := (opposite_exact _ _).mp denied
      exact legal _ _ (slotSize _ hp) (slotSize _ hq) (fun ⟨first,second⟩ =>
        signs ((trueLit _ hp first).symm.trans ((congrArg a same).trans (trueLit _ hq second))))
    · obtain ⟨d,_,localRow⟩ := List.mem_flatMap.mp inside
      simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at localRow
      rcases localRow with rfl | rfl | rfl
      · exact legal (d.2,0) (d.2,1) (by change 0 < 3; decide) (by change 1 < 3; decide)
          (by rintro ⟨x,y⟩; exact (by decide : (0 : Nat) ≠ 1) (x.trans y.symm))
      · exact legal (d.2,0) (d.2,2) (by change 0 < 3; decide) (by change 2 < 3; decide)
          (by rintro ⟨x,y⟩; exact (by decide : (0 : Nat) ≠ 2) (x.trans y.symm))
      · exact legal (d.2,1) (d.2,2) (by change 1 < 3; decide) (by change 2 < 3; decide)
          (by rintro ⟨x,y⟩; exact (by decide : (1 : Nat) ≠ 2) (x.trans y.symm))
  simpa [parityEval] using hit

theorem emit_backward_width {f : CNF Nat}
    (sat : ∃ a, parityEval (emit f) a = true ∧ UnusedHigh f a) : f.Satisfiable := by
  classical
  obtain ⟨a,full,unused⟩ := sat
  have take (i : Fin f.length) : ∃ c : Fin 3, evalSupport (support (i.val,c.val)) a = false :=
    triangle_has_low a i.val
  let pick (i : Fin f.length) : Fin 3 := Classical.choose (take i)
  have picked (i : Fin f.length) := Classical.choose_spec (take i)
  have small (i : Fin f.length) : (pick i).val < f[i.val].length := by
    apply Nat.lt_of_not_ge
    intro absent
    exact Bool.false_ne_true ((picked i).symm.trans (unused i (pick i) absent))
  let lit (i : Fin f.length) : Literal Nat := f[i.val][(pick i).val]'(small i)
  let answer (v : Nat) : Bool := decide (∃ i : Fin f.length, lit i = (v,true))
  have consistent (i j : Fin f.length) (same : (lit i).1 = (lit j).1) : (lit i).2 = (lit j).2 := by
    by_contra different
    have distinct : i ≠ j := fun eq => different (congrArg (fun t => (lit t).2) eq)
    have bad {p q : Fin f.length}
        (order : p.val < q.val) (same : (lit p).1 = (lit q).1) (different : (lit p).2 ≠ (lit q).2) : False := by
      let x : Occurrence := ((p.val,(pick p).val),lit p)
      let y : Occurrence := ((q.val,(pick q).val),lit q)
      have inX : x ∈ occurrences f := occurrences_mem.mpr ⟨p.isLt,small p,rfl⟩
      have inY : y ∈ occurrences f := occurrences_mem.mpr ⟨q.isLt,small q,rfl⟩
      have both : row x.1 y.1 ∈ cross f := cross_mem.mpr
        ⟨x,inX,y,inY,(opposite_exact _ _).mpr ⟨order,same,different⟩,rfl⟩
      have model := List.all_eq_true.mp full _ (List.mem_append_left _ both)
      have one := (row_eval x.1 y.1 a).mp (by simpa [parityEval] using model)
      exact one.elim (fun yes => Bool.false_ne_true ((picked p).symm.trans yes))
        (fun yes => Bool.false_ne_true ((picked q).symm.trans yes))
    have idxDiff : i.val ≠ j.val := fun eq => distinct (Fin.ext eq)
    rcases lt_or_gt_of_ne idxDiff with forward | backward
    · exact bad forward same different
    · exact bad backward same.symm (Ne.symm different)
  refine ⟨answer,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c used
  obtain ⟨i,hi,value⟩ := List.mem_iff_getElem.mp used
  let idx : Fin f.length := ⟨i,hi⟩
  refine (Clause.eval_eq_true_iff ..).mpr ⟨lit idx,?_,?_⟩
  · exact value ▸ List.getElem_mem (small idx)
  · cases bit : (lit idx).2
    · have none : ¬ ∃ j : Fin f.length, lit j = ((lit idx).1,true) := by
        rintro ⟨j,jEq⟩
        have same := congrArg Prod.fst jEq
        have value := consistent j idx same
        simp [jEq,bit] at value
      simp [answer,none]
    · have yes : lit idx = ((lit idx).1,true) := Prod.ext rfl bit
      simp [answer,show ∃ i, lit i = ((lit idx).1,true) from ⟨idx,yes⟩]

theorem emit_forward {f : CNF Nat} (shape : f.IsExactThreeDistinct) (sat : f.Satisfiable) :
    ∃ p : Potential, parityEval (emit f) p = true := by
  obtain ⟨a,yes,_⟩ := emit_forward_width (width_of_exact shape) sat
  exact ⟨a,yes⟩

theorem emit_backward {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (sat : ∃ a, parityEval (emit f) a = true) : f.Satisfiable := by
  obtain ⟨a,yes⟩ := sat
  refine emit_backward_width ⟨a,yes,?_⟩
  intro i j absent
  have three := (shape _ (List.getElem_mem i.isLt)).length_eq
  rw [three] at absent
  exact (Nat.not_lt_of_ge absent j.isLt).elim

theorem emit_exact {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (∃ a,parityEval (emit f) a = true) ↔ f.Satisfiable :=
  ⟨emit_backward shape,emit_forward shape⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness
