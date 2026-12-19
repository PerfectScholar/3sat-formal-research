import ResidualCommonBoundaryRelativeWidth
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.TernaryRecognition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private def key : Key := ((2,true),(3,true))

private def tailRow : Clause Nat := [(0,true),(1,true)]

private def publicName (v : Nat) : Nat := 4 + 3 * v
private def firstWire (i : Nat) : Nat := 5 + 3 * i
private def secondWire (i : Nat) : Nat := 6 + 3 * i

private def readLit (r : Clause Nat) (j : Nat) : Literal Nat := r.getD j (0,false)

private def renameLit (l : Literal Nat) : Literal Nat := (publicName l.1,l.2)

private def block (i : Nat) (r : Clause Nat) : CNF Nat :=
  [[(0,true),(1,true),(firstWire i,true)],
   [(firstWire i,false),renameLit (readLit r 0),(secondWire i,true)],
   [(secondWire i,false),renameLit (readLit r 1),renameLit (readLit r 2)]]

def exterior (f : CNF Nat) : CNF Nat :=
  (List.range f.length).flatMap fun i => block i (f.getD i [])

private def retained (b : CNF Nat) : List Nat := b.vars ++ [0,1]

/-- Auxiliary-free pointwise width-three recognition for one fixed guard and one binary tail. -/
def Recognizes (b : CNF Nat) : Prop :=
  ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ 3) ∧ ∀ a, b.eval a = true →
    (g.eval a = true ↔ (pairRow key).eval a = true ∨ tailRow.eval a = true)

private theorem shape (f : CNF Nat) (h : f.IsExactThreeDistinct)
    (r : Clause Nat) (hr : r ∈ f) :
    ∃ l m n : Literal Nat, r = [l,m,n] ∧ l.1 ≠ m.1 ∧ l.1 ≠ n.1 ∧ m.1 ≠ n.1 :=
  Clause.isExactThreeDistinct_iff.mp (h r hr)

private theorem row_mem (f : CNF Nat) (i : Nat) (hi : i < f.length) : f.getD i [] ∈ f := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem tail_eval (a : Nat → Bool) :
    tailRow.eval a = true ↔ a 0 = true ∨ a 1 = true := by
  simp [tailRow, Literal.eval]

private theorem block_eval (i : Nat) (r : Clause Nat) (a : Nat → Bool) :
    (block i r).eval a = true ↔
      (tailRow.eval a = true ∨ a (firstWire i) = true) ∧
      (a (firstWire i) = false ∨ (renameLit (readLit r 0)).eval a = true ∨
        a (secondWire i) = true) ∧
      (a (secondWire i) = false ∨ (renameLit (readLit r 1)).eval a = true ∨
        (renameLit (readLit r 2)).eval a = true) := by
  simp only [block, CNF.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Bool.or_eq_true, tail_eval]
  simp only [Literal.eval, beq_iff_eq]
  tauto

private theorem exterior_eval (f : CNF Nat) (a : Nat → Bool) :
    (exterior f).eval a = true ↔ ∀ i < f.length, (block i (f.getD i [])).eval a = true := by
  simp only [exterior, CNF.eval_eq_true_iff, List.forall_mem_flatMap, List.mem_range]

theorem exterior_exact (f : CNF Nat) (h : f.IsExactThreeDistinct) :
    (exterior f).IsExactThreeDistinct := by
  intro r hr
  obtain ⟨i,hi,hb⟩ := List.mem_flatMap.mp hr
  obtain ⟨l,m,n,eq,_,_,mn⟩ := shape f h _ (row_mem f i (List.mem_range.mp hi))
  simp only [block,eq,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl | rfl
  · apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_⟩
    simp only [firstWire]
    omega
  · apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_⟩
    simp only [readLit,List.getD_cons_zero,renameLit,publicName,firstWire,secondWire]
    omega
  · apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_⟩
    simp only [readLit,List.getD_cons_succ,List.getD_cons_zero,renameLit,publicName,
      secondWire]
    omega

private theorem guard_fresh (f : CNF Nat) : WidthCriterion.supportedAway key (retained (exterior f)) := by
  have names (v : Nat) (small : v = 2 ∨ v = 3) : v ∉ (exterior f).vars := by
    intro hit
    obtain ⟨l,hl,eq⟩ := List.mem_map.mp hit
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp hl
    obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp hr
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;>
      simp only [renameLit,publicName,firstWire,secondWire] at eq <;> omega
  exact ⟨by simpa [retained,key] using names 2 (.inl rfl),
    by simpa [retained,key] using names 3 (.inr rfl)⟩

private theorem projected_tail (b : CNF Nat) (a : Nat → Bool) :
    GuardedCoreProjection.Projects [tailRow] (retained b) a ↔ tailRow.eval a = true := by
  constructor
  · rintro ⟨w,model,agree⟩
    have h0 := agree 0 (by simp [retained])
    have h1 := agree 1 (by simp [retained])
    simpa only [CNF.eval_eq_true_iff,List.mem_singleton,forall_eq,tail_eval,h0,h1] using model
  · exact fun on => ⟨a,by simpa [CNF.eval_eq_true_iff] using on, fun _ _ => rfl⟩

private def assign (x y : Bool) (pub u v : Nat → Bool) (z : Nat) : Bool :=
  if z = 0 then x else if z = 1 then y else
  if 5 ≤ z ∧ z % 3 = 2 then u ((z - 5) / 3) else
  if 6 ≤ z ∧ z % 3 = 0 then v ((z - 6) / 3) else pub z

@[simp] private theorem assign_zero (x y : Bool) (pub u v : Nat → Bool) :
    assign x y pub u v 0 = x := rfl

@[simp] private theorem assign_one (x y : Bool) (pub u v : Nat → Bool) :
    assign x y pub u v 1 = y := rfl

@[simp] private theorem assign_public (x y : Bool) (pub u v : Nat → Bool) (z : Nat) :
    assign x y pub u v (publicName z) = pub (publicName z) := by
  unfold assign publicName
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split
  · omega
  · rfl

@[simp] private theorem assign_first (x y : Bool) (pub u v : Nat → Bool) (i : Nat) :
    assign x y pub u v (firstWire i) = u i := by
  have index : (firstWire i - 5) / 3 = i := by unfold firstWire; omega
  have rail : 5 ≤ firstWire i ∧ firstWire i % 3 = 2 := by unfold firstWire; omega
  have off0 : firstWire i ≠ 0 := by unfold firstWire; omega
  have off1 : firstWire i ≠ 1 := by unfold firstWire; omega
  simp [assign, off0,off1,rail,index]

@[simp] private theorem assign_second (x y : Bool) (pub u v : Nat → Bool) (i : Nat) :
    assign x y pub u v (secondWire i) = v i := by
  have index : (secondWire i - 6) / 3 = i := by unfold secondWire; omega
  have rail : 6 ≤ secondWire i ∧ secondWire i % 3 = 0 := by unfold secondWire; omega
  have off0 : secondWire i ≠ 0 := by unfold secondWire; omega
  have off1 : secondWire i ≠ 1 := by unfold secondWire; omega
  simp [assign, off0,off1,rail,index]

@[simp] private theorem assign_literal (x y : Bool) (pub u v : Nat → Bool) (l : Literal Nat) :
    (renameLit l).eval (assign x y pub u v) = l.eval (pub ∘ publicName) := by
  simp [renameLit,Literal.eval]

private theorem covered_model (f : CNF Nat) {x y : Bool} {pub u v : Nat → Bool}
    (on : x = true ∨ y = true)
    (middle : ∀ i < f.length, u i = true →
      (readLit (f.getD i []) 0).eval (pub ∘ publicName) = true ∨ v i = true)
    (last : ∀ i < f.length, v i = true →
      (readLit (f.getD i []) 1).eval (pub ∘ publicName) = true ∨
      (readLit (f.getD i []) 2).eval (pub ∘ publicName) = true) :
    (exterior f).eval (assign x y pub u v) = true ∧ tailRow.eval (assign x y pub u v) = true := by
  refine ⟨(exterior_eval ..).mpr ?_, (tail_eval ..).mpr (by simpa using on)⟩
  intro i hi
  apply (block_eval ..).mpr
  simp only [tail_eval,assign_zero,assign_one,assign_first,assign_second,assign_literal]
  exact ⟨.inl on, (u i).eq_false_or_eq_true.elim (fun hu => .inr (middle i hi hu)) Or.inl,
    (v i).eq_false_or_eq_true.elim (fun hv => .inr (last i hi hv)) Or.inl⟩

theorem tail_on_all_bits_free (f : CNF Nat) (z : Nat) (bit : Bool) :
    ∃ a, (exterior f).eval a = true ∧ tailRow.eval a = true ∧ a z = bit := by
  classical
  by_cases z0 : z = 0
  · subst z
    exact ⟨assign bit true (fun _ => false) (fun _ => false) (fun _ => false),
      (covered_model f (.inr rfl) (by simp) (by simp)).1,
      (covered_model f (.inr rfl) (by simp) (by simp)).2,rfl⟩
  by_cases z1 : z = 1
  · subst z
    exact ⟨assign true bit (fun _ => false) (fun _ => false) (fun _ => false),
      (covered_model f (.inl rfl) (by simp) (by simp)).1,
      (covered_model f (.inl rfl) (by simp) (by simp)).2,rfl⟩
  by_cases isU : 5 ≤ z ∧ z % 3 = 2
  · obtain ⟨i,rfl⟩ : ∃ i, z = firstWire i := ⟨(z-5)/3, by unfold firstWire; omega⟩
    let lit := readLit (f.getD i []) 0
    let pub := fun _ : Nat => lit.2
    let u := fun j : Nat => if j = i then bit else false
    obtain ⟨base,tail⟩ := covered_model f (x := true) (y := false)
      (pub := pub) (u := u) (v := fun _ => false) (.inl rfl)
      (by intro j _ hj; by_cases atI : j = i
          · subst j; exact .inl (by simp [pub,lit,Literal.eval])
          · simp [u,atI] at hj) (by simp)
    exact ⟨_,base,tail,by simp [u]⟩
  by_cases isV : 6 ≤ z ∧ z % 3 = 0
  · obtain ⟨i,rfl⟩ : ∃ i, z = secondWire i := ⟨(z-6)/3, by unfold secondWire; omega⟩
    let lit := readLit (f.getD i []) 1
    let pub := fun _ : Nat => lit.2
    let v := fun j : Nat => if j = i then bit else false
    obtain ⟨base,tail⟩ := covered_model f (x := true) (y := false)
      (pub := pub) (u := fun _ => false) (v := v) (.inl rfl) (by simp)
      (by intro j _ hj; by_cases atI : j = i
          · subst j; exact .inl (by simp [pub,lit,Literal.eval])
          · simp [v,atI] at hj)
    exact ⟨_,base,tail,by simp [v]⟩
  obtain ⟨base,tail⟩ := covered_model f (x := true) (y := false)
    (pub := fun _ => bit) (u := fun _ => false) (v := fun _ => false) (.inl rfl)
    (by simp) (by simp)
  exact ⟨_,base,tail,by simp [assign,z0,z1,isU,isV]⟩

private theorem source_row {f : CNF Nat} (wellFormed : f.IsExactThreeDistinct) {r : Clause Nat}
    (hr : r ∈ f) (a : Nat → Bool) :
    r.eval a = true ↔ (readLit r 0).eval a = true ∨ (readLit r 1).eval a = true ∨
      (readLit r 2).eval a = true := by
  obtain ⟨l,m,n,rfl,_⟩ := shape f wellFormed r hr
  simp [readLit]

theorem tail_off_iff_source_sat (f : CNF Nat) (wellFormed : f.IsExactThreeDistinct) :
    (∃ a, (exterior f).eval a = true ∧ tailRow.eval a = false) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model,off⟩
    refine ⟨a ∘ publicName,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨i,hi,hri⟩ := List.mem_iff_getElem.mp hr
    have eq : f.getD i [] = r := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
      exact hri
    obtain ⟨first,middle,last⟩ := (block_eval ..).mp ((exterior_eval ..).mp model i hi)
    simp only [off,Bool.false_eq_true,false_or] at first
    rw [first] at middle
    simp only [Bool.true_eq_false,false_or,eq] at middle
    rw [eq] at last
    apply (source_row wellFormed hr _).mpr
    have renamed (l : Literal Nat) : (renameLit l).eval a = l.eval (a ∘ publicName) := rfl
    simp only [renamed] at middle last
    rcases middle with lit | on
    · exact .inl lit
    · rw [on] at last
      exact .inr (by simpa using last)
  · rintro ⟨a,model⟩
    let pub := fun z : Nat => a ((z - 4) / 3)
    have frame : pub ∘ publicName = a := by
      funext z
      change a ((publicName z - 4) / 3) = a z
      congr 1
      unfold publicName
      omega
    let v := fun i =>
      (readLit (f.getD i []) 1).eval a || (readLit (f.getD i []) 2).eval a
    refine ⟨assign false false pub (fun _ => true) v, (exterior_eval ..).mpr ?_, ?_⟩
    · intro i hi
      let r := f.getD i ([] : Clause Nat)
      have hr := row_mem f i hi
      have valid := (source_row wellFormed hr a).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
      apply (block_eval ..).mpr
      simp only [assign_first,assign_second,assign_literal,frame,Bool.true_eq_false,false_or]
      exact ⟨.inr trivial,by simpa only [v,Bool.or_eq_true] using valid,
        (v i).eq_false_or_eq_true.elim (fun hv => .inr (by simpa only [v,Bool.or_eq_true] using hv)) Or.inl⟩
    · exact Bool.eq_false_iff.mpr (by simp [tail_eval])

theorem recognizes_iff_entails_tail (f : CNF Nat) :
    Recognizes (exterior f) ↔ ∀ a, (exterior f).eval a = true → tailRow.eval a = true := by
  have criterion := RelativeWidth.width_three_iff_relative_units
    (key := key) (base := exterior f) (tail := [tailRow]) (names := retained (exterior f))
    (by decide) (guard_fresh f) (by intro z hz; simp [retained,hz])
  constructor
  · intro hyp
    obtain ⟨u,width,same⟩ := criterion.mp (by simpa only [Recognizes,projected_tail] using hyp)
    have noRows : u = [] := by
      by_contra nonempty
      obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have hr : r ∈ (r :: rs) := by simp
      have thin := (width r hr).1
      have valid (a : Nat → Bool) (model : (exterior f).eval a = true)
          (tail : tailRow.eval a = true) : r.eval a = true :=
        (CNF.eval_eq_true_iff ..).mp ((same a model).mpr ((projected_tail ..).mpr tail)) r hr
      rcases r with _ | ⟨l,_ | ⟨m,ls⟩⟩
      · obtain ⟨a,base,on,_⟩ := tail_on_all_bits_free f 0 true
        simpa using valid a base on
      · obtain ⟨a,base,on,off⟩ := tail_on_all_bits_free f l.1 (!l.2)
        have impossible := valid a base on
        cases flag : l.2 <;> simp [Literal.eval,off,flag] at impossible
      · simp at thin
    intro a model
    apply (projected_tail ..).mp
    exact (same a model).mp (by simp [noRows])
  · intro entails
    exact ⟨[],by simp,fun a h => by simp [entails a h]⟩

theorem recognizes_iff_source_unsat (f : CNF Nat) (wellFormed : f.IsExactThreeDistinct) :
    Recognizes (exterior f) ↔ ¬ f.Satisfiable := by
  rw [recognizes_iff_entails_tail, ← tail_off_iff_source_sat f wellFormed]
  simp only [not_exists, not_and, Bool.not_eq_false]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair U R

attribute [local irreducible] ComputableInPolyTime

private theorem name_poly (offset : Nat) :
    ComputableInPolyTime (fun v : Nat => offset + 3 * v) N N :=
  binary_add' (const offset) (binary_mul' (const 3) id')

private theorem rename_poly : ComputableInPolyTime renameLit L L :=
  (name_poly 4).comp (fst N encBool) |>.prod (snd N encBool)

private theorem block_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => block p.1 p.2) I C := by
  let idx := unary_to_binary.comp (fst U R)
  let u := (name_poly 5).comp idx
  let v := (name_poly 6).comp idx
  let lit := fun j => rename_poly.comp ((EUThreeSAT.computableInPolyTime_literalAt j).comp (snd U R))
  let left := cons' (const (encIn := I) (encOut := L) (0,true))
    (cons' (const (encOut := L) (1,true)) (cons' (u.prod (const true)) (const [])))
  let middle := cons' (u.prod (const false)) (cons' (lit 0) (cons' (v.prod (const true)) (const [])))
  let right := cons' (v.prod (const false)) (cons' (lit 1) (cons' (lit 2) (const [])))
  exact cons' left (cons' middle (cons' right (const [])))

theorem exterior_poly : ComputableInPolyTime exterior C C := by
  let atIndex := listGetDWithInput (fst C U) (snd C U) ([] : Clause Nat)
  have step : ComputableInPolyTime (fun p : CNF Nat × Nat => block p.2 (p.1.getD p.2 []))
      (encPair C U) C := block_poly.comp ((snd C U).prod atIndex)
  exact flatMapWithInput (f := fun f i => block i (f.getD i []))
    (unary_range' (length_list R)) step

def compile (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then exterior f else
    [[(0,true),(1,true),(4,true)],[(0,true),(1,true),(4,false)]]

theorem compile_poly : ComputableInPolyTime compile encCNF encCNF :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite exterior_poly (const _)

theorem compile_exact_guard_free (f : CNF Nat) :
    (compile f).IsExactThreeDistinct ∧ 2 ∉ (compile f).vars ∧ 3 ∉ (compile f).vars := by
  unfold compile
  split
  · rename_i hf
    have fresh := guard_fresh f
    exact ⟨exterior_exact f ((EUThreeSAT.syntaxCheck_iff f).mp hf),
      fun h => fresh.1 (by simp [retained,key,h]),fun h => fresh.2 (by simp [retained,key,h])⟩
  · exact ⟨(EUThreeSAT.syntaxCheck_iff _).mp rfl,by decide,by decide⟩

theorem compile_recognizes_iff (f : CNF Nat) : Recognizes (compile f) ↔ f ∉ EUThreeSAT := by
  by_cases good : EUThreeSAT.syntaxCheck f = true
  · have spec := (EUThreeSAT.syntaxCheck_iff f).mp good
    simpa [compile,good,EUThreeSAT,spec] using recognizes_iff_source_unsat f spec
  · have spec : ¬ f.IsExactThreeDistinct := fun h => good ((EUThreeSAT.syntaxCheck_iff f).mpr h)
    refine ⟨fun _ => fun hf => spec hf.1,fun _ => ⟨[],by simp,?_⟩⟩
    intro a model
    have on : tailRow.eval a = true := by
      simp only [compile,ite_eq_right good,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
        Clause.eval_nil, Bool.and_true,Bool.or_false,Literal.eval, Bool.and_eq_true,
        Bool.or_eq_true,beq_iff_eq] at model
      rw [tail_eval]
      cases value : a 4 <;> simpa [value] using model
    simp [on]

def Recognition : Set (CNF Nat) := {b | Recognizes b}

theorem recognition_coNPHard : coNPHard encCNF Recognition := by
  have reduction : PolyTimeReducible encCNF encCNF EUThreeSATᶜ Recognition := by
    exact ⟨compile,compile_poly,fun f => (compile_recognizes_iff f).symm⟩
  exact EUThreeSAT_npHard.compl.trans reduction

theorem recognition_exact_ternary_poly_implies_P_eq_NP
    (decideRecognition : CNF Nat → Bool)
    (poly : ComputableInPolyTime decideRecognition encCNF encBool)
    (correct : ∀ b, b.IsExactThreeDistinct → 2 ∉ b.vars → 3 ∉ b.vars →
      (decideRecognition b = true ↔ Recognizes b))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have inP : EUThreeSATᶜ ∈ P encCNF := by
    refine ⟨decideRecognition ∘ compile, poly.comp compile_poly,fun f => ?_⟩
    obtain ⟨shape,no2,no3⟩ := compile_exact_guard_free f
    exact (compile_recognizes_iff f).symm.trans (correct (compile f) shape no2 no3).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P (by simpa using compl_mem_P inP) enc

#print axioms exterior_exact
#print axioms tail_on_all_bits_free
#print axioms tail_off_iff_source_sat
#print axioms recognizes_iff_entails_tail
#print axioms recognizes_iff_source_unsat
#print axioms compile_poly
#print axioms compile_exact_guard_free
#print axioms compile_recognizes_iff
#print axioms recognition_coNPHard
#print axioms recognition_exact_ternary_poly_implies_P_eq_NP

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.TernaryRecognition
