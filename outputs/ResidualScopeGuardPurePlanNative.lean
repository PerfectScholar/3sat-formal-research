import ResidualScopeGuardPurePlanReduction

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.PurePlans

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Discovered (base pending)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev J := encPair R U
private abbrev K := encPair J U

private theorem original_poly : ComputableInPolyTime (fun p : Nat × Bool => original p.1 p.2)
    (encPair N B) N :=
  binary_add' (binary_mul' (const 4) (fst N B)) ((snd N B).ite (const 3) (const 4))

private theorem cell_poly : ComputableInPolyTime (fun p : Nat × Nat => 4*(3*p.1+p.2))
    (encPair U U) N := by
  have i := unary_to_binary.comp (fst U U)
  have j := unary_to_binary.comp (snd U U)
  exact binary_mul' (const 4) (binary_add' (binary_mul' (const 3) i) j)

private theorem take_poly : ComputableInPolyTime (fun p : Nat × Nat => take p.1 p.2) (encPair U U) N :=
  binary_add' cell_poly (const 5)

private theorem spare_poly : ComputableInPolyTime (fun p : Nat × Nat => spare p.1 p.2) (encPair U U) N :=
  binary_add' cell_poly (const 6)

private theorem pos_poly : ComputableInPolyTime pos N L := (id' (encIn := N)).prod (const true)

private theorem opposite_poly : ComputableInPolyTime oppositeName L N :=
  original_poly.comp ((fst N B).prod (bool_not.comp (snd N B)))

private theorem read_poly : ComputableInPolyTime (fun p : Clause Nat × Nat => read p.1 p.2) J L := by
  simpa only [read,List.getD_eq_getElem?_getD] using listGetDWithInput (fst R U) (snd R U) (0,false)

private theorem variableRow_poly : ComputableInPolyTime variableRow N R := by
  have signed (b : Bool) := pos_poly.comp (original_poly.comp ((id' (encIn := N)).prod (const b)))
  exact cons' (signed true) (cons' (signed false) (const [pos 0]))

private theorem selectRow_poly : ComputableInPolyTime selectRow U R := by
  have atIndex (j : Nat) := pos_poly.comp (take_poly.comp ((id' (encIn := U)).prod (const j)))
  exact cons' (atIndex 0) (cons' (atIndex 1) (cons' (atIndex 2) (const [])))

private theorem checkRow_poly : ComputableInPolyTime
    (fun p : (Clause Nat × Nat) × Nat => checkRow p.1 p.2) K R := by
  have here := (fst J U).snd'.prod (snd J U)
  have address := (fst J U).fst'.prod (snd J U)
  have opposite := opposite_poly.comp (read_poly.comp address)
  exact cons' (pos_poly.comp (take_poly.comp here))
    (cons' (pos_poly.comp opposite) (cons' (pos_poly.comp (spare_poly.comp here)) (const [])))

private theorem block_poly : ComputableInPolyTime block J C := by
  have sub := mapWithInput (f := fun (p : Clause Nat × Nat) j => checkRow p j)
    (const (encIn := J) (encOut := encList U) (List.range 3)) checkRow_poly
  exact cons' (selectRow_poly.comp (snd R U)) sub

theorem encode_poly : ComputableInPolyTime encode C C := by
  have vars : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.map variableRow) C C :=
    (map variableRow_poly).comp (CNF.computableInPolyTime_distinctVars N)
  have rows : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap block) C C :=
    flatMapWithInput (f := fun (_ : CNF Nat) p => block p) (zipIdx R) (block_poly.comp (snd C J))
  exact listAppend' (const header) (listAppend' vars rows)

def promiseCheck (f : CNF Nat) : Bool :=
  f.all (fun r => decide (r.length ≤ 3)) &&
    ((pending f).all (fun r => r.all Prod.snd) && f.all (fun r => r.any Prod.snd))

theorem promiseCheck_exact (f : CNF Nat) : promiseCheck f = true ↔ Promise f := by
  have trueView : (f.all fun r => r.any Prod.snd) = true ↔ f.eval (fun _ => true) = true := by
    simp [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff,List.all_eq_true,List.any_eq_true]
  simp only [promiseCheck,Promise,width,positive,Bool.and_eq_true,trueView,List.all_eq_true,decide_eq_true_eq]

theorem promiseCheck_poly : ComputableInPolyTime promiseCheck C B := by
  have widthTest : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B := by fun_prop
  have current := snd C R
  have first := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3)) id'
    (widthTest.comp current)
  have clauseAll : ComputableInPolyTime (fun r : Clause Nat => r.all Prod.snd) R B :=
    allWithInput (test := fun (_ : Clause Nat) (l : Lit) => l.2) id' (snd R L).snd'
  have clauseAny : ComputableInPolyTime (fun r : Clause Nat => r.any Prod.snd) R B :=
    anyWithInput (test := fun (_ : Clause Nat) (l : Lit) => l.2) id' (snd R L).snd'
  have second := allWithInput (test := fun (_ : CNF Nat) r => r.all Prod.snd)
    (show ComputableInPolyTime pending C C from LocalBinary.start_poly.snd') (clauseAll.comp current)
  have last := allWithInput (test := fun (_ : CNF Nat) r => r.any Prod.snd) id' (clauseAny.comp current)
  exact bool_and' first (bool_and' second last)

def reject : CNF Nat := header ++ [[pos 0,pos 1,pos 2]]

theorem reject_promise : Promise reject := (promiseCheck_exact _).mp (by decide +kernel)

theorem reject_no_plan : ¬ ∃ a, Valid reject a := by
  rintro ⟨a,valid⟩
  have applies := (valid_visible reject_promise.1 reject_promise.2.1 a).mp valid
    [pos 0,pos 1,pos 2] (by decide +kernel)
  have empty : visibleNames reject [pos 0,pos 1,pos 2] = [] := by decide +kernel
  rw [empty] at applies
  obtain ⟨_,hit,_,_⟩ := applies
  exact List.not_mem_nil hit

def reduce (f : CNF Nat) : CNF Nat := if EUThreeSAT.syntaxCheck f then encode f else reject

theorem reduce_promise (f : CNF Nat) : Promise (reduce f) := by
  cases safe : EUThreeSAT.syntaxCheck f <;> simp [reduce,safe,encode_promise,reject_promise]

theorem reduce_exact (f : CNF Nat) : reduce f ∈ PlanLanguage ↔ f ∈ EUThreeSAT := by
  change (Promise (reduce f) ∧ ∃ a, Valid (reduce f) a) ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  rw [and_iff_right (reduce_promise f)]
  cases check : EUThreeSAT.syntaxCheck f
  · have noShape : ¬ f.IsExactThreeDistinct := by
      intro valid
      have t := (EUThreeSAT.syntaxCheck_iff f).mpr valid
      simp [check] at t
    simp [reduce,check,reject_no_plan,noShape]
  · have good := (EUThreeSAT.syntaxCheck_iff f).mp check
    simpa [reduce,check,good] using encode_exact (f := f) (fun r hr => (good r hr).1)

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encode_poly (const reject)

theorem board_width {f : CNF Nat} (small : width f) : ∀ r ∈ board f, r.length ≤ 3 := by
  intro r used
  obtain ⟨c,original,seen⟩ := List.mem_flatMap.mp used
  rcases List.mem_cons.mp seen with rfl | fromPair
  · have length : (choices (pivots f) c).length ≤ c.length := by
      unfold choices
      exact ((List.dedup_sublist _).filter _).length_le.trans
        ((List.length_filter_le ..).trans_eq (List.length_map _))
    simpa only [List.length_map] using length.trans (small c (List.mem_filter.mp original).1)
  · obtain ⟨_,_,pair⟩ := List.mem_flatMap.mp fromPair
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp pair
    exact Nat.le_succ 2

theorem plans_npComplete : NPComplete C PlanLanguage := by
  have lower : NPHard C PlanLanguage :=
    EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩
  have upper : PolyTimeReducible C C PlanLanguage ThreeSAT := by
    refine ⟨fun f => if promiseCheck f then board f else ([[]] : CNF Nat),
      promiseCheck_poly.ite board_poly (const [[]]),?_⟩
    intro f
    change (Promise f ∧ ∃ a, Valid f a) ↔ (if promiseCheck f then board f else [[]]) ∈ ThreeSAT
    cases ok : promiseCheck f
    · have no : ¬Promise f := by
        intro present
        have true_ := (promiseCheck_exact _).mpr present
        simp [ok] at true_
      simp [no,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
    · have present := (promiseCheck_exact _).mp ok
      simp only [ite_true,and_iff_right present]
      change (∃ a, Valid f a) ↔ (∀ r ∈ board f, r.length ≤ 3) ∧ (board f).Satisfiable
      rw [and_iff_right (board_width present.1)]
      exact exists_congr (fun a => (board_exact f a).symm)
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,lower⟩

theorem P_eq_NP_if_plans_decided (decidePlan : CNF Nat → Bool)
    (native : ComputableInPolyTime decidePlan C B)
    (correct : ∀ f, Promise f → (decidePlan f = true ↔ ∃ a, Valid f a)) {X : Type} (enc : X ↪ List Bool) :
    P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨decidePlan ∘ reduce,native.comp reduce_poly,fun f => ?_⟩
    have promised := reduce_promise f
    have spec : (∃ a, Valid (reduce f) a) ↔ f ∈ EUThreeSAT :=
      ((and_iff_right promised : (Promise (reduce f) ∧ ∃ a, Valid (reduce f) a) ↔ _).symm).trans (reduce_exact f)
    exact ((correct (reduce f) promised).trans spec).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Selection.PurePlans
