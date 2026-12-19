import ResidualBoundedPivot
import ResidualBinaryFrameSharedProjection
import ResidualPhaseSharedProduct
import ResidualWidthThreeProjection
import CslibFrontier.Computability.Complexity.Problems.TwoSAT

/-! Recognize guards already shared semantically by both cofactors.
Distribute only the remaining factors, after checking the emission budget. -/
namespace CanonicalResidual.SemanticPivotFactor

open Cslib.Logic.PL Cslib.Complexity
open BoundedPivot (Input localRows outsideRows phase)
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open ProjectionWidth.SharedProduct (products products_count in_products product_eval)

set_option maxHeartbeats 4300000
set_option maxRecDepth 21000

abbrev Banks := CNF Nat × CNF Nat
abbrev Plan := CNF Nat × Banks

def thin (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 2))
def withinThree (f : CNF Nat) : Bool := f.all (fun r => decide (r.length ≤ 3))

def splitAgainst (p : Banks) : Banks :=
  let oracle := build p.2
  (p.1.filter (clauseCheck oracle),p.1.filter (fun r => !clauseCheck oracle r))

def factor (p : Banks) : Plan :=
  let l := splitAgainst p
  let r := splitAgainst (p.2,p.1)
  if l.2.isEmpty then (p.1.dedup,[],[])
  else if r.2.isEmpty then (p.2.dedup,[],[])
  else ((l.1 ++ r.1).dedup,l.2.dedup,r.2.dedup)

def emit (plan : Plan) : CNF Nat := plan.1 ++ products plan.2
def price (plan : Plan) : Nat := plan.1.length + plan.2.1.length * plan.2.2.length

theorem emit_length (plan : Plan) : (emit plan).length = price plan := by
  simp only [emit,List.length_append,products_count,price]

theorem thin_exact {f : CNF Nat} : thin f = true ↔ ∀ r ∈ f,r.length ≤ 2 := by
  simp [thin,List.all_eq_true]

theorem withinThree_exact {f : CNF Nat} : withinThree f = true ↔ ∀ r ∈ f,r.length ≤ 3 := by
  simp [withinThree,List.all_eq_true]

theorem split_residual_empty {p : Banks} (source : thin p.1 = true) (other : thin p.2 = true) :
    (splitAgainst p).2 = [] ↔ ∀ a : Nat → Bool,p.2.eval a = true → p.1.eval a = true := by
  rw [splitAgainst,List.filter_eq_nil_iff]
  constructor
  · intro empty a model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have check : clauseCheck (build p.2) r = true := by simpa using empty r used
    exact (clauseCheck_exact (thin_exact.mp other) r (thin_exact.mp source r used)).mp check a model
  · intro follows r used
    have check := (clauseCheck_exact (thin_exact.mp other) r (thin_exact.mp source r used)).mpr
      (fun a model => (CNF.eval_eq_true_iff ..).mp (follows a model) r used)
    simp [check]

private theorem split_cover {p : Banks} {a : Nat → Bool} (origin : thin p.1 = true) (other : thin p.2 = true)
    (model : p.1.eval a = true ∨ p.2.eval a = true) : CNF.eval a (splitAgainst p).1 = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro t used
  obtain ⟨inOrigin,certified⟩ := List.mem_filter.mp used
  exact model.elim (fun yes => (CNF.eval_eq_true_iff ..).mp yes t inOrigin) fun yes =>
    (clauseCheck_exact (thin_exact.mp other) t (thin_exact.mp origin t inOrigin)).mp certified a yes

private theorem split_rebuild {p : Banks} {a : Nat → Bool} (core : CNF.eval a (splitAgainst p).1 = true)
    (rest : CNF.eval a (splitAgainst p).2 = true) : p.1.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro t used
  cases test : clauseCheck (build p.2) t
  · exact (CNF.eval_eq_true_iff ..).mp rest _ (List.mem_filter.mpr ⟨used,by simp [test]⟩)
  · exact (CNF.eval_eq_true_iff ..).mp core _ (List.mem_filter.mpr ⟨used,test⟩)

private theorem products_eval (q : Banks) (a : Nat → Bool) :
    (products q).eval a = true ↔ q.1.eval a = true ∨ q.2.eval a = true := by
  have missed (f : CNF Nat) (no : f.eval a ≠ true) : ∃ r ∈ f,r.eval a = false := by
    by_contra! absent
    exact no ((CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_not_eq_false (absent r hr)))
  constructor
  · intro all
    by_contra! h
    obtain ⟨r,hr,left⟩ := missed q.1 h.1
    obtain ⟨s,hs,right⟩ := missed q.2 h.2
    have hit := (CNF.eval_eq_true_iff ..).mp all _ (in_products.mpr ⟨r,hr,s,hs,rfl⟩)
    simp [product_eval,left,right] at hit
  · intro all
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨u,hu,v,hv,rfl⟩ := in_products.mp used
    rw [product_eval,Bool.or_eq_true]
    exact all.imp (fun h => (CNF.eval_eq_true_iff ..).mp h u hu) (fun h => (CNF.eval_eq_true_iff ..).mp h v hv)

theorem factor_eval {p : Banks} (left : thin p.1 = true) (right : thin p.2 = true) (a : Nat → Bool) :
    (emit (factor p)).eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true := by
  unfold factor
  dsimp only
  by_cases l : (splitAgainst p).2.isEmpty = true
  · have dominates := (split_residual_empty left right).mp (List.isEmpty_iff.mp l)
    simpa [l,emit,products,WidthThreeProjection.dedup_eval] using
      (show p.1.eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true from
        ⟨Or.inl,fun h => h.elim id (dominates a)⟩)
  · by_cases r : (splitAgainst (p.2,p.1)).2.isEmpty = true
    · have dominates := (split_residual_empty (p := (p.2,p.1)) right left).mp (List.isEmpty_iff.mp r)
      simpa [l,r,emit,products,WidthThreeProjection.dedup_eval] using
        (show p.2.eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true from
          ⟨Or.inr,fun h => h.elim (dominates a) id⟩)
    · simp only [l,r,Bool.false_eq_true,ite_false,emit,CNF.eval_append,Bool.and_eq_true,products_eval,
        WidthThreeProjection.dedup_eval]
      constructor
      · rintro ⟨⟨lc,rc⟩,lr | rr⟩
        · exact Or.inl (split_rebuild (p := p) lc lr)
        · exact Or.inr (split_rebuild (p := (p.2,p.1)) rc rr)
      · intro good
        refine ⟨⟨split_cover left right good,split_cover (p := (p.2,p.1)) right left good.symm⟩,?_⟩
        apply good.imp <;> intro model <;> exact (CNF.eval_eq_true_iff ..).mpr
          (fun t used => (CNF.eval_eq_true_iff ..).mp model t (List.mem_filter.mp used).1)

theorem factor_literals (p : Banks) : (emit (factor p)).flatten ⊆ p.1.flatten ++ p.2.flatten := by
  intro l used
  obtain ⟨r,hr,inRow⟩ := List.mem_flatten.mp used
  have original {c : Clause Nat} (seen : c ∈ p.1 ∨ c ∈ p.2) (member : l ∈ c) :
      l ∈ p.1.flatten ++ p.2.flatten := List.mem_append.mpr (seen.imp
        (fun h => List.mem_flatten.mpr ⟨c,h,member⟩) (fun h => List.mem_flatten.mpr ⟨c,h,member⟩))
  unfold factor at hr
  dsimp only at hr
  split at hr
  · simp [emit,products] at hr
    exact original (Or.inl hr) inRow
  · split at hr
    · simp [emit,products] at hr
      exact original (Or.inr hr) inRow
    · rcases List.mem_append.mp hr with shared | new
      · rcases List.mem_append.mp (List.mem_dedup.mp shared) with a | b
        · exact original (Or.inl (List.mem_filter.mp a).1) inRow
        · exact original (Or.inr (List.mem_filter.mp b).1) inRow
      · obtain ⟨u,hu,v,hv,rfl⟩ := in_products.mp new
        rcases List.mem_append.mp (List.mem_dedup.mp inRow) with a | b
        · exact original (Or.inl (List.mem_filter.mp (List.mem_dedup.mp hu)).1) a
        · exact original (Or.inr (List.mem_filter.mp (List.mem_dedup.mp hv)).1) b

def phases (p : Input) : Banks := (phase p false,phase p true)
def checkPhases (p : Input) : Bool := thin (phases p).1 && thin (phases p).2

def tryPlan (p : Input × Plan) : Option (CNF Nat) :=
  if price p.2 < (localRows p.1).length then
    let emitted := emit p.2
    if withinThree emitted then some (outsideRows p.1 ++ emitted) else none
  else none

def tryPivot (p : Input) : Option (CNF Nat) :=
  if checkPhases p then tryPlan (p,factor (phases p)) else none

private theorem tryPivot_spec {p : Input} {g : CNF Nat} (hit : tryPivot p = some g) :
    checkPhases p = true ∧ price (factor (phases p)) < (localRows p).length ∧
      withinThree (emit (factor (phases p))) = true ∧ g = outsideRows p ++ emit (factor (phases p)) := by
  unfold tryPivot at hit
  split at hit
  · rename_i checked
    unfold tryPlan at hit
    dsimp only at hit
    split at hit
    · rename_i budget
      split at hit
      · rename_i width
        exact ⟨checked,budget,width,(Option.some.inj hit).symm⟩
      · contradiction
    · contradiction
  · contradiction

theorem tryPivot_exact {p : Input} {g : CNF Nat} (hit : tryPivot p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Bool,p.1.eval (Function.update a p.2 b) = true := by
  obtain ⟨checked,_,_,rfl⟩ := tryPivot_spec hit
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp checked
  rw [← BoundedPivot.output_exact p a,CNF.eval_append,Bool.and_eq_true,factor_eval left right]
  rw [BoundedPivot.output,CNF.eval_append,Bool.and_eq_true,BoundedPivot.summary_eval,Bool.exists_bool]
  simp only [phases,phase,CNF.eval_restrict]

theorem tryPivot_sat {p : Input} {g : CNF Nat} (hit : tryPivot p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,yes⟩ := (tryPivot_exact hit a).mp model
    exact ⟨_,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(tryPivot_exact hit a).mpr ⟨a p.2,by simpa only [Function.update_eq_self] using model⟩⟩

theorem tryPivot_rows {p : Input} {g : CNF Nat} (hit : tryPivot p = some g) : g.length < p.1.length := by
  obtain ⟨_,budget,_,rfl⟩ := tryPivot_spec hit
  have split : p.1.length = (localRows p).length + (outsideRows p).length := by
    simpa [localRows,outsideRows,PairProjection.localRows,PairProjection.outsideRows,BoundedPivot.endpoints,
      List.countP_eq_length_filter] using
      List.length_eq_countP_add_countP (PairProjection.touches (p.2,p.2)) (l := p.1)
  rw [List.length_append,emit_length]
  omega

theorem tryPivot_width {p : Input} {g : CNF Nat} (hit : tryPivot p = some g)
    (initial : withinThree p.1 = true) : withinThree g = true := by
  obtain ⟨_,_,width,rfl⟩ := tryPivot_spec hit
  apply withinThree_exact.mpr
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact withinThree_exact.mp initial r (List.mem_filter.mp old).1
  · exact withinThree_exact.mp width r new

theorem tryPivot_row_cases {p : Input} {g : CNF Nat} (hit : tryPivot p = some g)
    {r : Clause Nat} (used : r ∈ g) : r ∈ p.1 ∨ r.length ≤ 3 := by
  obtain ⟨_,_,width,rfl⟩ := tryPivot_spec hit
  exact (List.mem_append.mp used).imp (fun h => (List.mem_filter.mp h).1) (withinThree_exact.mp width r)

private theorem phase_literals (p : Input) (b : Bool) : (phase p b).flatten ⊆ p.1.flatten := by
  intro l used
  obtain ⟨r,hr,has⟩ := List.mem_flatten.mp used
  obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
  exact List.mem_flatten.mpr ⟨s,(List.mem_filter.mp hs).1,(List.mem_filter.mp has).1⟩

theorem tryPivot_literals {p : Input} {g : CNF Nat} (hit : tryPivot p = some g) : g.flatten ⊆ p.1.flatten := by
  obtain ⟨_,_,_,rfl⟩ := tryPivot_spec hit
  rw [List.flatten_append]
  intro l hx
  rcases List.mem_append.mp hx with old | emitted
  · obtain ⟨r,hr,has⟩ := List.mem_flatten.mp old
    exact List.mem_flatten.mpr ⟨r,(List.mem_filter.mp hr).1,has⟩
  · exact (List.mem_append.mp (factor_literals _ emitted)).elim (phase_literals p false ·) (phase_literals p true ·)

def pick (f : CNF Nat) : Option (CNF Nat) := f.distinctVars.findSome? (fun x => tryPivot (f,x))
def step (f : CNF Nat) : CNF Nat := (pick f).getD f
def prepare (f : CNF Nat) : CNF Nat := step^[f.length] f

private theorem picked {f g : CNF Nat} (hit : pick f = some g) : ∃ x,tryPivot (f,x) = some g := by
  obtain ⟨_,x,_,_,h,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨x,h⟩

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  unfold step
  cases hit : pick f with
  | none => rfl
  | some g => obtain ⟨_,h⟩ := picked hit; exact tryPivot_sat h

theorem step_rows (f : CNF Nat) : (step f).length ≤ f.length := by
  unfold step
  cases hit : pick f with
  | none => exact le_rfl
  | some g => obtain ⟨_,h⟩ := picked hit; exact (tryPivot_rows h).le

theorem step_literals (f : CNF Nat) : (step f).flatten ⊆ f.flatten := by
  unfold step
  cases hit : pick f with
  | none => exact fun _ used => used
  | some g => obtain ⟨_,h⟩ := picked hit; exact tryPivot_literals h

theorem step_width {f : CNF Nat} (initial : withinThree f = true) : withinThree (step f) = true := by
  unfold step
  cases hit : pick f with
  | none => exact initial
  | some g => obtain ⟨_,h⟩ := picked hit; exact tryPivot_width h initial

theorem step_row_cases {f : CNF Nat} {r : Clause Nat} (used : r ∈ step f) : r ∈ f ∨ r.length ≤ 3 := by
  unfold step at used
  cases hit : pick f with
  | none => exact Or.inl (by simpa only [hit,Option.getD_none] using used)
  | some g =>
    obtain ⟨_,h⟩ := picked hit
    exact tryPivot_row_cases h (by simpa only [hit,Option.getD_some] using used)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have rounds (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sat _).trans ih
  exact rounds f.length

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none := by
  have rounds (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) : pick (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (by omega)
      subst g
      rfl
    | succ n ih =>
      cases h : pick g with
      | none =>
        have fixed : step g = g := by simp [step,h]
        exact (congrArg pick (Function.iterate_fixed fixed (n+1))).trans h
      | some out =>
        obtain ⟨_,used⟩ := picked h
        have smaller : out.length < g.length := tryPivot_rows used
        rw [Function.iterate_succ_apply,show step g = out by simp [step,h]]
        exact ih out (by omega)
  exact rounds f.length f le_rfl

def solve (f : CNF Nat) : Option Bool :=
  if withinThree f then
    let g := prepare f
    if thin g then some (TwoSAT.solve g) else none
  else none

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  unfold solve at hit
  split at hit
  · dsimp only at hit
    split at hit
    · rename_i binary
      rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (thin_exact.mp binary)]
      exact prepare_sat f
    · contradiction
  · contradiction

end CanonicalResidual.SemanticPivotFactor
