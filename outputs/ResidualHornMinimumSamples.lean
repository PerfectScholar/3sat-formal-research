import ResidualAffinePositiveHornDefectsNative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A bounded-degree Boolean polynomial is determined, on a Horn model
family, by least models containing its monomials' supports. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open scoped BigOperators

set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

abbrev Names := List Nat
abbrev Terms := List Names
abbrev Mixed := Equations × CNF Nat

def pins (xs : Names) : CNF Nat := xs.map fun v => [(v,true)]

def branch (f : CNF Nat) (xs : Names) : CNF Nat := f ++ pins xs

theorem branch_exact (f : CNF Nat) (xs : Names) (a : Assignment) :
    (branch f xs).eval a = true ↔ f.eval a = true ∧ xs.all a = true := by
  rw [branch,CNF.eval_append,Bool.and_eq_true]
  simp [pins,CNF.eval_eq_true_iff,Clause.eval_cons,List.all_eq_true,Literal.eval]

theorem branch_horn {f : CNF Nat} (horn : f.IsHorn) (xs : Names) : (branch f xs).IsHorn := by
  intro c hc
  rcases List.mem_append.mp hc with before | added
  · exact horn c before
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp added
    simp [Clause.IsHorn]

def least (f : CNF Nat) (xs : Names) : Assignment := HornSAT.assignment (branch f xs)

private theorem least_model {f : CNF Nat} (horn : f.IsHorn) {t : Names} {a : Assignment}
    (model : f.eval a = true) (pinsTrue : t.all a = true) :
    (branch f t).eval (least f t) = true :=
  HornSAT.eval_assignment_of_satisfiable (branch_horn horn t)
    ⟨a,(branch_exact ..).mpr ⟨model,pinsTrue⟩⟩

private theorem least_below {f : CNF Nat} (horn : f.IsHorn) {t : Names} {a : Assignment}
    (model : f.eval a = true) (pinsTrue : t.all a = true) (v : Nat) :
    least f t v ≤ a v :=
  HornSAT.assignment_le_of_eval (branch_horn horn t) ((branch_exact ..).mpr ⟨model,pinsTrue⟩) v

private theorem term_mono {t : Names} {a b : Assignment} (above : ∀ v, a v ≤ b v)
    (yes : t.all a = true) : t.all b = true := by
  apply List.all_eq_true.mpr
  intro v hv
  have k := above v
  rw [List.all_eq_true.mp yes v hv] at k
  cases h : b v with
  | true => rfl
  | false => exact ((by decide : ¬ (true : Bool) ≤ false) (h ▸ k)).elim

def value (terms : Terms) (a : Assignment) : Bool := (terms.map fun t => t.all a).sum

private def mask (terms : Terms) (a : Assignment) : Finset (Fin terms.length) :=
  Finset.univ.filter fun i => terms[i].all a = true

private theorem mask_mem {terms : Terms} {a : Assignment} {i : Fin terms.length} :
    i ∈ mask terms a ↔ terms[i].all a = true := by simp [mask]

private theorem mask_mono (terms : Terms) {a b : Assignment} (above : ∀ v,a v ≤ b v) :
    mask terms a ⊆ mask terms b := fun _ h => mask_mem.mpr (term_mono above (mask_mem.mp h))

private theorem value_mask (terms : Terms) (a : Assignment) :
    value terms a = ∑ _i ∈ mask terms a, (1 : Bool) := by
  rw [mask,Finset.sum_filter]
  have vals : terms.map (fun t => t.all a) =
      List.ofFn (fun i : Fin terms.length => terms[i].all a) := by
    conv_lhs => rw [← (List.ofFn_getElem (xs := terms)),List.map_ofFn]
    rfl
  rw [value,vals,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  cases terms[i].all a <;> rfl

private theorem zeta_zero {I : Type} [DecidableEq I] (keys : Finset (Finset I))
    (weights : Finset I → Bool)
    (vanishes : ∀ s ∈ keys, (∑ t ∈ keys.filter (fun t => t ⊆ s),weights t) = 0) :
    (∑ s ∈ keys, weights s) = 0 := by
  have term (s : Finset I) : s ∈ keys → weights s = 0 := by
    induction s using Finset.strongInductionOn
    rename_i s ih
    intro hs
    let below := keys.filter (fun t => t ⊆ s)
    have member : s ∈ below := Finset.mem_filter.mpr ⟨hs,Finset.Subset.rfl⟩
    have others : (∑ t ∈ below.erase s,weights t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      obtain ⟨neq,seen⟩ := Finset.mem_erase.mp ht
      obtain ⟨inKeys,sub⟩ := Finset.mem_filter.mp seen
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩) inKeys
    have all := vanishes s hs
    change (∑ t ∈ below, weights t) = 0 at all
    rw [← Finset.sum_erase_add below weights member,others,zero_add] at all
    exact all
  exact Finset.sum_eq_zero term

/-- If a polynomial is nonzero on a Horn model, one of its own monomials
gives a set of pins whose least Horn model still has nonzero evaluation. -/
theorem minimum_samples {f : CNF Nat} (horn : f.IsHorn) {terms : Terms}
    {a : Assignment} (model : f.eval a = true) (nonzero : value terms a = true) :
    ∃ t ∈ terms, (branch f t).eval (least f t) = true ∧ value terms (least f t) = true := by
  classical
  by_contra no
  let active := mask terms a
  let v (i : Fin terms.length) := least f terms[i]
  let key (i : Fin terms.length) := mask terms (v i)
  let keys := active.image key
  let weight (s : Finset (Fin terms.length)) := ∑ i ∈ active.filter (fun i => key i = s), (1 : Bool)
  have valid (i : Fin terms.length) (hi : i ∈ active) :
      f.eval (v i) = true ∧ terms[i].all (v i) = true :=
    (branch_exact ..).mp (least_model horn model (mask_mem.mp hi))
  have liveKey (i : Fin terms.length) (hi : i ∈ active) : key i ⊆ active :=
    mask_mono terms (least_below horn model (mask_mem.mp hi))
  have below {i j : Fin terms.length} (hi : i ∈ active) (hj : j ∈ active) :
      key i ⊆ key j ↔ i ∈ key j := by
    constructor
    · intro sub
      exact sub (mask_mem.mpr (valid i hi).2)
    · intro occurs
      exact mask_mono terms (least_below horn (valid j hj).1 (mask_mem.mp occurs))
  have summed (j : Fin terms.length) (hj : j ∈ active) :
      (∑ s ∈ keys.filter (fun s => s ⊆ key j), weight s) =
        ∑ i ∈ key j, (1 : Bool) := by
    rw [Finset.sum_fiberwise_eq_sum_filter active (keys.filter (fun s => s ⊆ key j)) key
      (fun _ => (1 : Bool))]
    congr 1
    ext i
    constructor
    · intro seen
      obtain ⟨hi,contains⟩ := Finset.mem_filter.mp seen
      exact (below hi hj).mp (Finset.mem_filter.mp contains).2
    · intro hi
      have available := liveKey j hj hi
      exact Finset.mem_filter.mpr ⟨available,Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i,available,rfl⟩,(below available hj).mpr hi⟩⟩
  have zero : ∑ s ∈ keys, weight s = 0 := by
    apply zeta_zero
    intro s hs
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hs
    rw [summed j hj,← value_mask]
    apply Bool.eq_false_iff.mpr
    intro yes
    exact no ⟨terms[j],List.getElem_mem j.isLt,least_model horn model (mask_mem.mp hj),yes⟩
  have mapped (i : Fin terms.length) (hi : i ∈ active) : key i ∈ keys :=
    Finset.mem_image.mpr ⟨i,hi,rfl⟩
  have total := Finset.sum_fiberwise_of_maps_to mapped (fun _ => (1 : Bool))
  change (∑ s ∈ keys,weight s) = ∑ i ∈ active,(1 : Bool) at total
  rw [value_mask,← total,zero] at nonzero
  contradiction

private def rowTerms (e : Eqn) : Terms :=
  (if e.rhs then [] else [[]]) ++ e.vars.map fun v => [v]

private def product (xs ys : Terms) : Terms :=
  xs.flatMap fun x => ys.map fun y => x ++ y

private def boardTerms : Equations → Terms
  | [] => [[]]
  | e :: es => product (rowTerms e) (boardTerms es)

private theorem row_value (e : Eqn) (a : Assignment) :
    value (rowTerms e) a = true ↔ e.Holds a := by
  unfold rowTerms value AffineEquation.Holds
  simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,List.all_cons,
    List.all_nil,Bool.and_true]
  generalize (List.map a e.vars).sum = z
  cases e.rhs <;> cases z <;> simp [Bool.zero_eq_false,Bool.add_eq_xor]

private theorem value_product (xs ys : Terms) (a : Assignment) :
    value (product xs ys) a = value xs a * value ys a := by
  have one (x : Names) : value (ys.map fun y => x ++ y) a = x.all a * value ys a := by
    induction ys with
    | nil => simp [value,Bool.mul_eq_and,Bool.zero_eq_false]
    | cons y ys ih =>
      simp only [value,List.map_cons,List.sum_cons] at ih ⊢
      rw [List.all_append,← Bool.mul_eq_and,ih,mul_add]
  induction xs with
  | nil => simp [product,value,Bool.mul_eq_and,Bool.zero_eq_false]
  | cons x xs ih =>
    have expanded : product (x::xs) ys = (ys.map fun y => x ++ y) ++ product xs ys := rfl
    rw [expanded]
    have split : value ((ys.map fun y => x ++ y) ++ product xs ys) a =
        value (ys.map fun y => x ++ y) a + value (product xs ys) a := by simp [value]
    rw [split,one,ih]
    simp only [value,List.map_cons,List.sum_cons,add_mul]

private theorem board_value (F : Equations) (a : Assignment) :
    value (boardTerms F) a = true ↔ F.Holds a := by
  induction F with
  | nil => simp [boardTerms,value,AffineSystem.Holds,Bool.zero_eq_false]
  | cons e es ih =>
    simp only [boardTerms,value_product,Bool.mul_eq_and,Bool.and_eq_true,row_value,ih,
      AffineSystem.Holds,List.forall_mem_cons]

private theorem term_scope (F : Equations) {t : Names} (ht : t ∈ boardTerms F) :
    t.length ≤ F.length ∧ t ⊆ XORSAT.labels F := by
  induction F generalizing t with
  | nil =>
    have eq : t = [] := List.mem_singleton.mp ht
    subst t
    simp
  | cons e es ih =>
    change t ∈ (rowTerms e).flatMap (fun x => (boardTerms es).map fun y => x ++ y) at ht
    obtain ⟨x,hx,hout⟩ := List.mem_flatMap.mp ht
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hout
    subst t
    obtain ⟨yl,ys⟩ := ih hy
    have xSmall : x.length ≤ 1 ∧ x ⊆ e.vars := by
      change x ∈ (if e.rhs then [] else [[]]) ++ e.vars.map (fun v => [v]) at hx
      rcases List.mem_append.mp hx with c | v
      · cases h : e.rhs
        · have eq : x = [] := by simpa [h] using c
          subst x
          simp
        · simp [h] at c
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp v
        exact ⟨by simp,by simpa using hv⟩
    refine ⟨by simp only [List.length_append,List.length_cons]; omega,?_⟩
    intro v member
    rcases List.mem_append.mp member with left | right
    · exact XORSAT.mem_labels.mpr ⟨e,List.mem_cons_self,xSmall.2 left⟩
    · obtain ⟨row,hr,seen⟩ := XORSAT.mem_labels.mp (ys right)
      exact XORSAT.mem_labels.mpr ⟨row,List.mem_cons_of_mem _ hr,seen⟩

theorem seed_bound {p : Mixed} (horn : p.2.IsHorn)
    (model : ∃ a : Assignment,p.1.Holds a ∧ p.2.eval a = true) :
    ∃ t : Names, t.length ≤ p.1.length ∧ t ⊆ XORSAT.labels p.1 ∧
      (branch p.2 t).eval (least p.2 t) = true ∧ p.1.Holds (least p.2 t) := by
  obtain ⟨a,board,h⟩ := model
  obtain ⟨t,ht,consistent,yes⟩ := minimum_samples horn h ((board_value ..).mpr board)
  exact ⟨t,(term_scope p.1 ht).1,(term_scope p.1 ht).2,consistent,(board_value ..).mp yes⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples
