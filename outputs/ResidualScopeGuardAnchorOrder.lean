import ResidualScopeGuardAnchorChainNative
import Mathlib.Data.List.Sort

/-! Recover a valid order of a supplied set of signed anchors. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder

open Cslib.Logic.PL
open GuardAnchorChain (Lit Trial links)
open ProjectionWidth.Unate (flip)

def Precedes (base : CNF Nat) (l r : Lit) : Prop :=
  ∀ x, base.eval x = true → l.eval x = true → r.eval x = true

def precedes (base : CNF Nat) (l r : Lit) : Bool := JointPivot.implies (base,[[flip l,r]])

def TotalOn (base : CNF Nat) (pool : Clause Nat) : Prop :=
  ∀ l ∈ pool, ∀ r ∈ pool, Precedes base l r ∨ Precedes base r l

def rank (base : CNF Nat) (pool : Clause Nat) (l : Lit) : Nat := (pool.filter (precedes base l)).length

def ranked (p : Trial) : List (Lit × Nat) := p.2.map fun l => (l,rank p.1 p.2 l)

def order (p : Trial) : Clause Nat :=
  ((ranked p).insertionSort (fun l r => r.2 ≤ l.2)).map Prod.fst

def solve (p : Trial) : Option Bool := GuardAnchorChain.solve (p.1,order (GuardFactor.frame p.1,p.2))

theorem edge_eval (l r : Lit) (a : Nat → Bool) :
    Clause.eval a [flip l,r] = true ↔ (l.eval a = true → r.eval a = true) := by
  cases hl : l.eval a <;> simp [Clause.eval_cons,Clause.eval_nil,ProjectionWidth.Unate.eval_flip,hl]

theorem precedes_exact {base : CNF Nat} (width : ∀ r ∈ base, r.length ≤ 2) (l r : Lit) :
    precedes base l r = true ↔ Precedes base l r := by
  rw [precedes,JointPivot.implies_spec _ _ width]
  simp only [Precedes,CNF.eval_cons,CNF.eval_nil,Bool.and_true,edge_eval]

theorem precedes_trans {base : CNF Nat} {l m r : Lit}
    (lm : Precedes base l m) (mr : Precedes base m r) : Precedes base l r :=
  fun a baseYes yes => mr a baseYes (lm a baseYes yes)

theorem chain_exact (base : CNF Nat) (chain : Clause Nat) :
    (∀ a, base.eval a = true → (links chain).eval a = true) ↔ chain.Pairwise (Precedes base) := by
  induction chain with
  | nil => simp [links]
  | cons l tail ih =>
    cases tail with
    | nil => simp [links]
    | cons r tail =>
      have eq : links (l::r::tail) = [flip l,r] :: links (r::tail) := rfl
      simp only [eq,CNF.eval_cons,Bool.and_eq_true,edge_eval,List.pairwise_cons]
      constructor
      · intro h
        have follows := ih.mp (fun a m => (h a m).2)
        have lr : Precedes base l r := fun a m => (h a m).1
        refine ⟨fun k hk => ?_,List.pairwise_cons.mp follows⟩
        rcases List.mem_cons.mp hk with rfl | seen
        · exact lr
        · exact precedes_trans lr ((List.pairwise_cons.mp follows).1 k seen)
      · rintro ⟨start,rest⟩ a ha
        exact ⟨start r List.mem_cons_self a ha,ih.mpr (List.pairwise_cons.mpr rest) a ha⟩

theorem comparable_of_mem {base : CNF Nat} {chain : Clause Nat} (h : chain.Pairwise (Precedes base))
    {l r : Lit} (hl : l ∈ chain) (hr : r ∈ chain) : Precedes base l r ∨ Precedes base r l := by
  induction chain with
  | nil => simp at hl
  | cons head tail ih =>
    obtain ⟨front,hn⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hl with rfl | left <;> rcases List.mem_cons.mp hr with eq | right
    · subst r
      exact Or.inl (fun _ _ yes => yes)
    · exact Or.inl (front r right)
    · subst r
      exact Or.inr (front l left)
    · exact ih hn left right

theorem order_perm (p : Trial) : (order p).Perm p.2 := by
  have same := (List.perm_insertionSort (fun l r : Lit × Nat => r.2 ≤ l.2) (ranked p)).map Prod.fst
  simpa [order,ranked,List.map_map,Function.comp_def] using same

private theorem rank_strict {base : CNF Nat} (width : ∀ c ∈ base, c.length ≤ 2)
    {pool : Clause Nat} {l r : Lit} (hr : r ∈ pool) (reverse : Precedes base r l)
    (forward : ¬ Precedes base l r) : rank base pool l < rank base pool r := by
  have sub {s : Lit} (h : precedes base l s = true) : precedes base r s = true :=
    (precedes_exact width r s).mpr (precedes_trans reverse ((precedes_exact width l s).mp h))
  have eq : ((pool.filter (precedes base r)).filter (precedes base l)) = pool.filter (precedes base l) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro s _
    cases h : precedes base l s <;> simp [h,sub]
  have own : precedes base r r = true := (precedes_exact width r r).mpr (fun _ _ yes => yes)
  have miss : precedes base l r ≠ true := fun yes => forward ((precedes_exact width l r).mp yes)
  have smaller := (List.length_filter_lt_length_iff_exists
    (p := precedes base l) (l := pool.filter (precedes base r))).mpr ⟨r,List.mem_filter.mpr ⟨hr,own⟩,miss⟩
  rw [eq] at smaller
  exact smaller

theorem ordered_of_total {p : Trial} (width : ∀ c ∈ p.1, c.length ≤ 2) (total : TotalOn p.1 p.2) :
    (order p).Pairwise (Precedes p.1) := by
  let cmp (l r : Lit × Nat) : Prop := r.2 ≤ l.2
  let _ : Std.Total cmp := ⟨fun l r => Nat.le_total r.2 l.2⟩
  let _ : IsTrans _ cmp := ⟨fun _ _ _ h q => Nat.le_trans q h⟩
  have sorted : ((ranked p).insertionSort cmp).Pairwise cmp := List.pairwise_insertionSort cmp _
  have item (l : Lit × Nat) (hl : l ∈ (ranked p).insertionSort cmp) :
      l.1 ∈ p.2 ∧ l.2 = rank p.1 p.2 l.1 := by
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp ((List.mem_insertionSort (r := cmp)).mp hl)
    exact ⟨(congrArg Prod.fst eq) ▸ hx,(congrArg Prod.snd eq).symm.trans (congrArg (rank p.1 p.2) (congrArg Prod.fst eq))⟩
  apply (List.pairwise_map).mpr
  refine sorted.imp_of_mem ?_
  intro l r hl hr comparison
  obtain ⟨lPool,lv⟩ := item l hl
  obtain ⟨rPool,rv⟩ := item r hr
  rcases total l.1 lPool r.1 rPool with good | reverse
  · exact good
  · by_contra no
    have lower := rank_strict width rPool reverse no
    exact (Nat.not_le_of_gt lower) (by simpa only [cmp,lv,rv] using comparison)

theorem order_iff {p : Trial} (width : ∀ c ∈ p.1, c.length ≤ 2) :
    (∀ a, p.1.eval a = true → (links (order p)).eval a = true) ↔ TotalOn p.1 p.2 := by
  rw [chain_exact]
  exact ⟨fun h _ hl _ hr => comparable_of_mem h ((order_perm p).mem_iff.mpr hl) ((order_perm p).mem_iff.mpr hr),
    ordered_of_total width⟩

theorem solve_exact {p : Trial} {b : Bool} (h : solve p = some b) : b = true ↔ p.1.Satisfiable :=
  GuardAnchorChain.solve_exact (p := (p.1,order (GuardFactor.frame p.1,p.2))) h

theorem solve_ready (p : Trial) : (solve p).isSome = true ↔ GuardAnchorChain.covers p = true ∧ TotalOn (GuardFactor.frame p.1) p.2 := by
  let base := GuardFactor.frame p.1
  let q : Trial := (p.1,order (base,p.2))
  have width : ∀ r ∈ base, r.length ≤ 2 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have names : ((order (base,p.2)).map Prod.fst).Perm (p.2.map Prod.fst) := (order_perm (base,p.2)).map _
  have cover (c : Clause Nat) : GuardAnchorChain.hit (q.2.map Prod.fst) c = GuardAnchorChain.hit (p.2.map Prod.fst) c := by
    apply Bool.eq_iff_iff.mpr
    simp only [GuardAnchorChain.hit,List.any_eq_true,List.contains_iff_mem]
    exact exists_congr fun _ => and_congr_right fun _ => names.mem_iff
  change (GuardAnchorChain.solve q).isSome = true ↔ _
  rw [GuardAnchorChain.solve_ready,GuardAnchorChain.admits,Bool.and_eq_true,JointPivot.implies_spec _ _ width]
  have same : GuardAnchorChain.covers q = GuardAnchorChain.covers p := by
    unfold GuardAnchorChain.covers
    change List.all p.1 _ = _
    exact List.all_congr rfl (fun c => by rw [cover])
  rw [same]
  exact and_congr_right fun _ => order_iff (p := (base,p.2)) width

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder
