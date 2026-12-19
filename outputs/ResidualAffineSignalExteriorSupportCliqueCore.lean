import ResidualAffineSignalExteriorSupportCliquePeelRun

/-! Search the clique core once after peeling. A positive bounded witness is
decisive even without a width promise. A negative bounded search is decisive
when no clique of the next size survives in the same graph. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core

open Cslib Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open Triangle (Edges)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 7500
set_option maxHeartbeats 4900000

def tuples : Nat → Names → List Names
  | 0,_ => [[]]
  | k+1,ns =>
    let tails := tuples k ns
    ns.flatMap fun x => tails.map (x :: ·)

theorem mem_tuples {k : Nat} {ns xs : Names} : xs ∈ tuples k ns ↔ xs.length = k ∧ xs ⊆ ns := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [tuples,List.nil_subset]
  | succ k ih =>
    constructor
    · intro used
      obtain ⟨x,hx,member⟩ := List.mem_flatMap.mp used
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp member
      obtain ⟨size,sub⟩ := ih.mp ht
      exact ⟨by simp [size],fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ hx) (fun found => sub found)⟩
    · rintro ⟨len,sub⟩
      cases xs with
      | nil => simp at len
      | cons x tail =>
        apply List.mem_flatMap.mpr
        refine ⟨x,sub List.mem_cons_self,List.mem_map.mpr ⟨tail,ih.mpr ⟨?_,?_⟩,rfl⟩⟩
        · exact Nat.succ.inj len
        · exact fun y used => sub (List.mem_cons_of_mem _ used)

theorem tuples_count (k : Nat) (ns : Names) : (tuples k ns).length = ns.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have sum (xs : Names) : (xs.flatMap fun x => (tuples k ns).map (x :: ·)).length = xs.length * ns.length ^ k := by
      induction xs with
      | nil => simp
      | cons x rest previous => simp [List.flatMap_cons,List.length_append,List.length_map,ih,previous,Nat.succ_mul,Nat.add_comm]
    exact (sum ns).trans (by rw [pow_succ,Nat.mul_comm])

def bounded : Nat → Names → List Names
  | 0,_ => []
  | k+1,ns => bounded k ns ++ tuples (k+1) ns

theorem mem_bounded {k : Nat} {ns xs : Names} : xs ∈ bounded k ns ↔ xs ≠ [] ∧ xs.length ≤ k ∧ xs ⊆ ns := by
  induction k with
  | zero => cases xs <;> simp [bounded]
  | succ k ih =>
    rw [bounded,List.mem_append,ih,mem_tuples]
    constructor
    · rintro (⟨nonempty,len,sub⟩ | ⟨exact_,sub⟩)
      · exact ⟨nonempty,len.trans (Nat.le_succ _),sub⟩
      · exact ⟨fun empty => by simp [empty] at exact_,exact_.le,sub⟩
    · rintro ⟨nonempty,len,sub⟩
      by_cases exact_ : xs.length = k+1
      · exact .inr ⟨exact_,sub⟩
      · exact .inl ⟨nonempty,by omega,sub⟩

def good (p : Edges × Names) : Bool := (p.2.dedup == p.2) && allClique p

theorem good_exact (p : Edges × Names) : good p = true ↔ p.2.Nodup ∧ IsClique p.1 p.2 := by
  simp only [good,Bool.and_eq_true,beq_iff_eq,List.dedup_eq_self,allClique_exact]

def hit (k : Nat) (q : Graph × Names) : Bool := (bounded k q.2).any fun xs => good (q.1.1,xs) && hitsCheck (q.1.2,xs)

def large (k : Nat) (q : Edges × Names) : Bool := (tuples (k+1) q.2).any fun xs => good (q.1,xs)

theorem hit_exact (k : Nat) (q : Graph × Names) : hit k q = true ↔
    ∃ xs : Names,xs ⊆ q.2 ∧ xs ≠ [] ∧ xs.length ≤ k ∧ xs.Nodup ∧ IsClique q.1.1 xs ∧ Hits q.1.2 xs := by
  simp only [hit,List.any_eq_true,mem_bounded,Bool.and_eq_true,good_exact,hitsCheck_exact]
  constructor
  · rintro ⟨xs,⟨nonempty,count,sub⟩,⟨unique,clique⟩,covered⟩
    exact ⟨xs,sub,nonempty,count,unique,clique,covered⟩
  · rintro ⟨xs,sub,nonempty,count,unique,clique,covered⟩
    exact ⟨xs,⟨nonempty,count,sub⟩,⟨unique,clique⟩,covered⟩

theorem large_exact (k : Nat) (q : Edges × Names) : large k q = true ↔
    ∃ xs : Names,xs.length = k+1 ∧ xs ⊆ q.2 ∧ xs.Nodup ∧ IsClique q.1 xs := by
  simp only [large,List.any_eq_true,mem_tuples,good_exact,and_assoc]

theorem hit_covers {k : Nat} {q : Graph × Names} (yes : hit k q = true) : CoverWithin q.1 q.2 := by
  obtain ⟨xs,sub,nonempty,_,_,clique,covered⟩ := (hit_exact k q).mp yes
  exact ⟨xs,sub,nonempty,clique,covered⟩

theorem cover_hits_if_no_large {k : Nat} {q : Graph × Names} (safe : large k (q.1.1,q.2) ≠ true)
    (covered : CoverWithin q.1 q.2) : hit k q = true := by
  obtain ⟨xs,sub,nonempty,clique,hits⟩ := covered
  let selected := xs.dedup
  have unique := List.nodup_dedup xs
  have inside : selected ⊆ q.2 := fun _ h => sub (List.mem_dedup.mp h)
  have kept : selected ≠ [] := by
    obtain ⟨x,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    have retained : x ∈ selected := List.mem_dedup.mpr used
    exact fun empty => List.not_mem_nil (empty ▸ retained)
  have full : IsClique q.1.1 selected := fun x hx y hy => clique x (List.mem_dedup.mp hx) y (List.mem_dedup.mp hy)
  have count : selected.length ≤ k := by
    by_contra deep
    let head := selected.take (k+1)
    have initial : head.Sublist selected := List.take_sublist _ _
    have size : head.length = k+1 := by simp [head,List.length_take,Nat.min_eq_left (show k+1 ≤ selected.length by omega)]
    exact safe ((large_exact k (q.1.1,q.2)).mpr
      ⟨head,size,fun _ h => inside (initial.subset h),initial.nodup unique,
        fun x hx y hy => full x (initial.subset hx) y (initial.subset hy)⟩)
  refine (hit_exact k q).mpr ⟨selected,inside,kept,count,unique,full,?_⟩
  intro row used
  obtain ⟨x,hx,inSelected⟩ := hits row used
  exact ⟨x,hx,List.mem_dedup.mpr inSelected⟩

def small (k : Nat) (q : Graph × Names) : Option Bool :=
  if hit k q then some true else if large k (q.1.1,q.2) then none else some false

theorem small_exact {k : Nat} {q : Graph × Names} {b : Bool} (found : small k q = some b) :
    b = true ↔ CoverWithin q.1 q.2 := by
  by_cases yes : hit k q = true
  · simp [small,yes] at found
    subst b
    simp [hit_covers yes]
  · by_cases big : large k (q.1.1,q.2) = true
    · simp [small,yes,big] at found
    · simp [small,yes,big] at found
      subst b
      have impossible : ¬ CoverWithin q.1 q.2 := fun covered => yes (cover_hits_if_no_large (q := q) big covered)
      simp [impossible]

theorem small_complete {k : Nat} {q : Graph × Names} (noLarge : large k (q.1.1,q.2) ≠ true) :
    (small k q).isSome = true := by cases outcome : hit k q <;> simp [small,outcome,noLarge]

def finishCore (k : Nat) (g : Graph) (s : Scan) : Option Bool :=
  (CliquePeel.finish s).orElse fun _ => small k (g,s.1)

def decideGraph (k : Nat) (q : Graph × Names) : Option Bool := finishCore k q.1 (close q)

theorem decideGraph_retains {k : Nat} {q : Graph × Names} {b : Bool} (prior : CliquePeel.decideGraph q = some b) :
    decideGraph k q = some b := by simpa [decideGraph,finishCore,CliquePeel.decideGraph] using congrArg (·.orElse fun _ => small k (q.1,(close q).1)) prior

theorem decideGraph_exact {k : Nat} {q : Graph × Names} {b : Bool} (found : decideGraph k q = some b) :
    b = true ↔ CoverWithin q.1 q.2 := by
  cases prior : CliquePeel.decideGraph q with
  | some b' =>
    have eq : b' = b := Option.some.inj ((decideGraph_retains prior).symm.trans found)
    exact eq ▸ CliquePeel.decideGraph_exact prior
  | none =>
    have unrecognized : CliquePeel.finish (close q) = none := prior
    have no : (close q).2 ≠ true := fun yes => by simp [CliquePeel.finish,yes] at unrecognized
    have verdict : small k (q.1,(close q).1) = some b := by simpa [decideGraph,finishCore,unrecognized] using found
    have invariant := iterate_preserves q.1 q.2.length (q.2,false)
    change (false = true ∨ CoverWithin q.1 q.2) ↔ (close q).2 = true ∨ CoverWithin q.1 (close q).1 at invariant
    exact (small_exact verdict).trans (by simpa [no] using invariant.symm)

theorem decideGraph_complete {k : Nat} {q : Graph × Names} (safe : large k (q.1.1,(close q).1) ≠ true) :
    (decideGraph k q).isSome = true := by
  unfold decideGraph finishCore
  cases outcome : CliquePeel.finish (close q) <;> simp [small_complete (q := (q.1,(close q).1)) safe]

def decideWith (k : Nat) (p : Source × Names) : Option Bool := decideGraph k ((edges (p.1.1,p.2),p.1.2),p.2)

def solve (k : Nat) (q : Source) : Option Bool :=
  if fits q.1 then
    if TwoSAT.solve q.1 then if q.2.isEmpty then some true else decideWith k (q,viable q)
    else some false
  else none

theorem solve_exact {k : Nat} {q : Source} {b : Bool} (found : solve k q = some b) : b = true ↔ realizes q := by
  by_cases pass : fits q.1 = true
  · by_cases base : TwoSAT.solve q.1 = true
    · by_cases empty : q.2 = []
      · apply CliquePeel.solve_exact (q := q)
        simpa [solve,CliquePeel.solve,pass,base,empty] using found
      · have thin : ProjectedPins.Binary q.1 := fun r used => of_decide_eq_true (List.all_eq_true.mp pass r used)
        have sat := ((TwoSAT.solve_eq_true_iff q.1).mp base).2
        have answer : decideGraph k (graph q,viable q) = some b := by simpa [solve,pass,base,empty,decideWith,graph] using found
        exact (decideGraph_exact answer).trans (cover_iff_realizes thin sat empty)
    · exact CliquePeel.solve_exact (q := q) (by simpa [solve,CliquePeel.solve,pass,base] using found)
  · simp [solve,pass] at found

theorem solve_retains {k : Nat} {q : Source} {b : Bool} (prior : CliquePeel.solve q = some b) : solve k q = some b := by
  by_cases pass : fits q.1 = true
  · by_cases base : TwoSAT.solve q.1 = true
    · by_cases empty : q.2 = []
      · simpa [solve,CliquePeel.solve,pass,base,empty] using prior
      · apply show (decideGraph k (graph q,viable q)) = some b → solve k q = some b from
          (fun found => by simpa [solve,pass,base,empty,decideWith,graph] using found)
        apply decideGraph_retains
        simpa [CliquePeel.solve,pass,base,empty,CliquePeel.decideWith,graph] using prior
    · simpa [solve,CliquePeel.solve,pass,base] using prior
  · simp [CliquePeel.solve,pass] at prior

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core
