import ResidualNAEQuadraticSignedBalanceWidePortObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Padding

open Cslib.Logic.PL
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

def admissible (n k c : Nat) : Prop :=
  ∃ j≤k,|2*((c+j:Nat):Int)-((n+k:Nat):Int)|≤1

theorem one_requires (n k : Nat) (h : admissible n k 1) : n-3≤k := by
  obtain ⟨j,jh,fit⟩ := h
  have pair := abs_le.mp fit
  omega

theorem empty_admitted (n k : Nat) (many : n≤k+1) : admissible n k 0 := by
  refine ⟨(n+k)/2,by omega,?_⟩
  apply abs_le.mpr
  omega

theorem exact_count (n c : Nat) (enough : 3≤n) :
    admissible n (n-3) c↔0<c ∧ c<n := by
  constructor
  · rintro ⟨j,jh,fit⟩
    have pair := abs_le.mp fit
    omega
  · rintro ⟨pos,lt⟩
    refine ⟨n-2-c,by omega,?_⟩
    apply abs_le.mpr
    omega

theorem sharp_range (n k : Nat) (enough : 3≤n)
    (exactness : ∀ c≤n,admissible n k c↔0<c ∧ c<n) : n-3≤k ∧ k≤n-2 := by
  have one := (exactness 1 (by omega)).mpr ⟨by decide,by omega⟩
  have low := one_requires n k one
  refine ⟨low,?_⟩
  by_contra h
  have no := (exactness 0 (by omega)).mp (empty_admitted n k (by omega))
  omega

theorem count_agree (r : Vertices) (a b : Nat→Bool) (agree : ∀ l∈r,a l.1=b l.1) :
    r.countP (Literal.eval a)=r.countP (Literal.eval b) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    have tail := ih (fun q qm=>agree q (List.mem_cons_of_mem _ qm))
    have head : l.eval a=l.eval b := by simp [Literal.eval,agree l List.mem_cons_self]
    simp only [List.countP_cons,head,tail]

def helpers (n k : Nat) : Vertices := (List.range k).map fun i=>(n+i,true)

def extend (a : Nat→Bool) (n j x : Nat) : Bool :=
  if x<n then a x else decide (x<n+j)

theorem helper_length (n k : Nat) : (helpers n k).length=k := by simp [helpers]

theorem count_range (k j : Nat) (hj : j≤k) :
    (List.range k).countP (fun x=>decide (x<j))=j := by
  induction k with
  | zero =>
    have eq : j=0 := by omega
    simp [eq]
  | succ k ih =>
    by_cases h : j≤k
    · rw [List.range_succ,List.countP_append,ih h]
      simp [not_lt_of_ge h]
    · have eq : j=k+1 := by omega
      subst j
      have all : ∀ x∈List.range (k+1),decide (x<k+1)=true := by
        intro x xm
        exact decide_eq_true (List.mem_range.mp xm)
      simpa only [List.length_range] using (List.countP_eq_length.mpr all)

theorem helper_count (a : Nat→Bool) (n k j : Nat) (hj : j≤k) :
    (helpers n k).countP (Literal.eval (extend a n j))=j := by
  rw [helpers,List.countP_map]
  have eq : Literal.eval (extend a n j) ∘ (fun i : Nat=>(n+i,true))=fun x=>decide (x<j) := by
    funext x
    have h : ¬n+x<n := by omega
    have le : n+x<n+j↔x<j := by omega
    simp [Function.comp_apply,Literal.eval,extend,h,le]
  rw [eq,count_range k j hj]

theorem row_lower (boundary extra : Vertices) (a : Nat→Bool)
    (one : boundary.countP (Literal.eval a)=1) (fit : |tally a (boundary++extra)|≤1) :
    boundary.length-3≤extra.length := by
  apply one_requires boundary.length extra.length
  refine ⟨extra.countP (Literal.eval a),List.countP_le_length ..,?_⟩
  simpa [tally,List.countP_append,one] using fit

theorem projected_row_exact (r : Vertices) (a : Nat→Bool) (enough : 3≤r.length)
    (scope : ∀ l∈r,l.1<r.length) :
    (∃ b : Nat→Bool,(∀ x<r.length,b x=a x) ∧ |tally b (r++helpers r.length (r.length-3))|≤1)↔
      0<r.countP (Literal.eval a) ∧ r.countP (Literal.eval a)<r.length := by
  rw [←exact_count r.length (r.countP (Literal.eval a)) enough]
  constructor
  · rintro ⟨b,same,fit⟩
    have count := count_agree r b a (fun l lm=>same l.1 (scope l lm))
    refine ⟨(helpers r.length (r.length-3)).countP (Literal.eval b),?_,?_⟩
    · simpa [helper_length] using (List.countP_le_length (l:=helpers r.length (r.length-3)) (p:=Literal.eval b))
    · simpa [tally,List.countP_append,count,helper_length] using fit
  · rintro ⟨j,hj,fit⟩
    let b := extend a r.length j
    have same : ∀ x<r.length,b x=a x := fun x hx=>by simp [b,extend,hx]
    have count := count_agree r b a (fun l lm=>same l.1 (scope l lm))
    have hc := helper_count a r.length (r.length-3) j hj
    exact ⟨b,same,by simpa [tally,List.countP_append,count,helper_length,b,hc] using fit⟩

#print axioms one_requires
#print axioms exact_count
#print axioms sharp_range
#print axioms row_lower
#print axioms projected_row_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Padding
