import ResidualProjectedAffineDeficiencyCore
import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination

/-! Read autarkies from the rational kernel of the signed clause incidence table. -/
namespace CanonicalResidual.SignedKernelAutarky

open Cslib Cslib.Logic.PL Cslib.LinearAlgebra
open scoped BigOperators

set_option maxHeartbeats 4500000

abbrev Problem := CNF Nat × List Nat
abbrev Direction := Nat → ℚ

def signed (z : Direction) (l : Literal Nat) : ℚ := if l.2 then z l.1 else -z l.1

def rowSum (z : Direction) (r : Clause Nat) : ℚ := (r.map (signed z)).sum

def Balanced (f : CNF Nat) (z : Direction) : Prop := ∀ r ∈ f, rowSum z r = 0

private theorem sum_nonpos (xs : List ℚ) (all : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    have head := all x List.mem_cons_self
    have tail := ih (fun y hy => all y (List.mem_cons_of_mem _ hy))
    linarith

private theorem zero_of_nonpos (xs : List ℚ) (all : ∀ x ∈ xs, x ≤ 0) (ge : 0 ≤ xs.sum) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := all a List.mem_cons_self
    have each (x : ℚ) (hx : x ∈ xs) := all x (List.mem_cons_of_mem _ hx)
    have tail := sum_nonpos xs each
    simp only [List.sum_cons] at ge
    intro x hx
    rcases List.mem_cons.mp hx with rfl | later
    · linarith
    · exact ih each (by linarith) x later

theorem positive_literal {r : Clause Nat} {z : Direction} (ge : 0 ≤ rowSum z r)
    (touch : ∃ l ∈ r, z l.1 ≠ 0) : ∃ l ∈ r, 0 < signed z l := by
  by_contra none
  push Not at none
  have all (q : ℚ) (hq : q ∈ r.map (signed z)) : q ≤ 0 := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
    exact none l hl
  obtain ⟨l,hl,hz⟩ := touch
  have zero := zero_of_nonpos _ all ge _ (List.mem_map_of_mem hl)
  exact hz (by rcases l with ⟨v,b⟩; cases b <;> simpa [signed] using zero)

theorem signed_neg (z : Direction) (l : Literal Nat) : signed (-z) l = -signed z l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [signed]

private theorem rowSum_neg (z : Direction) (r : Clause Nat) : rowSum (-z) r = -rowSum z r := by
  unfold rowSum
  induction r with
  | nil => simp
  | cons l r ih => simp only [List.map_cons,List.sum_cons,signed_neg,ih,neg_add]

def active (D : List Direction) (v : Nat) : Prop := ∃ z ∈ D, z v ≠ 0

/-- The union of supports can be assigned without changing any other variable. -/
theorem assign_directions (f : CNF Nat) (D : List Direction) (balanced : ∀ z ∈ D, Balanced f z)
    (a : Nat → Bool) : ∃ b : Nat → Bool, (∀ v, ¬ active D v → b v = a v) ∧
      ∀ r ∈ f, (∃ l ∈ r, active D l.1) →
        (∃ l ∈ r, b l.1 = l.2) ∧ (∃ l ∈ r, b l.1 ≠ l.2) := by
  induction D with
  | nil =>
    refine ⟨a,fun _ _ => rfl,?_⟩
    simp [active]
  | cons z tail ih =>
    have head := balanced z List.mem_cons_self
    obtain ⟨b,same,solved⟩ := ih (fun y hy => balanced y (List.mem_cons_of_mem _ hy))
    let c (v : Nat) := if z v = 0 then b v else decide (0 < z v)
    refine ⟨c,?_,?_⟩
    · intro v unused
      have zero : z v = 0 := by
        by_contra no
        exact unused ⟨z,List.mem_cons_self,no⟩
      have later : ¬ active tail v := fun ⟨y,hy,nonzero⟩ => unused ⟨y,List.mem_cons_of_mem _ hy,nonzero⟩
      simp [c,zero,same v later]
    · intro r hr touched
      by_cases first : ∃ l ∈ r, z l.1 ≠ 0
      · have opposite : ∃ l ∈ r, (-z) l.1 ≠ 0 := by
          obtain ⟨l,hl,hz⟩ := first
          exact ⟨l,hl,by simpa using hz⟩
        obtain ⟨l,hl,pos⟩ := positive_literal (le_of_eq (head r hr).symm) first
        obtain ⟨k,hk,neg⟩ := positive_literal (r := r) (z := -z) (by rw [rowSum_neg,head r hr]; simp) opposite
        rw [signed_neg] at neg
        refine ⟨⟨l,hl,?_⟩,⟨k,hk,?_⟩⟩
        · change (if z l.1 = 0 then b l.1 else decide (0 < z l.1)) = l.2
          cases bit : l.2
          · have below : z l.1 < 0 := by simpa [signed,bit] using pos
            simp [ne_of_lt below,not_lt_of_ge below.le]
          · have above : 0 < z l.1 := by simpa [signed,bit] using pos
            simp [ne_of_gt above,above]
        · change (if z k.1 = 0 then b k.1 else decide (0 < z k.1)) ≠ k.2
          cases bit : k.2
          · have above : 0 < z k.1 := by simpa [signed,bit] using neg
            simp [ne_of_gt above,above]
          · have below : z k.1 < 0 := by simpa [signed,bit] using neg
            simp [ne_of_lt below,not_lt_of_ge below.le]
      · have allZero (l : Literal Nat) (hl : l ∈ r) : z l.1 = 0 := by
          by_contra no
          exact first ⟨l,hl,no⟩
        obtain ⟨l,hl,y,whereAt,hy⟩ := touched
        have rem : active tail l.1 := by
          rcases List.mem_cons.mp whereAt with rfl | later
          · exact False.elim (hy (allZero l hl))
          · exact ⟨y,later,hy⟩
        obtain ⟨⟨p,hp,yes⟩,⟨q,hq,no⟩⟩ := solved r hr ⟨l,hl,rem⟩
        exact ⟨⟨p,hp,by simpa [c,allZero p hp] using yes⟩,⟨q,hq,by simpa [c,allZero q hq] using no⟩⟩

def columns (p : Problem) : List Nat := p.1.distinctVars.filter fun v => !p.2.contains v

def coefficient (l : Literal Nat) (v : Nat) : ℚ := if l.1 = v then signed (fun _ => 1) l else 0

def entry (r : Clause Nat) (v : Nat) : ℚ := (r.map (fun l => coefficient l v)).sum

abbrev table (p : Problem) : RatTable := ⟨p.1.length,(columns p).length,p.1.map fun r => (columns p).map (entry r)⟩

abbrev Vec (p : Problem) := Fin (columns p).length → ℚ

def interpret (p : Problem) (x : Vec p) (v : Nat) : ℚ :=
  ∑ j : Fin (columns p).length, if (columns p)[j.val] = v then x j else 0

theorem interpret_at (p : Problem) (x : Vec p) (i : Fin (columns p).length) :
    interpret p x (columns p)[i.val] = x i := by
  unfold interpret
  have unique : (columns p).Nodup := p.1.nodup_distinctVars.filter _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ apart
    have different : (columns p)[j.val] ≠ (columns p)[i.val] :=
      fun eq => apart (Fin.ext (unique.getElem_inj_iff.mp eq))
    simp [different]
  · simp

theorem interpret_outside (p : Problem) (x : Vec p) {v : Nat} (outside : v ∉ columns p) :
    interpret p x v = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  split
  · rename_i equal
    exact (outside (equal ▸ List.getElem_mem j.isLt)).elim
  · rfl

private theorem coefficient_sum (p : Problem) (x : Vec p) (l : Literal Nat) :
    (∑ j : Fin (columns p).length, coefficient l (columns p)[j.val] * x j) = signed (interpret p x) l := by
  cases b : l.2
  · rw [signed,ite_eq_right (by simp [b]),interpret,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : (columns p)[j.val] = l.1
    · rw [coefficient,ite_eq_left eq.symm,ite_eq_left eq]
      simp [signed,b]
    · rw [coefficient,ite_eq_right (Ne.symm eq),ite_eq_right eq]
      simp
  · rw [signed,ite_eq_left b,interpret]
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : (columns p)[j.val] = l.1
    · rw [coefficient,ite_eq_left eq.symm,ite_eq_left eq]
      simp [signed,b]
    · rw [coefficient,ite_eq_right (Ne.symm eq),ite_eq_right eq]
      simp

theorem dot_rows (p : Problem) (x : Vec p) (r : Clause Nat) :
    (∑ j : Fin (columns p).length, entry r (columns p)[j.val] * x j) = rowSum (interpret p x) r := by
  induction r with
  | nil => simp [entry,rowSum]
  | cons l r ih =>
    have cons_entry (v : Nat) : entry (l :: r) v = coefficient l v + entry r v := rfl
    simp only [cons_entry,add_mul,Finset.sum_add_distrib,coefficient_sum,ih]
    rfl

theorem table_entry (p : Problem) (i : Fin p.1.length) (j : Fin (columns p).length) :
    (table p).toMatrix i j = entry p.1[i.val] (columns p)[j.val] := by
  have read : (p.1.map fun r => (columns p).map (entry r)).getD i.val [] = (columns p).map (entry p.1[i.val]) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),List.getElem_map]
  change ((p.1.map fun r => (columns p).map (entry r)).getD i.val []).getD j.val 0 = _
  rw [read,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using j.isLt),List.getElem_map]

theorem kernel_exact (p : Problem) (x : Vec p) :
    x ∈ LinearMap.ker (table p).toMatrix.mulVecLin ↔ Balanced p.1 (interpret p x) := by
  have atRow (i : Fin p.1.length) : (table p).toMatrix.mulVec x i = rowSum (interpret p x) p.1[i.val] := by
    simp only [Matrix.mulVec,dotProduct]
    exact (Finset.sum_congr rfl (fun j _ => congrArg (· * x j) (table_entry p i j))).trans (dot_rows p x _)
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
  constructor
  · intro zeros r hr
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hr
    exact (atRow ⟨k,hk⟩).symm.trans (zeros ⟨k,hk⟩)
  · intro balanced i
    exact (atRow i).trans (balanced _ (List.getElem_mem i.isLt))

def basis (p : Problem) : List (List ℚ) := ratKernelBasis (table p)

def columnVec (p : Problem) (word : List ℚ) : Vec p := fun j => word.getD j.val 0

theorem span_basis (p : Problem) :
    Submodule.span ℚ (Set.range (fun i : Fin (basis p).length => columnVec p (basis p)[i.val])) =
      LinearMap.ker (table p).toMatrix.mulVecLin :=
  (rationalElim_spec (table p)).2.2.2.2.2.2.2.2.2.2.2.2

theorem basis_balanced {p : Problem} {word : List ℚ} (found : word ∈ basis p) :
    Balanced p.1 (interpret p (columnVec p word)) := by
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem found
  apply (kernel_exact p _).mp
  rw [← span_basis p]
  exact Submodule.subset_span (Set.mem_range_self (⟨k,hk⟩ : Fin (basis p).length))

def marked (p : Problem) : List Nat :=
  let vecs := basis p
  ((columns p).zipIdx.filter fun e => vecs.any (fun word => word.getD e.2 0 != 0)).map Prod.fst

theorem marked_exact (p : Problem) (v : Nat) : v ∈ marked p ↔
    active ((basis p).map (fun word => interpret p (columnVec p word))) v := by
  constructor
  · intro hv
    obtain ⟨⟨w,k⟩,used,same⟩ := List.mem_map.mp hv
    change w = v at same
    subst w
    obtain ⟨slot,someWord⟩ := List.mem_filter.mp used
    obtain ⟨hk,name⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp slot)
    obtain ⟨word,has,nonzero⟩ := List.any_eq_true.mp someWord
    change (columns p)[k]'hk = v at name
    have eq : interpret p (columnVec p word) v = word.getD k 0 := by
      rw [← name]
      exact interpret_at p (columnVec p word) ⟨k,hk⟩
    exact ⟨_,List.mem_map_of_mem has,by simpa [eq] using nonzero⟩
  · rintro ⟨z,seen,nonzero⟩
    obtain ⟨word,has,rfl⟩ := List.mem_map.mp seen
    have vLive : v ∈ columns p := by
      by_contra outside
      exact nonzero (interpret_outside p _ outside)
    obtain ⟨k,hk,name⟩ := List.getElem_of_mem vLive
    have eq : interpret p (columnVec p word) v = word.getD k 0 := name ▸ interpret_at p (columnVec p word) ⟨k,hk⟩
    have slot : (v,k) ∈ (columns p).zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by
      change (columns p)[k]? = some v
      rw [List.getElem?_eq_getElem hk,name])
    exact List.mem_map.mpr ⟨(v,k),List.mem_filter.mpr
      ⟨slot,List.any_eq_true.mpr ⟨word,has,by simpa [eq] using nonzero⟩⟩,rfl⟩

/-- A column is marked exactly when some balanced direction can use it. -/
theorem marked_iff_balanced (p : Problem) (v : Nat) : v ∈ marked p ↔
    ∃ z : Direction, Balanced p.1 z ∧ (∀ w ∉ columns p, z w = 0) ∧ z v ≠ 0 := by
  constructor
  · intro here
    obtain ⟨z,listed,nonzero⟩ := (marked_exact p v).mp here
    obtain ⟨word,has,rfl⟩ := List.mem_map.mp listed
    exact ⟨_,basis_balanced has,fun _ => interpret_outside p _,nonzero⟩
  · rintro ⟨z,balanced,outside,nonzero⟩
    by_contra missing
    have present : v ∈ columns p := by
      by_contra gone
      exact nonzero (outside v gone)
    obtain ⟨k,hk,read⟩ := List.getElem_of_mem present
    let i : Fin (columns p).length := ⟨k,hk⟩
    let x : Vec p := fun j => z (columns p)[j.val]
    have restored : interpret p x = z := by
      funext w
      by_cases known : w ∈ columns p
      · obtain ⟨n,hn,place⟩ := List.getElem_of_mem known
        rw [← place]
        exact interpret_at p x ⟨n,hn⟩
      · exact (interpret_outside p x known).trans (outside w known).symm
    have kernel : x ∈ LinearMap.ker (table p).toMatrix.mulVecLin := (kernel_exact p x).mpr (restored.symm ▸ balanced)
    let projection : Vec p →ₗ[ℚ] ℚ := LinearMap.proj i
    have noBasis : Submodule.span ℚ (Set.range (fun j : Fin (basis p).length => columnVec p (basis p)[j.val])) ≤
        LinearMap.ker projection := Submodule.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      change columnVec p (basis p)[j.val] i = 0
      by_contra nonzeroWord
      apply missing
      apply (marked_exact p v).mpr
      refine ⟨_,List.mem_map_of_mem (List.getElem_mem j.isLt),?_⟩
      rw [← read]
      exact (interpret_at p _ i).symm ▸ nonzeroWord)
    have zero : x i = 0 := noBasis (by rw [span_basis]; exact kernel)
    exact nonzero (by simpa only [x,i,read] using zero)

def erase (p : Problem) : CNF Nat :=
  let support := marked p
  p.1.filter fun c => !(c.any (fun l => support.contains l.1))

theorem erase_projection_exact (p : Problem) (a : Nat → Bool) :
    (erase p).eval a = true ↔ ∃ b : Nat → Bool, p.1.eval b = true ∧ ∀ v ∉ marked p,b v = a v := by
  have touched (r : Clause Nat) : r.any (fun l => (marked p).contains l.1) = true ↔
      ∃ l ∈ r, active ((basis p).map (fun word => interpret p (columnVec p word))) l.1 := by
    simp only [List.any_eq_true,List.contains_iff_mem,marked_exact]
  constructor
  · intro yes
    have valid : ∀ z ∈ (basis p).map (fun word => interpret p (columnVec p word)),Balanced p.1 z := by
      intro z hz
      obtain ⟨word,has,rfl⟩ := List.mem_map.mp hz
      exact basis_balanced has
    obtain ⟨b,agree,assigned⟩ := assign_directions _ _ valid a
    have outside (v : Nat) (notMarked : v ∉ marked p) : b v = a v := agree v (fun h => notMarked ((marked_exact p v).mpr h))
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_),outside⟩
    cases hit : r.any (fun l => (marked p).contains l.1) with
    | true =>
      obtain ⟨l,hl,value⟩ := (assigned r hr ((touched r).mp hit)).1
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,value⟩
    | false =>
      have found : r ∈ erase p := List.mem_filter.mpr ⟨hr,by rw [hit]; rfl⟩
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r found)
      have absent : l.1 ∉ marked p := fun hv => Bool.false_ne_true (hit.symm.trans
        (List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr hv⟩))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(outside _ absent).trans value⟩
  · rintro ⟨b,yes,agree⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨used,kept⟩ := List.mem_filter.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r used)
    have absent : l.1 ∉ marked p := by
      intro hv
      have hit : r.any (fun q => (marked p).contains q.1) = true :=
        List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr hv⟩
      change (!(r.any (fun q => (marked p).contains q.1))) = true at kept
      rw [hit] at kept
      contradiction
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agree _ absent).symm.trans value⟩

theorem erase_sat (p : Problem) : (erase p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,holds⟩
    obtain ⟨b,yes,_⟩ := (erase_projection_exact p a).mp holds
    exact ⟨b,yes⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(erase_projection_exact p a).mpr ⟨a,yes,fun _ _ => rfl⟩⟩

#print axioms assign_directions
#print axioms kernel_exact
#print axioms basis_balanced
#print axioms marked_iff_balanced
#print axioms erase_projection_exact

end CanonicalResidual.SignedKernelAutarky
