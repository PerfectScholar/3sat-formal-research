import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicSpan
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open scoped BigOperators Matrix
open Matrix
set_option maxHeartbeats 3000000

def integerCell (n : Nat) (r : Row) (j : Nat) : Int :=
  if j<n then coeff r j else r.2

def augmentedCell (n : Nat) (rs : Rows) (i j : Nat) : ℚ :=
  if j<n+1 then (integerCell n (rs.getD i ([],0)) j:ℚ) else if j-(n+1)=i then 1 else 0

def augmentedTable (n : Nat) (rs : Rows) : RatTable :=
  ⟨rs.length,n+1+rs.length,(List.range rs.length).map fun i=>
    (List.range (n+1+rs.length)).map fun j=>augmentedCell n rs i j⟩

def reducedTable (n : Nat) (rs : Rows) : RatTable := ratRref (augmentedTable n rs)

abbrev MatrixWide (n : Nat) (rs : Rows) := Matrix (Fin rs.length) (Fin (n+1+rs.length)) ℚ
abbrev MatrixHead (n : Nat) (rs : Rows) := Matrix (Fin rs.length) (Fin (n+1)) ℚ

def whole (n : Nat) (rs : Rows) : MatrixWide n rs := (augmentedTable n rs).toMatrix

def reduced (n : Nat) (rs : Rows) : MatrixWide n rs := (reducedTable n rs).toMatrix

def head {m d : Nat} (M : Matrix (Fin m) (Fin (d+m)) ℚ) : Matrix (Fin m) (Fin d) ℚ :=
  fun i j=>M i (j.castAdd m)

def tail {m d : Nat} (M : Matrix (Fin m) (Fin (d+m)) ℚ) : Matrix (Fin m) (Fin m) ℚ :=
  fun i j=>M i (Fin.natAdd d j)

def source (n : Nat) (rs : Rows) : MatrixHead n rs := head (whole n rs)

theorem whole_entry (n : Nat) (rs : Rows) (i : Fin rs.length) (j : Fin (n+1+rs.length)) :
    whole n rs i j=augmentedCell n rs i.val j.val := by
  change ((augmentedTable n rs).rows.getD i.val []).getD j.val 0=_
  simp only [augmentedTable]
  rw [List.getD_map_range _ [] i.isLt,List.getD_map_range _ 0 j.isLt]

theorem source_entry (n : Nat) (rs : Rows) (i : Fin rs.length) (j : Fin (n+1)) :
    source n rs i j=(integerCell n rs[i.val] j.val:ℚ) := by
  change whole n rs i (j.castAdd rs.length)=_
  rw [whole_entry]
  simp [augmentedCell,j.isLt]

theorem whole_tail (n : Nat) (rs : Rows) (i j : Fin rs.length) :
    tail (whole n rs) i j=if i=j then 1 else 0 := by
  change whole n rs i (Fin.natAdd (n+1) j)=_
  rw [whole_entry]
  have h : ¬n+1+j.val<n+1 := by omega
  simp only [augmentedCell,Fin.val_natAdd,h,ite_false,Nat.add_sub_cancel_left]
  by_cases eq : i=j
  · subst j; simp
  · have ne : j.val≠i.val := fun h=>eq (Fin.ext h.symm)
    simp [eq,ne]

theorem span_eq (n : Nat) (rs : Rows) :
    Submodule.span ℚ (Set.range (reduced n rs))=Submodule.span ℚ (Set.range (whole n rs)) :=
  (rationalElim_spec (augmentedTable n rs)).2.2.2.1

theorem echelon (n : Nat) (rs : Rows) : (reduced n rs).IsReducedRowEchelon :=
  ratRref_isReducedRowEchelon _

theorem head_leading {m d : Nat} {M : Matrix (Fin m) (Fin (d+m)) ℚ} {i : Fin m} {p : Fin d}
    (h : (head M).IsLeadingEntry i p) : M.IsLeadingEntry i (p.castAdd m) := by
  refine ⟨?_,h.2⟩
  intro j lt
  change j.val<p.val at lt
  have jlt : j.val<d := lt.trans p.isLt
  let q : Fin d := ⟨j.val,jlt⟩
  have eq : q.castAdd m=j := Fin.ext rfl
  rw [←eq]
  exact h.1 q lt

theorem integral_combination {m d : Nat} (M : Matrix (Fin m) (Fin (d+m)) ℚ)
    (red : M.IsReducedRowEchelon) (w : Fin d→Int)
    (inSpan : (fun j=>(w j:ℚ))∈Submodule.span ℚ (Set.range (head M))) :
    ∃ c : Fin m→Int,∀ j,(∑ i,(c i:ℚ)*head M i j)=(w j:ℚ) := by
  classical
  obtain ⟨alpha,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp inSpan
  let c : Fin m→Int := fun i=>if h : ∃ p,(head M).IsLeadingEntry i p then w (Classical.choose h) else 0
  have atCol (j : Fin d) : (∑ i,alpha i*head M i j)=(w j:ℚ) := by
    have e := congrFun eq j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
  refine ⟨c,fun j=>?_⟩
  rw [←atCol j]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ∃ p,(head M).IsLeadingEntry i p
  · let p := Classical.choose h
    have lead := head_leading (Classical.choose_spec h)
    have pivot : head M i p=1 := red.eq_one lead
    have alphaEq : alpha i=(w p:ℚ) := by
      have col := atCol p
      rw [Finset.sum_eq_single i] at col
      · simpa [pivot] using col
      · intro q _ neq
        have zero : head M q p=0 := red.eq_zero_of_ne_of_isLeadingEntry neq lead
        simp [zero]
      · simp
    simp only [c,dite_eq_left h]
    rw [alphaEq]
  · have zero : head M i=0 := by
      by_contra nz
      exact h ((Matrix.row_ne_zero_iff_exists_isLeadingEntry).mp nz)
    simp [zero]

theorem head_span (n : Nat) (rs : Rows) (w : Fin (n+1)→ℚ)
    (given : w∈Submodule.span ℚ (Set.range (source n rs))) :
    w∈Submodule.span ℚ (Set.range (head (reduced n rs))) := by
  obtain ⟨alpha,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp given
  let v : Fin (n+1+rs.length)→ℚ := ∑ i,alpha i • whole n rs i
  have inWhole : v∈Submodule.span ℚ (Set.range (whole n rs)) :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨alpha,rfl⟩
  rw [←span_eq] at inWhole
  obtain ⟨beta,rep⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp inWhole
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨beta,?_⟩
  funext j
  have h := congrFun rep (j.castAdd rs.length)
  have e := congrFun eq j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,source,head] at h e ⊢
  dsimp only [v] at h
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  change (∑ i,beta i*reduced n rs i (j.castAdd rs.length))=
    (∑ i,alpha i*whole n rs i (j.castAdd rs.length)) at h
  exact h.trans e

theorem reduced_from_source (n : Nat) (rs : Rows) (i : Fin rs.length) (j : Fin (n+1)) :
    head (reduced n rs) i j=∑ q,tail (reduced n rs) i q*source n rs q j := by
  have inReduced : reduced n rs i∈Submodule.span ℚ (Set.range (reduced n rs)) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [span_eq] at inReduced
  obtain ⟨beta,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp inReduced
  have betaTail (q : Fin rs.length) : beta q=tail (reduced n rs) i q := by
    have e := congrFun eq (Fin.natAdd (n+1) q)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
    change (∑ x,beta x*tail (whole n rs) x q)=tail (reduced n rs) i q at e
    simp only [whole_tail] at e
    simpa using e
  have e := congrFun eq (j.castAdd rs.length)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
  change (∑ q,beta q*source n rs q j)=head (reduced n rs) i j at e
  simp only [betaTail] at e
  exact e.symm

def denominator (n : Nat) (rs : Rows) : Nat := rowDenomProd (reducedTable n rs).rows.flatten

def precision (n : Nat) (rs : Rows) : Nat := (denominator n rs).size

theorem denominator_positive (n : Nat) (rs : Rows) : 0<denominator n rs := rowDenomProd_pos _

theorem precision_positive (n : Nat) (rs : Rows) : 0<precision n rs := by
  have h := Nat.lt_size_self (denominator n rs)
  change denominator n rs<2^(precision n rs) at h
  have p := denominator_positive n rs
  by_contra! zero
  rw [show precision n rs=0 by omega] at h
  simp at h
  omega

theorem reduced_mem_flat (n : Nat) (rs : Rows) (i : Fin rs.length) (j : Fin (n+1+rs.length)) :
    reduced n rs i j∈(reducedTable n rs).rows.flatten := by
  let T := reducedTable n rs
  have wf := rationalElim_wellFormed (augmentedTable n rs)
  change T.WellFormed at wf
  have ilt : i.val<T.rows.length := wf.1.symm ▸ i.isLt
  have rm : T.rows[i.val]∈T.rows := List.getElem_mem ilt
  have jlt : j.val<(T.rows[i.val]).length := (wf.2 _ rm).symm ▸ j.isLt
  have read : reduced n rs i j=T.rows[i.val][j.val] := by
    change (T.rows.getD i.val []).getD j.val 0=_
    rw [List.getD_eq_getElem _ _ ilt,List.getD_eq_getElem _ _ jlt]
  rw [read]
  exact List.mem_flatten.mpr ⟨_,rm,List.getElem_mem jlt⟩

def scaledTail (n : Nat) (rs : Rows) (i q : Fin rs.length) : Int :=
  let v := tail (reduced n rs) i q
  v.num * Int.ofNat (denominator n rs/v.den)

theorem cast_scaledTail (n : Nat) (rs : Rows) (i q : Fin rs.length) :
    (scaledTail n rs i q:ℚ)=(denominator n rs:ℚ)*tail (reduced n rs) i q :=
  cast_clearRow_mem (reduced_mem_flat n rs i (Fin.natAdd (n+1) q))

theorem integer_span_multiplier (n : Nat) (rs : Rows) (w : Fin (n+1)→Int)
    (inSpan : (fun j=>(w j:ℚ))∈Submodule.span ℚ (Set.range (source n rs))) :
    ∃ c : Fin rs.length→Int,∀ j,(∑ i,c i*integerCell n rs[i.val] j.val)=(denominator n rs:Int)*w j := by
  obtain ⟨u,rep⟩ := integral_combination (reduced n rs) (echelon n rs) w (head_span n rs _ inSpan)
  let c : Fin rs.length→Int := fun q=>∑ i,u i*scaledTail n rs i q
  refine ⟨c,fun j=>?_⟩
  have fact : (∑ q,(c q:ℚ)*source n rs q j)=(denominator n rs:ℚ)*(w j:ℚ) := by
    calc
      _ = ∑ q,∑ i,(u i:ℚ)*((denominator n rs:ℚ)*tail (reduced n rs) i q)*source n rs q j := by
        apply Finset.sum_congr rfl
        intro q _
        simp only [c,Int.cast_sum,Int.cast_mul,cast_scaledTail,Finset.sum_mul]
      _ = ∑ i,∑ q,(u i:ℚ)*((denominator n rs:ℚ)*tail (reduced n rs) i q)*source n rs q j :=
        Finset.sum_comm
      _ = (denominator n rs:ℚ)*∑ i,(u i:ℚ)*head (reduced n rs) i j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [reduced_from_source,Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = _ := by rw [rep]
  simp only [source_entry] at fact
  exact_mod_cast fact

#print axioms integral_combination
#print axioms head_span
#print axioms reduced_from_source
#print axioms precision_positive
#print axioms integer_span_multiplier

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Precision



