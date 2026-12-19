import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbit

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity
open scoped BigOperators
set_option maxHeartbeats 3000000

def spanRow (n : Nat) (ps : Points) (p : Point) (j : Nat) : Row :=
  (ps.map (fun q=>augCell n q j),augCell n p j)

theorem span_row_coeff (n : Nat) (ps : Points) (p : Point) (j : Nat) (i : Fin ps.length) :
    coeff (spanRow n ps p j) i.val=augCell n ps[i.val] j := by
  have hi : i.val<(ps.map (fun q=>augCell n q j)).length := by simp
  change (ps.map (fun q=>augCell n q j)).getD i.val 0=_
  rw [List.getD_eq_getElem _ _ hi,List.getElem_map]

theorem rational_row_eval (n : Nat) (ps : Points) (p : Point) (j : Nat) (z : Nat→ℚ) :
    rationalValue ps.length (spanRow n ps p j) z=∑ i : Fin ps.length,(augCell n ps[i.val] j:ℚ)*z i.val := by
  rw [rationalValue,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [span_row_coeff]

theorem integer_row_eval (n : Nat) (ps : Points) (p : Point) (j : Nat) (z : Nat→Int) :
    value ps.length (spanRow n ps p j) z=∑ i : Fin ps.length,augCell n ps[i.val] j*z i.val := by
  rw [value,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [span_row_coeff]

theorem rational_span_exact (n : Nat) (ps : Points) (p : Point) :
    rationalCheck ps.length (spanRows n ps p)=true↔augVec ℚ n p∈qSpan n ps := by
  rw [rational_check_exact]
  constructor
  · rintro ⟨z,fit⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
    refine ⟨fun i=>z i.val,?_⟩
    funext j
    have h := fit (spanRow n ps p j.val) (List.mem_map_of_mem (List.mem_range.mpr j.isLt))
    rw [rational_row_eval] at h
    simpa [augVec,spanRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using h
  · intro fit
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp fit
    let z := fun i=>if h : i<ps.length then c ⟨i,h⟩ else 0
    refine ⟨z,fun r rm=>?_⟩
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp rm
    let k : Fin (n+1) := ⟨j,List.mem_range.mp jm⟩
    have h := congrFun eq k
    change rationalValue ps.length (spanRow n ps p j) z=(augCell n p j:ℚ)
    rw [rational_row_eval]
    simpa [z,augVec,spanRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,k] using h

theorem modular_span_exact (n m : Nat) (ps : Points) (p : Point) (pos : 0<m) :
    solve ps.length (m:Int) (spanRows n ps p)=true↔augVec (ZMod m) n p∈mSpan n m ps := by
  rw [solve_exact _ _ _ (by exact_mod_cast pos)]
  constructor
  · rintro ⟨z,fit⟩
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
    refine ⟨fun i=>z i.val,?_⟩
    funext j
    have h : Int.ModEq (m:Int) (value ps.length (spanRow n ps p j.val) z) (augCell n p j.val) :=
      fit _ (List.mem_map_of_mem (List.mem_range.mpr j.isLt))
    have e := (ZMod.intCast_eq_intCast_iff _ _ m).mpr h
    rw [integer_row_eval] at e
    simpa [augVec,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,mul_comm] using e
  · intro fit
    obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp fit
    let z := fun i=>if h : i<ps.length then c ⟨i,h⟩ else 0
    refine ⟨z,fun r rm=>?_⟩
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp rm
    let k : Fin (n+1) := ⟨j,List.mem_range.mp jm⟩
    have h := congrFun eq k
    change Int.ModEq (m:Int) (value ps.length (spanRow n ps p j) z) (augCell n p j)
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    rw [integer_row_eval]
    simpa [z,augVec,Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_sum,Int.cast_mul,mul_comm,k] using h

def knownTest (n m : Nat) (ps : Points) (p : Point) : Bool :=
  let rs := spanRows n ps p
  rationalCheck ps.length rs && solve ps.length (m:Int) rs

theorem known_test_exact (n m : Nat) (ps : Points) (p : Point) (pos : 0<m) :
    knownTest n m ps p=true↔Known n m ps p := by
  rw [knownTest,Bool.and_eq_true,rational_span_exact,modular_span_exact _ _ _ _ pos]
  rfl

def retain (n m : Nat) (ps : Points) (p : Point) : Points :=
  if knownTest n m ps p then ps else p::ps

theorem retain_subset (n m : Nat) (ps : Points) (p : Point) :
    ps⊆retain n m ps p := by
  intro q qm
  unfold retain
  split
  · exact qm
  · exact List.mem_cons_of_mem _ qm

theorem retain_rep (n m : Nat) (ps : Points) (p : Point) (pos : 0<m) :
    Represents n m (retain n m ps p) (ps++[p]) := by
  unfold retain
  by_cases h : knownTest n m ps p=true
  · rw [ite_eq_left h]
    refine ⟨fun q qm=>List.mem_append_left _ qm,fun q qm=>?_⟩
    rcases List.mem_append.mp qm with a|b
    · exact ⟨aug_gen ℚ ℚ n ps q a,aug_gen ℤ (ZMod m) n ps q a⟩
    · have eq := List.mem_singleton.mp b
      subst q
      exact (known_test_exact n m ps p pos).mp h
  · rw [ite_eq_right h]
    refine ⟨fun q qm=>?_,fun q qm=>?_⟩
    · rcases List.mem_cons.mp qm with rfl|old
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ old
    · have qm' : q∈p::ps := by
        rcases List.mem_append.mp qm with old|new
        · exact List.mem_cons_of_mem _ old
        · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp new))
      exact ⟨aug_gen ℚ ℚ n _ q qm',aug_gen ℤ (ZMod m) n _ q qm'⟩

theorem rep_trans (n m : Nat) (a b c : Points) (ab : Represents n m a b) (bc : Represents n m b c) :
    Represents n m a c := by
  refine ⟨fun _ h=>bc.1 (ab.1 h),fun p pm=>?_⟩
  exact ⟨span_le_of_points ℚ ℚ n b _ (fun q qm=>(ab.2 q qm).1) (bc.2 p pm).1,
    span_le_of_points ℤ (ZMod m) n b _ (fun q qm=>(ab.2 q qm).2) (bc.2 p pm).2⟩

theorem rep_append (n m : Nat) (a b rest : Points) (h : Represents n m a b) :
    Represents n m (a++rest) (b++rest) := by
  refine ⟨fun p pm=>?_,fun p pm=>?_⟩
  · rcases List.mem_append.mp pm with ha|hr
    · exact List.mem_append_left _ (h.1 ha)
    · exact List.mem_append_right _ hr
  · rcases List.mem_append.mp pm with hb|hr
    · exact known_mono n m a _ (fun _ hm=>List.mem_append_left _ hm) p (h.2 p hb)
    · exact ⟨aug_gen ℚ ℚ n _ p (List.mem_append_right _ hr),aug_gen ℤ (ZMod m) n _ p (List.mem_append_right _ hr)⟩

theorem scan_rep (n m : Nat) (todo kept : Points) (pos : 0<m) :
    Represents n m (todo.foldl (retain n m) kept) (kept++todo) := by
  induction todo generalizing kept with
  | nil =>
    simp only [List.foldl_nil,List.append_nil]
    exact ⟨fun _ h=>h,fun p pm=>⟨aug_gen ℚ ℚ n _ p pm,aug_gen ℤ (ZMod m) n _ p pm⟩⟩
  | cons p todo ih =>
    have a := ih (retain n m kept p)
    have b := rep_append n m _ _ todo (retain_rep n m kept p pos)
    have c := rep_trans n m _ _ _ a b
    simpa [List.append_assoc] using c

def step (n m : Nat) (kept : Points) (g : Point) : Points :=
  (kept.map (flip n g)).foldl (retain n m) kept

theorem step_rep (n m : Nat) (kept full : Points) (g : Point) (pos : 0<m) (rep : Represents n m kept full) :
    Represents n m (step n m kept g) (expand n full g) :=
  rep_trans n m _ _ _ (scan_rep n m _ _ pos) (represented_expand n m kept full g rep)

def build (n m : Nat) (base : Point) (moves : Points) : Points :=
  moves.foldl (step n m) [normalize n base]

theorem build_rep_aux (n m : Nat) (moves kept full : Points) (pos : 0<m) (rep : Represents n m kept full) :
    Represents n m (moves.foldl (step n m) kept) (moves.foldl (expand n) full) := by
  induction moves generalizing kept full with
  | nil => exact rep
  | cons g gs ih => exact ih _ _ (step_rep n m kept full g pos rep)

theorem build_rep (n m : Nat) (base : Point) (moves : Points) (pos : 0<m) :
    Represents n m (build n m base moves) (orbit n base moves) :=
  build_rep_aux n m moves _ _ pos
    ⟨fun _ h=>h,fun p pm=>⟨aug_gen ℚ ℚ n _ p pm,aug_gen ℤ (ZMod m) n _ p pm⟩⟩

#print axioms rational_span_exact
#print axioms modular_span_exact
#print axioms known_test_exact
#print axioms retain_rep
#print axioms scan_rep
#print axioms build_rep

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

