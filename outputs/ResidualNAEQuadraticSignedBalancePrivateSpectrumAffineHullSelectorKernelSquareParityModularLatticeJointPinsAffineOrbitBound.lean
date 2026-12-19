import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsAffineOrbitMembership
import Mathlib.SetTheory.Cardinal.Finite

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Module
set_option maxHeartbeats 4000000

noncomputable def measure (n m : Nat) (ps : Points) : Nat :=
  finrank ℚ (qSpan n ps)+(Nat.card (mSpan n m ps)).size

def cap (n m : Nat) : Nat := (n+1)+(n+1)*m.size

theorem card_le_of_sub {α : Type*} [AddCommGroup α] [Module ℤ α] [Finite α]
    (s t : Submodule ℤ α) (sub : s≤t) : Nat.card s≤Nat.card t :=
  Nat.card_le_card_of_injective (fun x : s=>(⟨x.val,sub x.property⟩:t))
    (fun _ _ h=>Subtype.ext (congrArg (fun x : t=>x.val) h))

theorem card_double_of_new {α : Type*} [AddCommGroup α] [Module ℤ α] [Finite α]
    (s t : Submodule ℤ α) (sub : s≤t) (x : α) (xt : x∈t) (xn : x∉s) :
    2*Nat.card s≤Nat.card t := by
  let f : Bool×s→t := fun p=>if p.1 then ⟨x+p.2.val,t.add_mem xt (sub p.2.property)⟩ else ⟨p.2.val,sub p.2.property⟩
  have inj : Function.Injective f := by
    rintro ⟨a,u⟩ ⟨b,v⟩ e
    have h := congrArg Subtype.val e
    cases a <;> cases b
    · have eq : u.val=v.val := h
      exact congrArg (fun w=> (false,w)) (Subtype.ext eq)
    · have eq : u.val=x+v.val := h
      exfalso
      apply xn
      have he : x=u.val-v.val := by rw [eq]; abel
      rw [he]
      exact s.sub_mem u.property v.property
    · have eq : x+u.val=v.val := h
      exfalso
      apply xn
      have he : x=v.val-u.val := by rw [←eq]; abel
      rw [he]
      exact s.sub_mem v.property u.property
    · have eq : x+u.val=x+v.val := h
      exact congrArg (fun w=> (true,w)) (Subtype.ext (add_left_cancel eq))
  have le := Nat.card_le_card_of_injective f inj
  simpa [Nat.card_prod] using le

theorem size_double (a b : Nat) (pos : 0<a) (le : 2*a≤b) :
    a.size+1≤b.size := by
  have h : (2*a).size=a.size+1 := by
    have e : 2*a=a<<<1 := by simp [Nat.shiftLeft_eq,mul_comm]
    rw [e,Nat.size_shiftLeft pos.ne']
  rw [←h]
  exact Nat.size_le_size le

theorem measure_bound (n m : Nat) (ps : Points) (pos : 0<m) : measure n m ps≤cap n m := by
  let _ : NeZero m := ⟨pos.ne'⟩
  have qr : finrank ℚ (qSpan n ps)≤n+1 := by
    have h := Submodule.finrank_le (qSpan n ps)
    simpa using h
  have mc : Nat.card (mSpan n m ps)≤m^(n+1) := by
    have h := Nat.card_le_card_of_injective (fun x : mSpan n m ps=>x.val) Subtype.val_injective
    simpa [Nat.card_fun,Nat.card_zmod] using h
  have powlt := Nat.pow_lt_pow_left (Nat.lt_size_self m) (show n+1≠0 by omega)
  rw [←pow_mul] at powlt
  have sz : (Nat.card (mSpan n m ps)).size≤(n+1)*m.size := by
    apply Nat.size_le.mpr
    simpa [Nat.mul_comm] using mc.trans_lt powlt
  unfold measure cap
  omega

theorem measure_positive (n m : Nat) (ps : Points) (pos : 0<m) : 0<measure n m ps := by
  let _ : NeZero m := ⟨pos.ne'⟩
  have h : 0<Nat.card (mSpan n m ps) := Nat.card_pos
  have s := Nat.size_pos.mpr h
  unfold measure
  omega

theorem measure_grows (n m : Nat) (ps : Points) (p : Point) (pos : 0<m)
    (unknown : ¬Known n m ps p) : measure n m ps+1≤measure n m (p::ps) := by
  let _ : NeZero m := ⟨pos.ne'⟩
  have sub : ps⊆p::ps := fun _ h=>List.mem_cons_of_mem _ h
  have qle : qSpan n ps≤qSpan n (p::ps) := span_mono_points ℚ ℚ n ps (p::ps) sub
  have mle : mSpan n m ps≤mSpan n m (p::ps) := span_mono_points ℤ (ZMod m) n ps (p::ps) sub
  have qr : finrank ℚ (qSpan n ps)≤finrank ℚ (qSpan n (p::ps)) := Submodule.finrank_mono qle
  have mc : (Nat.card (mSpan n m ps)).size≤(Nat.card (mSpan n m (p::ps))).size :=
    Nat.size_le_size (card_le_of_sub _ _ mle)
  by_cases qmem : augVec ℚ n p∈qSpan n ps
  · have mmem : augVec (ZMod m) n p∉mSpan n m ps := fun h=>unknown ⟨qmem,h⟩
    have double := card_double_of_new _ _ mle (augVec (ZMod m) n p) (aug_gen ℤ (ZMod m) n _ p List.mem_cons_self) mmem
    have cp : 0<Nat.card (mSpan n m ps) := Nat.card_pos
    have progress : (Nat.card (mSpan n m ps)).size+1≤(Nat.card (mSpan n m (p::ps))).size :=
      size_double _ _ cp double
    unfold measure
    omega
  · have strict : qSpan n ps<qSpan n (p::ps) := by
      apply lt_of_le_of_ne qle
      intro eq
      change qSpan n ps=qSpan n (p::ps) at eq
      rw [eq] at qmem
      exact qmem (aug_gen ℚ ℚ n _ p List.mem_cons_self)
    have progress : finrank ℚ (qSpan n ps)<finrank ℚ (qSpan n (p::ps)) :=
      Submodule.finrank_lt_finrank_of_lt strict
    unfold measure
    omega

theorem retain_length_measure (n m : Nat) (ps : Points) (p : Point) (pos : 0<m)
    (before : ps.length≤measure n m ps) :
    (retain n m ps p).length≤measure n m (retain n m ps p) := by
  unfold retain
  by_cases h : knownTest n m ps p=true
  · simpa [h] using before
  · rw [ite_eq_right h,List.length_cons]
    exact (Nat.add_le_add_right before 1).trans (measure_grows n m ps p pos (fun hm=>h ((known_test_exact _ _ _ _ pos).mpr hm)))

theorem scan_length_measure (n m : Nat) (todo kept : Points) (pos : 0<m)
    (before : kept.length≤measure n m kept) :
    (todo.foldl (retain n m) kept).length≤measure n m (todo.foldl (retain n m) kept) := by
  induction todo generalizing kept with
  | nil => exact before
  | cons p rest ih => exact ih (retain n m kept p) (retain_length_measure n m kept p pos before)

theorem build_length (n m : Nat) (base : Point) (moves : Points) (pos : 0<m) :
    (build n m base moves).length≤cap n m := by
  have loop (todo kept : Points) (before : kept.length≤measure n m kept) :
      (todo.foldl (step n m) kept).length≤measure n m (todo.foldl (step n m) kept) := by
    induction todo generalizing kept with
    | nil => exact before
    | cons g rest ih => exact ih (step n m kept g) (scan_length_measure n m _ kept pos before)
  have first : [normalize n base].length≤measure n m [normalize n base] := by
    have h := measure_positive n m [normalize n base] pos
    simp
    omega
  exact (loop moves _ first).trans (measure_bound n m _ pos)

abbrev PB := encList encBool
abbrev PBS := encList PB

theorem retain_storage (n m : Nat) (ps : Points) (p : Point) (pos : 0<m) (width : p.length=n) :
    (PBS (retain n m ps p)).length+measure n m ps*(6*n+1)≤
      (PBS ps).length+measure n m (retain n m ps p)*(6*n+1) := by
  unfold retain
  by_cases h : knownTest n m ps p=true
  · simp [h]
  · rw [ite_eq_right h]
    have progress := measure_grows n m ps p pos (fun hm=>h ((known_test_exact _ _ _ _ pos).mpr hm))
    have le := Nat.mul_le_mul_right (6*n+1) progress
    rw [Nat.add_mul,one_mul] at le
    have bits : (PB p).length≤3*n := by
      have bit (b : Bool) : (encBool b).length≤1 := by cases b <;> decide
      have e := length_encList_le encBool p (fun b _=>bit b)
      simpa [width,mul_comm,PB] using e
    simp only [PBS,encList_cons,List.length_append,length_frame]
    change 2*(PB p).length+1+(PBS ps).length+measure n m ps*(6*n+1)≤
      (PBS ps).length+measure n m (p::ps)*(6*n+1)
    omega

theorem scan_storage (n m : Nat) (todo kept : Points) (pos : 0<m) (width : ∀ p∈todo,p.length=n) :
    (PBS (todo.foldl (retain n m) kept)).length+measure n m kept*(6*n+1)≤
      (PBS kept).length+measure n m (todo.foldl (retain n m) kept)*(6*n+1) := by
  induction todo generalizing kept with
  | nil => exact le_rfl
  | cons p rest ih =>
    have first := retain_storage n m kept p pos (width p List.mem_cons_self)
    have tail := ih (retain n m kept p) (fun q qm=>width q (List.mem_cons_of_mem _ qm))
    change (PBS (rest.foldl (retain n m) (retain n m kept p))).length+measure n m kept*(6*n+1)≤
      (PBS kept).length+measure n m (rest.foldl (retain n m) (retain n m kept p))*(6*n+1)
    omega

theorem step_storage (n m : Nat) (kept : Points) (g : Point) (pos : 0<m) :
    (PBS (step n m kept g)).length≤(PBS kept).length+cap n m*(6*n+1) := by
  have h := scan_storage n m (kept.map (flip n g)) kept pos (by
    intro p pm
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp pm
    simp [flip])
  change (PBS (step n m kept g)).length+measure n m kept*(6*n+1)≤
    (PBS kept).length+measure n m (step n m kept g)*(6*n+1) at h
  have le := Nat.mul_le_mul_right (6*n+1) (measure_bound n m (step n m kept g) pos)
  omega

#print axioms card_double_of_new
#print axioms measure_bound
#print axioms measure_grows
#print axioms build_length
#print axioms step_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins.AffineOrbit

