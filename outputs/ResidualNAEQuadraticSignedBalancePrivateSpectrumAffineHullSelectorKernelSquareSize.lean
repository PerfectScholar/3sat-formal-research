import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquare

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

set_option maxHeartbeats 2500000

theorem offdiag_injective (x y u v : Nat) (xy : x≠y) (uv : u≠v)
    (h : pairKey x y=pairKey u v) : (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  simp only [pairKey,xy,uv,ite_false,Nat.pair_eq_pair,true_and] at h
  by_cases p : x≤y <;> by_cases q : u≤v <;>
    simp only [min_def,max_def,p,q,ite_true,ite_false] at h <;> omega

theorem fixed_injective (x : Nat) : Function.Injective (pairKey x) := by
  intro y z h
  by_cases hy : x=y
  · subst y
    by_contra hz
    exact pair_nondiagonal x z hz (by simpa [pair_diagonal] using h.symm)
  · by_cases hz : x=z
    · subst z
      exact False.elim (pair_nondiagonal x y hy (by simpa [pair_diagonal] using h))
    · rcases offdiag_injective x y x z hy hz h with eq|swap
      · exact eq.2
      · exact False.elim (hz swap.1)

def offdiagKeys : List Nat→List Nat
  | []=>[]
  | x::xs=>xs.map (pairKey x)++offdiagKeys xs

theorem offdiag_inside (ns : List Nat) (nd : ns.Nodup) (key : Nat) (km : key∈offdiagKeys ns) :
    ∃ x y,x∈ns ∧ y∈ns ∧ x≠y ∧ key=pairKey x y := by
  induction ns with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_append.mp km with head|back
    · obtain ⟨y,ym,eq⟩ := List.mem_map.mp head
      exact ⟨x,y,List.mem_cons_self,List.mem_cons_of_mem _ ym,fun e=>fresh (e.symm ▸ ym),eq.symm⟩
    · obtain ⟨u,v,um,vm,ne,eq⟩ := ih tail back
      exact ⟨u,v,List.mem_cons_of_mem _ um,List.mem_cons_of_mem _ vm,ne,eq⟩

theorem offdiag_has (ns : List Nat) (x y : Nat) (xm : x∈ns) (ym : y∈ns) (ne : x≠y) :
    pairKey x y∈offdiagKeys ns := by
  induction ns with
  | nil => contradiction
  | cons z zs ih =>
    rcases List.mem_cons.mp xm with rfl|xt
    · rcases List.mem_cons.mp ym with eq|yt
      · exact False.elim (ne eq.symm)
      · exact List.mem_append_left _ (List.mem_map_of_mem yt)
    · rcases List.mem_cons.mp ym with rfl|yt
      · rw [pair_symmetric]
        exact List.mem_append_left _ (List.mem_map_of_mem xt)
      · exact List.mem_append_right _ (ih xt yt)

theorem offdiag_nodup (ns : List Nat) (nd : ns.Nodup) : (offdiagKeys ns).Nodup := by
  induction ns with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    apply List.nodup_append.mpr
    refine ⟨tail.map (fixed_injective x),ih tail,?_⟩
    intro p pm q qm eq
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp pm
    obtain ⟨u,v,um,vm,ne,eq'⟩ := offdiag_inside xs tail q qm
    have xy : x≠y := fun e=>fresh (e.symm ▸ ym)
    rcases offdiag_injective x y u v xy ne (eq.trans eq') with same|swap
    · exact fresh (same.1.symm ▸ um)
    · exact fresh (swap.1.symm ▸ vm)

theorem anchor_not_offdiag (ns : List Nat) (nd : ns.Nodup) : anchor∉offdiagKeys ns := by
  intro h
  obtain ⟨x,y,_,_,ne,eq⟩ := offdiag_inside ns nd anchor h
  exact pair_nondiagonal x y ne eq.symm

theorem offdiag_length_twice (ns : List Nat) : 2*(offdiagKeys ns).length=ns.length*(ns.length-1) := by
  induction ns with
  | nil => rfl
  | cons x xs ih =>
    simp only [offdiagKeys,List.length_append,List.length_map,List.length_cons,Nat.add_sub_cancel]
    cases hz : xs.length with
    | zero =>
      have nil : xs=[] := List.length_eq_zero_iff.mp hz
      subst xs
      rfl
    | succ n =>
      have ih' : 2*(offdiagKeys xs).length=(n+1)*n := by simpa [hz] using ih
      nlinarith

theorem offdiag_length (ns : List Nat) : (offdiagKeys ns).length=ns.length*(ns.length-1)/2 := by
  have twice := offdiag_length_twice ns
  omega

theorem exact_lift_names (vs : System) (nonempty : 0<(names vs).length) :
    (names (liftSystem vs)).length=1+(names vs).length*((names vs).length-1)/2 := by
  let ns := names vs
  have nd : ns.Nodup := List.nodup_dedup _
  have atLeast : anchor ∈ names (liftSystem vs) := by
    have head : ns[0]∈ns := List.getElem_mem nonempty
    have cover := pair_cover vs ns[0] ns[0] head head
    simpa [pair_diagonal] using cover
  have a : names (liftSystem vs)⊆anchor::offdiagKeys ns := by
    intro key km
    obtain ⟨x,xm,found⟩ := List.mem_flatMap.mp (pair_names vs km)
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp found
    by_cases eq : x=y
    · simp [eq,pair_diagonal]
    · exact List.mem_cons_of_mem _ (offdiag_has ns x y xm ym eq)
  have b : anchor::offdiagKeys ns⊆names (liftSystem vs) := by
    intro key km
    rcases List.mem_cons.mp km with rfl|tail
    · exact atLeast
    · obtain ⟨x,y,xm,ym,ne,rfl⟩ := offdiag_inside ns nd key tail
      exact pair_cover vs x y xm ym
  have left : (names (liftSystem vs)).length≤(anchor::offdiagKeys ns).length :=
    List.Nodup.length_le_of_subset (List.nodup_dedup _) a
  have right : (anchor::offdiagKeys ns).length≤(names (liftSystem vs)).length :=
    List.Nodup.length_le_of_subset (List.nodup_cons.mpr ⟨anchor_not_offdiag ns nd,offdiag_nodup ns nd⟩) b
  have eq := Nat.le_antisymm left right
  rw [List.length_cons,offdiag_length] at eq
  simpa [ns,Nat.add_comm] using eq

theorem raw_iterate_growth (vs : System) (large : 8≤(names vs).length) (d : Nat) :
    4*2^(2^d)≤(names (liftSystem^[d] vs)).length := by
  induction d with
  | zero => simpa using large
  | succ d ih =>
    let previous := liftSystem^[d] vs
    let m := (names previous).length
    let b : Nat := 2^(2^d)
    change 4*b≤m at ih
    have bp : 0<b := Nat.pow_pos (by decide)
    have mp : 0<m := by omega
    have rest : 2*b≤m-1 := by omega
    have mul := Nat.mul_le_mul ih rest
    have lower : 4*b^2≤m*(m-1)/2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)
    rw [Function.iterate_succ_apply',exact_lift_names previous mp]
    have exponent : 2^(2^(d+1))=b^2 := by
      simp only [b,pow_succ (2:Nat) d,pow_mul]
    rw [exponent]
    change 4*b^2≤1+m*(m-1)/2
    omega

#print axioms offdiag_injective
#print axioms fixed_injective
#print axioms offdiag_nodup
#print axioms offdiag_length
#print axioms exact_lift_names
#print axioms raw_iterate_growth

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square

