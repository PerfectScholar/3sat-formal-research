import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReach
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundlePairNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
set_option maxHeartbeats 1800000

def coeffAt (v : Vector) (x : Nat) : Int := Bundle.Pair.coefficient (v,[]) x

def absAt (v : Vector) (x : Nat) : Nat := ((v.filter fun p=>p.1==x).map fun p=>p.2.natAbs).sum

theorem coeff_cons (v : Vector) (p : Weight) (x : Nat) :
    coeffAt (p::v) x=(if p.1=x then p.2 else 0)+coeffAt v x := by
  by_cases same : p.1=x <;> simp [coeffAt,Bundle.Pair.coefficient,same]

theorem abs_cons (v : Vector) (p : Weight) (x : Nat) :
    absAt (p::v) x=(if p.1=x then p.2.natAbs else 0)+absAt v x := by
  by_cases same : p.1=x <;> simp [absAt,same]

theorem sum_single {A : Type} [AddCommMonoid A] (xs : List Nat) (nd : xs.Nodup) (x : Nat) (xm : x∈xs) (value : A) :
    (xs.map fun y=>if x=y then value else 0).sum=value := by
  have absent (ys : List Nat) (off : x∉ys) : (ys.map fun y=>if x=y then value else 0).sum=0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have ne : x≠y := fun eq=>off (by simp [eq])
      have tail : x∉ys := fun h=>off (List.mem_cons_of_mem _ h)
      simp [ne,ih tail]
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh,tailNd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp xm with eq|tail
    · subst y
      simp [absent ys fresh]
    · have ne : x≠y := fun e=>fresh (e ▸ tail)
      simp [ne,ih tailNd tail]

theorem read_reindex (v : Vector) (xs : List Nat) (nd : xs.Nodup) (cover : TallyProject.names v⊆xs) (a : Nat→Bool) :
    (xs.map fun x=>coeffAt v x*Gram.spinVal (a x)).sum=Gram.read a v := by
  induction v with
  | nil => simp [coeffAt,Bundle.Pair.coefficient,Gram.read]
  | cons p ps ih =>
    have head : p.1∈xs := cover (List.mem_map_of_mem List.mem_cons_self)
    have tail : TallyProject.names ps⊆xs := fun x xm=>cover (List.mem_cons_of_mem _ xm)
    have one : (xs.map fun x=>(if p.1=x then p.2 else 0)*Gram.spinVal (a x)).sum=Gram.entryValue a p := by
      have eq : (xs.map fun x=>(if p.1=x then p.2 else 0)*Gram.spinVal (a x))=
          xs.map (fun x=>if p.1=x then Gram.entryValue a p else 0) := by
        apply List.map_congr_left
        intro x _
        by_cases same : p.1=x <;> simp [same,Gram.entryValue]
      rw [eq]
      exact sum_single xs nd p.1 head _
    simp only [coeff_cons,add_mul,List.sum_map_add]
    rw [one,ih tail]
    rfl

theorem abs_reindex (v : Vector) (xs : List Nat) (nd : xs.Nodup) (cover : TallyProject.names v⊆xs) :
    (xs.map (absAt v)).sum=TallyProject.mass v := by
  induction v with
  | nil =>
    change (xs.map fun x=>absAt [] x).sum=TallyProject.mass []
    simp [absAt,TallyProject.mass,Reach.magnitudes]
  | cons p ps ih =>
    have head : p.1∈xs := cover (List.mem_map_of_mem List.mem_cons_self)
    have tail : TallyProject.names ps⊆xs := fun x xm=>cover (List.mem_cons_of_mem _ xm)
    change (xs.map fun x=>absAt (p::ps) x).sum=TallyProject.mass (p::ps)
    simp only [abs_cons,List.sum_map_add]
    rw [sum_single xs nd p.1 head _,ih tail]
    rfl

theorem coeff_abs (v : Vector) (x : Nat) : (coeffAt v x).natAbs≤absAt v x := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    rw [coeff_cons,abs_cons]
    by_cases same : p.1=x
    · simp only [ite_eq_left same]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    · simpa [same] using ih

def columns (xs : List Nat) (v w : Vector) : Columns := xs.map fun x=>(x,coeffAt v x,coeffAt w x)

def align (v w : Vector) : Columns := columns (TallyProject.names v++TallyProject.names w).dedup v w

theorem names_columns (xs : List Nat) (v w : Vector) : names (columns xs v w)=xs := by
  simp [names,columns,List.map_map,Function.comp_def]

theorem columns_read (xs : List Nat) (v w : Vector) (a : Nat→Bool) :
    read a (columns xs v w)=((xs.map fun x=>coeffAt v x*Gram.spinVal (a x)).sum,
      (xs.map fun x=>coeffAt w x*Gram.spinVal (a x)).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change plus (contribution (a x) (coeffAt v x,coeffAt w x)) (read a (columns xs v w))=_
    rw [ih]
    cases h : a x <;> simp [contribution,plus,Gram.spinVal,h]

theorem align_read (v w : Vector) (a : Nat→Bool) : read a (align v w)=(Gram.read a v,Gram.read a w) := by
  let ns := (TallyProject.names v++TallyProject.names w).dedup
  have cv : TallyProject.names v⊆ns := fun _ h=>List.mem_dedup.mpr (List.mem_append_left _ h)
  have cw : TallyProject.names w⊆ns := fun _ h=>List.mem_dedup.mpr (List.mem_append_right _ h)
  change read a (columns ns v w)=_
  rw [columns_read,read_reindex v ns (List.nodup_dedup _) cv,read_reindex w ns (List.nodup_dedup _) cw]

theorem align_valid (cap : Nat) (v w : Vector) (vb : TallyProject.mass v≤cap) (wb : TallyProject.mass w≤cap) : Valid cap (align v w) := by
  let ns := (TallyProject.names v++TallyProject.names w).dedup
  have cv : TallyProject.names v⊆ns := fun _ h=>List.mem_dedup.mpr (List.mem_append_left _ h)
  have cw : TallyProject.names w⊆ns := fun _ h=>List.mem_dedup.mpr (List.mem_append_right _ h)
  have first : (ns.map fun x=>(coeffAt v x).natAbs).sum≤(ns.map (absAt v)).sum := List.sum_le_sum (fun x _=>coeff_abs v x)
  have second : (ns.map fun x=>(coeffAt w x).natAbs).sum≤(ns.map (absAt w)).sum := List.sum_le_sum (fun x _=>coeff_abs w x)
  rw [abs_reindex v ns (List.nodup_dedup _) cv] at first
  rw [abs_reindex w ns (List.nodup_dedup _) cw] at second
  change Valid cap (columns ns v w)
  refine ⟨?_,?_,?_⟩
  · rw [names_columns]; exact List.nodup_dedup _
  · change ((ns.map fun x=>(x,coeffAt v x,coeffAt w x)).map fun c=>c.2.1.natAbs).sum≤cap
    rw [List.map_map]; exact first.trans vb
  · change ((ns.map fun x=>(x,coeffAt v x,coeffAt w x)).map fun c=>c.2.2.natAbs).sum≤cap
    rw [List.map_map]; exact second.trans wb

theorem aligned_reachable (cap : Nat) (v w : Vector) (vb : TallyProject.mass v≤cap) (wb : TallyProject.mass w≤cap) (z : Point) :
    z∈reach cap (align v w)↔∃ a : Nat→Bool,(Gram.read a v,Gram.read a w)=z := by
  rw [reach_exact cap _ (align_valid cap v w vb wb)]
  simp only [align_read]

#print axioms read_reindex
#print axioms abs_reindex
#print axioms align_read
#print axioms align_valid
#print axioms aligned_reachable

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach
