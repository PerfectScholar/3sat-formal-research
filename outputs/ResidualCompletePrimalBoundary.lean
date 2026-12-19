import ResidualDenseHubCertificate
import ResidualDenseCoreAutarky
import ResidualDenseRecoveryBlocks
import ResidualThreePortPrimalBarrier

/-! The actual boundary of a nonempty interior in a complete primal graph is its entire complement. -/
namespace CanonicalResidual.DenseHub

open Cslib.Logic.PL DistinctSupports
open DenseCore (complete HasTwoRoots core link pairSign)
open SignedAttachments (attach address address_occurs)
open TwoTerminal (Names localRows mem_local)
open ThreePortEdges (boundary mem_boundary)

def CompletePrimal (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars, ∀ w ∈ f.vars, v ≠ w → ∃ r ∈ f, v ∈ support r ∧ w ∈ support r

theorem boundary_complement {f : CNF Nat} {inside : Names} (full : CompletePrimal f)
    (nonempty : inside ≠ []) (live : inside ⊆ f.distinctVars) {w : Nat} :
    w ∈ boundary (localRows f inside) inside ↔ w ∈ f.distinctVars ∧ w ∉ inside := by
  rw [mem_boundary]
  apply and_congr_left
  intro outside
  constructor
  · intro showIn
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp showIn
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,b,hl⟩)
  · intro hw
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil inside nonempty
    obtain ⟨r,hr,onV,onW⟩ := full v (CNF.mem_distinctVars.mp (live hv)) w (CNF.mem_distinctVars.mp hw)
      (fun eq => outside (eq ▸ hv))
    obtain ⟨l,hl,name⟩ := support_mem.mp onV
    obtain ⟨⟨x,b⟩,hx,eq⟩ := support_mem.mp onW
    change x = w at eq
    subst x
    exact CNF.mem_vars.mpr ⟨r,mem_local.mpr ⟨hr,l,hl,name.symm ▸ hv⟩,b,hx⟩

theorem boundary_count {f : CNF Nat} {inside : Names} (full : CompletePrimal f)
    (nonempty : inside ≠ []) (live : inside ⊆ f.distinctVars) :
    (boundary (localRows f inside) inside).length = f.numVars - inside.toFinset.card := by
  let ports := boundary (localRows f inside) inside
  have unique : ports.Nodup := (CNF.nodup_distinctVars _).filter _
  have same : ports.toFinset = f.distinctVars.toFinset \ inside.toFinset := by
    ext w
    simp only [Finset.mem_sdiff,List.mem_toFinset,ports,boundary_complement full nonempty live]
  have included : inside.toFinset ⊆ f.distinctVars.toFinset := fun _ h =>
    List.mem_toFinset.mpr (live (List.mem_toFinset.mp h))
  rw [← List.toFinset_card_of_nodup unique,same,Finset.card_sdiff_of_subset included,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars f),CNF.length_distinctVars]

theorem no_small_region {f : CNF Nat} {inside : Names} {k b : Nat} (full : CompletePrimal f)
    (nonempty : inside ≠ []) (live : inside ⊆ f.distinctVars)
    (small : inside.toFinset.card ≤ k) (many : k + b < f.numVars) :
    b < (boundary (localRows f inside) inside).length := by
  rw [boundary_count full nonempty live]
  omega

theorem complete_clause_lower {f : CNF Nat} (full : CompletePrimal f)
    (width : ∀ r ∈ f, (support r).card = 3) : f.numVars * f.numVars - f.numVars ≤ f.length * 6 := by
  let names := f.distinctVars.toFinset
  let pairs (r : Clause Nat) := (support r).offDiag
  have covered : names.offDiag ⊆ f.toFinset.biUnion pairs := by
    intro e he
    obtain ⟨left,right,apart⟩ := Finset.mem_offDiag.mp he
    obtain ⟨r,hr,atL,atR⟩ := full e.1 (CNF.mem_distinctVars.mp (List.mem_toFinset.mp left))
      e.2 (CNF.mem_distinctVars.mp (List.mem_toFinset.mp right)) apart
    exact Finset.mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr hr,Finset.mem_offDiag.mpr ⟨atL,atR,apart⟩⟩
  have clauseBound : (f.toFinset.biUnion pairs).card ≤ f.toFinset.card * 6 := by
    apply Finset.card_biUnion_le_card_mul
    intro r hr
    rw [show (pairs r).card = _ from Finset.offDiag_card _,width r (List.mem_toFinset.mp hr)]
  have namesCount : names.card = f.numVars := by
    change f.distinctVars.toFinset.card = f.numVars
    rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars]
  calc
    _ = names.offDiag.card := by rw [Finset.offDiag_card,namesCount]
    _ ≤ _ := (Finset.card_le_card covered).trans (clauseBound.trans (Nat.mul_le_mul_right 6 (List.toFinset_card_le f)))

theorem complete_primal {f : CNF Nat} (roots : HasTwoRoots f) : CompletePrimal (complete f) := by
  intro u hu v hv ne
  obtain ⟨r,hr,first,second⟩ := DenseCore.complete_pairs roots u hu v hv ne
  exact ⟨r,hr,support_mem.mpr first,support_mem.mpr second⟩

theorem live_hub {f : CNF Nat} (roots : HasTwoRoots f) : 0 ∈ (complete f).distinctVars := by
  obtain ⟨u,hu,v,hv,apart⟩ := roots
  let a := address u 0
  let b := address v 0
  have different : a ≠ b := fun same => apart (SignedAttachments.address_injective same).1
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨link a b,
    DenseCore.link_used (address_occurs hu 0) (address_occurs hv 0) different,pairSign a b,
    DenseCore.mem_link.mpr ⟨rfl,.inl rfl⟩⟩)

def interior (f : CNF Nat) : Names := (complete f).distinctVars.filter (· != 0)

private theorem interior_nonempty {f : CNF Nat} (roots : HasTwoRoots f) : interior f ≠ [] := by
  obtain ⟨u,hu,_,_,_⟩ := roots
  have inside : DenseCore.shift (address u 0) ∈ interior f := List.mem_filter.mpr
    ⟨CNF.mem_distinctVars.mpr (DenseCore.shift_occurs (address_occurs hu 0)),by simp⟩
  exact fun h => List.not_mem_nil (h ▸ inside)

theorem one_port_boundary {f : CNF Nat} (roots : HasTwoRoots f) :
    (boundary (localRows (complete f) (interior f)) (interior f)).toFinset = {0} := by
  ext w
  rw [List.mem_toFinset,boundary_complement (complete_primal roots) (interior_nonempty roots)
    (fun _ h => (List.mem_filter.mp h).1),Finset.mem_singleton]
  constructor
  · rintro ⟨live,off⟩
    by_contra different
    exact off (List.mem_filter.mpr ⟨live,by simp [different]⟩)
  · rintro rfl
    exact ⟨live_hub roots,by simp [interior]⟩

theorem one_port_local {f : CNF Nat} (shape : DistinctThree f) :
    localRows (complete f) (interior f) = complete f := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply (TwoTerminal.touches_iff _ _).mpr
  by_contra miss
  have sub : support r ⊆ ({0} : Finset Nat) := by
    intro v hv
    obtain ⟨l,hl,eq⟩ := support_mem.mp hv
    subst v
    apply Finset.mem_singleton.mpr
    by_contra apart
    have active := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩)
    exact miss ⟨l,hl,List.mem_filter.mpr ⟨active,by simp [apart]⟩⟩
  have high := (DenseCore.complete_distinct shape).1 r hr
  have size := Finset.card_le_card sub
  rw [high.2,Finset.card_singleton] at size
  omega

private def negativeLinks (f : CNF Nat) : CNF Nat :=
  f.distinctVars.flatMap fun u => (List.finRange 5).map fun j =>
    link (address u 0) (address u ⟨j.val + 1,by omega⟩)

private theorem negativeLinks_count (f : CNF Nat) : (negativeLinks f).length = 5 * f.numVars := by
  have count (ns : Names) : (ns.flatMap fun u => (List.finRange 5).map fun j =>
      link (address u 0) (address u ⟨j.val + 1,by omega⟩)).length = 5 * ns.length := by
    induction ns with
    | nil => rfl
    | cons a bs ih => simp [List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm]
  simpa only [negativeLinks,CNF.length_distinctVars] using count f.distinctVars

private theorem negative_link_listed {f : CNF Nat} {u v : Nat} (left : u ∈ (attach f).vars)
    (right : v ∈ (attach f).vars) (order : u < v) (negative : pairSign u v = false) : link u v ∈ negativeLinks f := by
  obtain ⟨a,ha,i,rfl⟩ := SignedAttachments.vars_address f left
  obtain ⟨b,_,j,rfl⟩ := SignedAttachments.vars_address f right
  have ⟨sameRoot,zero⟩ := (DenseRecovery.link_negative_iff ..).mp negative
  simp only [DenseCore.address_div,SignedAttachments.address_mod] at sameRoot zero
  subst b
  have ij : i.val < j.val := by simpa [address] using order
  have jPos : 0 < j.val := by omega
  have iZero : i = 0 := Fin.ext (zero.resolve_right (by omega))
  subst i
  let q : Fin 5 := ⟨j.val - 1,by have h := j.isLt; omega⟩
  have back : (⟨q.val + 1,by omega⟩ : Fin 6) = j := Fin.ext (by dsimp [q]; omega)
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_map.mpr ⟨q,by simp,?_⟩⟩
  simp [back]

theorem pinned_clause_bound (f : CNF Nat) : ((complete f).restrict 0 true).length ≤ (core f).length + 5 * f.numVars := by
  let kept := (complete f).filter fun r => decide ((0,true) ∉ r)
  have unique := (DenseCore.complete_nodup f).filter (fun r => decide ((0,true) ∉ r))
  have subset : kept ⊆ core f ++ negativeLinks f := by
    intro r hr
    obtain ⟨old,away⟩ := List.mem_filter.mp hr
    rcases DenseCore.row_cases old with source | ⟨u,hu,v,hv,lt,rfl⟩
    · exact List.mem_append_left _ source
    · have neg : pairSign u v = false := Bool.eq_false_iff.mpr (fun yes =>
        (of_decide_eq_true away) (DenseCore.mem_link.mpr ⟨yes.symm,.inl rfl⟩))
      exact List.mem_append_right _ (negative_link_listed hu hv lt neg)
  have length := unique.length_le_of_subset subset
  rw [List.length_append,negativeLinks_count] at length
  simpa only [CNF.restrict,List.length_map,kept] using length

theorem pinned_linear_bound (f : CNF Nat) : ((complete f).restrict 0 true).length ≤ f.length + 15 * f.numVars := by
  have same : (core f).length = (attach f).length := by simp [core,CNF.relabel,PolarityChange.formula]
  have attachment := SignedAttachments.attach_clause_bound f
  rw [CNF.length_distinctVars] at attachment
  have changeCount := pinned_clause_bound f
  rw [same] at changeCount
  omega

theorem pinned_source_exact {f : CNF Nat} (roots : HasTwoRoots f) (a : Nat → Bool) : f.eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, b (DenseCore.originalName v) = a v) ∧ ((complete f).restrict 0 true).eval b = true := by
  rw [DenseCore.complete_exact f a]
  constructor
  · rintro ⟨b,agrees,model⟩
    refine ⟨b,agrees,?_⟩
    have patch : Function.update b 0 true = b := by rw [← hub_forced roots model,Function.update_eq_self]
    rwa [CNF.eval_restrict,patch]
  · rintro ⟨b,agrees,model⟩
    refine ⟨Function.update b 0 true,fun v => ?_,(CNF.eval_restrict _ _ _ _).symm.trans model⟩
    have off : DenseCore.originalName v ≠ 0 := DenseCore.shift_ne_zero _
    rw [Function.update_of_ne off]
    exact agrees v

end CanonicalResidual.DenseHub
