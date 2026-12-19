import ResidualNAEQuadraticCliquePairBandImageLayout

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand

open Recover
open Iteration (evalInteger evalInteger_exact)

set_option maxHeartbeats 2200000

private theorem pad_def (e : Energy) :
    pad e = Budget.normalize (rawAt (strength (Budget.normalize e).2) (Budget.normalize e)) := rfl

attribute [local irreducible] pad

private theorem symmetric_pair_sum {α : Type} {xs ys : List α} (perm : xs.Perm ys)
    (w : α → α → ℚ) (sym : ∀ x y, w x y = w y x) :
    ((pairs xs).map (fun p => w p.1 p.2)).sum = ((pairs ys).map (fun p => w p.1 p.2)).sum := by
  induction perm with
  | nil => rfl
  | cons x h ih =>
    simp only [pairs_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,ih]
    rw [(h.map (w x)).sum_eq]
  | swap x y xs =>
    simp only [pairs_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons]
    rw [sym x y]
    ring
  | trans _ _ a b => exact a.trans b

private theorem pair_members {α : Type} {xs : List α} {p : α × α} (used : p ∈ pairs xs) :
    p.1 ∈ xs ∧ p.2 ∈ xs := by
  induction xs with
  | nil => simp [pairs,tails] at used
  | cons x xs ih =>
    rw [pairs_cons] at used
    rcases List.mem_append.mp used with h | h
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hy⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

private theorem flat_cost {α : Type} (a : Nat → Bool) (xs : List α) (emit : α → List Coupling) :
    energyCost a (xs.flatMap emit) = (xs.map fun p => energyCost a (emit p)).sum :=
  Articulation.sum_flat xs emit (couplingCost a)

private theorem renamed_link_cost (f : Nat → Nat) (a : Nat → Bool) (k : Int) (u v : Nat) (b : Bool) :
    energyCost a (linkRows (DensePairs.bandWeight k u v) (renamedPair f u b) (renamedPair f v b)) =
      energyCost (a ∘ f) (neutralPair k (u,v)) := by
  change _ = energyCost (a ∘ f)
    (linkRows (DensePairs.bandWeight k u v) (anchor u,mate u) (anchor v,mate v))
  rw [link_cost,link_cost]
  cases b with
  | false => rfl
  | true =>
    simp only [renamedPair,Bool.not_true,point,Bool.false_eq_true,ite_true,ite_false,Function.comp_apply]
    ring

private theorem scaffold_image_cost {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) (a : Nat → Bool) :
    let c := Budget.normalize e
    let frame := frameFor f e r
    energyCost a (scaffold frame.1 frame.2.1 frame.2.2) =
      energyCost (a ∘ f) ((owners c.2).map (lockRow (strength c.2)) ++ neutralRows (magnitude c.2) (owners c.2)) := by
  let c := Budget.normalize e
  let frame := frameFor f e r
  let ns := owners c.2
  let b := edgeFlip f r
  let code := fun u => renamedPair f u b
  let k := magnitude c.2
  change energyCost a (scaffold frame.1 frame.2.1 frame.2.2) =
    energyCost (a ∘ f) (ns.map (lockRow (strength c.2)) ++ neutralRows k ns)
  have scaleEq : frame.1 = k := frame_scale f e r
  have perm : frame.2.1.Perm (ns.map code) := frame_pairs_perm inj e hr outside
  have data := (proposal_from_outside inj e hr outside).2.2
  have band (u : Nat) (hu : u ∈ ns) : frame.2.2.contains (code u) = signBand u := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    constructor
    · intro h
      obtain ⟨v,_,hv,same⟩ := (data (code u)).mp h
      have eq : u = v := renamed_pair_injective inj b same
      exact eq.symm ▸ hv
    · intro h
      exact (data (code u)).mpr ⟨u,hu,h,rfl⟩
  have locks : energyCost a (frame.2.1.map (uniformRow (-9*k))) =
      energyCost (a ∘ f) (ns.map (lockRow (strength c.2))) := by
    have p := ((perm.map (uniformRow (-9*k))).map (couplingCost a)).sum_eq
    unfold energyCost at p ⊢
    rw [p]
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    change ((-9*k : Int) : ℚ)*product a (edge (code u).1 (code u).2) =
      ((-strength c.2 : Int) : ℚ)*product (a ∘ f) (anchor u,mate u)
    rw [edge_value,show -9*k = -strength c.2 by unfold strength; ring]
    congr 1
    have exchange (tag : Bool) : spin (a (renamedPair f u tag).1)*spin (a (renamedPair f u tag).2) =
        product (a ∘ f) (anchor u,mate u) := by
      cases tag with
      | false => rfl
      | true => exact mul_comm _ _
    exact exchange b
  let w := fun p q => energyCost a (linkRows (bandWeight k frame.2.2 p q) p q)
  have sym (p q : Key) : w p q = w q p := by
    simp only [w,link_cost]
    have h : bandWeight k frame.2.2 p q = bandWeight k frame.2.2 q p := by
      unfold bandWeight
      rw [Bool.and_comm (frame.2.2.contains p) (frame.2.2.contains q)]
    rw [h]
    ring
  have crosses : energyCost a (crossRows k frame.2.1 frame.2.2) = energyCost (a ∘ f) (neutralRows k ns) := by
    rw [crossRows,neutralRows,flat_cost,flat_cost]
    change ((pairs frame.2.1).map (fun p => w p.1 p.2)).sum = _
    rw [symmetric_pair_sum perm w sym,pairs_map,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p seen
    obtain ⟨hu,hv⟩ := pair_members seen
    dsimp only [w]
    rw [show bandWeight k frame.2.2 (code p.1) (code p.2) = DensePairs.bandWeight k p.1 p.2 by
      unfold bandWeight DensePairs.bandWeight
      rw [band _ hu,band _ hv]]
    exact renamed_link_cost f a k p.1 p.2 b
  simp only [scaffold,scaleEq,energyCost,List.map_append,List.sum_append] at locks crosses ⊢
  rw [locks,crosses]

theorem relabelled_image_score {f : Nat → Nat} (inj : Function.Injective f) (e : Energy)
    {r : Nat} (hr : r ∈ owners (Budget.normalize e).2) (outside : signBand r = false) (a : Nat → Bool) :
    let frame := frameFor f e r
    evalInteger (relabel f (pad e)).2 a =
      evalInteger (scaffold frame.1 frame.2.1 frame.2.2 ++ (payload f e).2) a := by
  let c := Budget.normalize e
  let raw := rawAt (strength c.2) c
  let frame := frameFor f e r
  have repr : pad e = Budget.normalize raw := pad_def e
  have target : (pad e).1 = raw.1 := pad_target e
  have base := normalize_score raw (a ∘ f)
  rw [← repr,target] at base
  have cost_eq : energyCost (a ∘ f) (pad e).2 = energyCost (a ∘ f) raw.2 := by
    rw [← evalInteger_exact,← evalInteger_exact]
    have eq : evalInteger (pad e).2 (a ∘ f) = evalInteger raw.2 (a ∘ f) := by omega
    exact congrArg (fun z : Int => (z : ℚ)) eq
  have scaffold_eq := scaffold_image_cost inj e hr outside a
  have stock : energyCost a (payload f e).2 = energyCost (a ∘ f) (c.2.map sourceRow) := by
    let names := fun v => f (anchor (v+16))
    change energyCost a (relabel names c).2 = _
    rw [relabel_cost]
    simp only [energyCost,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    rfl
  have relabeled : energyCost a (relabel f (pad e)).2 =
      energyCost a (scaffold frame.1 frame.2.1 frame.2.2 ++ (payload f e).2) := by
    rw [relabel_cost,cost_eq]
    simp only [raw,rawAt,energyCost,List.map_append,List.sum_append] at scaffold_eq stock ⊢
    rw [scaffold_eq,stock]
    ring
  rw [← evalInteger_exact,← evalInteger_exact] at relabeled
  exact_mod_cast relabeled

#print axioms relabelled_image_score

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock.PairBand
