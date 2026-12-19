import ResidualPhaseGuardCoverOptimal

namespace CanonicalResidual.ProjectionWidth.GuardCover

open Cslib.Logic.PL
open BinarySubstitution (encCNF)
open WideAuxiliary.JointBoundary.GuardTable (Guard active)

theorem width_iff_candidate_union {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) (cap : Nat) :
    (∃ g : CNF Nat, (∀ a, g.eval a = true ↔ Model f a) ∧ (∀ c ∈ g, c.length ≤ cap)) ↔
      ∀ b r, r ∈ minimal (f b) → ∃ gd ∈ candidates f cap r, active gd b := by
  classical
  rw [width_iff_local_covers stable]
  constructor
  · intro possible b r hr
    obtain ⟨gs,hgs⟩ := possible r (mem_demands.mpr ⟨b,hr⟩)
    obtain ⟨sub,_,cover⟩ := mem_coversFor.mp hgs
    obtain ⟨gd,hgd,on⟩ := cover b hr
    exact ⟨gd,sub hgd,on⟩
  · intro cover r _
    refine ⟨candidates f cap r,mem_coversFor.mpr ⟨Finset.Subset.refl _,?_,fun b => cover b r⟩⟩
    intro gd hgd
    exact (Finset.mem_filter.mp hgd).2.1

private theorem assemble_nodup {cut : Finset Nat} (f : Context cut → Key)
    (choose : Row → Finset (Guard cut)) : (assemble f choose).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun r _ => (Finset.nodup_toList _).map
    (fun _ _ h => congrArg Piece.guard h), (Finset.nodup_toList _).imp ?_⟩
  intro r s diff e ha hb
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨g',_,same⟩ := List.mem_map.mp hb
  exact diff (congrArg Piece.body same).symm

private theorem charge_sublist {cut : Finset Nat} (weight : Piece cut → Nat)
    {left right : List (Piece cut)} (sub : left.Sublist right) :
    charge weight left ≤ charge weight right := by
  induction sub with
  | slnil => rfl
  | cons e _ ih => simp only [charge,List.map_cons,List.sum_cons] at ih ⊢; omega
  | cons_cons e _ ih => simp only [charge,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem assemble_guardsAt_le {cut : Finset Nat} (f : Context cut → Key)
    (weight : Piece cut → Nat) (es : List (Piece cut)) :
    charge weight (assemble f (guardsAt es)) ≤ charge weight es := by
  have sub : assemble f (guardsAt es) ⊆ es := by
    intro e he
    obtain ⟨x,hx,body,guard⟩ := mem_guardsAt.mp (mem_assemble.mp he).2
    have eq : x = e := by cases e; cases x; cases body; cases guard; rfl
    exact eq ▸ hx
  obtain ⟨order,same,kept⟩ := List.subperm_iff.mp ((assemble_nodup f _).subperm sub)
  exact (charge_sublist weight kept).trans_eq ((same.map weight).sum_eq)

private noncomputable def familyCharge {cut : Finset Nat} (weight : Piece cut → Nat)
    (r : Row) (gs : Finset (Guard cut)) : Nat :=
  charge weight (gs.toList.map (Piece.mk r))

private theorem charge_assemble {cut : Finset Nat} (f : Context cut → Key)
    (weight : Piece cut → Nat) (choose : Row → Finset (Guard cut)) :
    charge weight (assemble f choose) =
      ((demands f).toList.map (fun r => familyCharge weight r (choose r))).sum := by
  unfold assemble
  generalize (demands f).toList = rows
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,charge,List.map_append,List.sum_append] at ih ⊢
    exact congrArg (familyCharge weight r (choose r) + ·) ih

theorem independent_minimum {cut : Finset Nat} {f : Context cut → Key} {cap : Nat}
    (possible : ∀ r ∈ demands f, (coversFor f cap r).Nonempty) (weight : Piece cut → Nat) :
    ∃ es : List (Piece cut),
      (∀ e ∈ es, Legal f e ∧ (rowOf e).card ≤ cap) ∧ Covers f es ∧
      ∀ es' : List (Piece cut),
        (∀ e ∈ es', Legal f e ∧ (rowOf e).card ≤ cap ∧ ∃ b, active e.guard b) →
        Covers f es' → charge weight es ≤ charge weight es' := by
  classical
  have existsBest (r : Row) (hr : r ∈ demands f) :=
    Finset.exists_min_image (coversFor f cap r) (familyCharge weight r) (possible r hr)
  let choose (r : Row) : Finset (Guard cut) := if hr : r ∈ demands f then (existsBest r hr).choose else ∅
  have best (r : Row) (hr : r ∈ demands f) :
      choose r ∈ coversFor f cap r ∧
      ∀ gs ∈ coversFor f cap r, familyCharge weight r (choose r) ≤ familyCharge weight r gs := by
    simpa only [choose,dite_eq_left hr] using (existsBest r hr).choose_spec
  obtain ⟨legal,cover⟩ := covers_assemble (fun r hr => (best r hr).1)
  refine ⟨assemble f choose,legal,cover,?_⟩
  intro es' shapes covers'
  apply Nat.le_trans _ (assemble_guardsAt_le f weight es')
  rw [charge_assemble,charge_assemble]
  exact List.sum_le_sum (fun r hr =>
    (best r (Finset.mem_toList.mp hr)).2 _ (guardsAt_valid shapes covers' r))

private theorem charge_count {cut : Finset Nat} (es : List (Piece cut)) :
    charge (fun _ => 1) es = (compile es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [charge,compile,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem exact_optima {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) (cap : Nat) (possible : ∀ r ∈ demands f, (coversFor f cap r).Nonempty) :
    ∃ countBest bitsBest : CNF Nat,
      (∀ a, countBest.eval a = true ↔ Model f a) ∧ (∀ a, bitsBest.eval a = true ↔ Model f a) ∧
      (∀ c ∈ countBest, c.length ≤ cap) ∧ (∀ c ∈ bitsBest, c.length ≤ cap) ∧
      ∀ g : CNF Nat, (∀ a, g.eval a = true ↔ Model f a) → (∀ c ∈ g, c.length ≤ cap) →
        countBest.length ≤ g.length ∧ (encCNF bitsBest).length ≤ (encCNF g).length := by
  obtain ⟨esCount,countBounds,countCover,minCount⟩ := independent_minimum possible (fun _ => 1)
  obtain ⟨esBits,bitsBounds,bitsCover,minBits⟩ := independent_minimum possible bitWeight
  have capped (es : List (Piece cut)) (bounds : ∀ e ∈ es, Legal f e ∧ (rowOf e).card ≤ cap) :
      ∀ c ∈ compile es, c.length ≤ cap := by
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    simpa only [Finset.length_toList] using (bounds e he).2
  refine ⟨compile esCount,compile esBits,compile_exact (fun e he => (countBounds e he).1) countCover,
    compile_exact (fun e he => (bitsBounds e he).1) bitsCover,capped _ countBounds,capped _ bitsBounds,?_⟩
  intro g exactRep width
  obtain ⟨es,valid,cover,count,bits,fits⟩ := normalize stable exactRep
  have shapes (e : Piece cut) (he : e ∈ es) : Legal f e ∧ (rowOf e).card ≤ cap ∧ ∃ b, active e.guard b := by
    obtain ⟨legal,b,_,on⟩ := valid e he
    obtain ⟨c,hc,_,bound⟩ := fits e he
    exact ⟨legal,bound.trans (width c hc),b,on⟩
  exact ⟨(by simpa only [charge_count] using minCount es shapes cover : _ ≤ (compile es).length) |>.trans count,
    (by simpa only [← charge_encoding] using minBits es shapes cover : _ ≤ (encCNF (compile es)).length) |>.trans bits⟩

end CanonicalResidual.ProjectionWidth.GuardCover
