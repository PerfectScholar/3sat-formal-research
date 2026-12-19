import ResidualPhaseChoiceHellyProductEntryProjection

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry

open Cslib Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize)

set_option maxHeartbeats 4800000
set_option maxRecDepth 13500

private theorem beq_image {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {g : α → β}
    (inj : Function.Injective g) (x y : α) : (g x == g y) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,inj.eq_iff]

private theorem contains_image {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] {g : α → β}
    (inj : Function.Injective g) (l : List α) (x : α) : (l.map g).contains (g x) = l.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,List.mem_map_of_injective inj]

private def liftSig (s : List Choice) : List Choice := s.map liftOffer

private theorem lift_sig_injective : Function.Injective liftSig := List.map_injective_iff.mpr lift_offer_injective

private def liftSupport (p : Lit × List Choice) : Lit × List Choice := (liftVal p.1,liftSig p.2)

private theorem signature_lift {src dst : Data} (h : Match src dst) {w : Lit} (hw : w ∈ src.1.2.1) :
    MaximalSupports.signature dst (liftVal w) = liftSig (MaximalSupports.signature src w) := by
  simp only [MaximalSupports.signature,MaximalSupports.supportOn,h.pool,liftSig,
    List.dedup_map_of_injective lift_offer_injective,List.filter_map]
  exact congrArg (List.map liftOffer) (List.filter_congr (p := supports dst.1 (liftVal w) ∘ liftOffer)
    (fun a ha => h.permits w hw a (List.mem_dedup.mp ha)))

private theorem support_tags_lift {src dst : Data} (h : Match src dst) :
    MaximalSupports.tagged dst = (MaximalSupports.tagged src).map liftSupport := by
  change (dst.1.2.1.map (fun w => (w,MaximalSupports.signature dst w))) = _
  rw [h.menu,List.map_map]
  simp only [MaximalSupports.tagged,List.map_map]
  apply List.map_congr_left
  intro w hw
  exact Prod.ext rfl (signature_lift h hw)

private theorem support_keys_lift (ls : MaximalSupports.Tagged) :
    MaximalSupports.keys (ls.map liftSupport) = (MaximalSupports.keys ls).map liftSig := by
  simp only [MaximalSupports.keys,List.map_map,← List.dedup_map_of_injective lift_sig_injective]
  rfl

private theorem extends_lift (x y : List Choice) :
    MaximalSupports.strictlyExtends (liftSig x) (liftSig y) = MaximalSupports.strictlyExtends x y := by
  simp only [MaximalSupports.strictlyExtends,liftSig,List.length_map,List.all_map]
  exact congrArg (fun b => decide (x.length < y.length) && b)
    (all_agree (fun a _ => contains_image lift_offer_injective y a))

private theorem maxima_lift (ls : List (List Choice)) : MaximalSupports.maxima (ls.map liftSig) =
    (MaximalSupports.maxima ls).map liftSig := by
  simp only [MaximalSupports.maxima,List.filter_map]
  congr 1
  apply List.filter_congr
  intro s _
  simp only [Function.comp_apply,List.any_map]
  exact congrArg Bool.not (any_agree (fun t _ => extends_lift s t))

private theorem representative_lift (ls : MaximalSupports.Tagged) (s : List Choice) :
    MaximalSupports.representative (ls.map liftSupport) (liftSig s) =
      (MaximalSupports.representative ls s).map liftVal := by
  simp only [MaximalSupports.representative,List.find?_map,Option.map_map]
  rw [List.find?_congr (p₁ := (fun p : Lit × List Choice => p.2 == liftSig s) ∘ liftSupport)
    (fun p _ => beq_image lift_sig_injective p.2 s)]
  rfl

theorem retained_lift {src dst : Data} (h : Match src dst) :
    MaximalSupports.retained dst = (MaximalSupports.retained src).map liftVal := by
  simp only [MaximalSupports.retained,support_tags_lift h,support_keys_lift,maxima_lift,
    List.filterMap_map,List.map_filterMap,Function.comp_apply,representative_lift]

theorem Match.compress {src dst : Data} (h : Match src dst) : Match (MaximalSupports.compress src)
    (MaximalSupports.compress dst) :=
  ⟨retained_lift h,h.pool,h.together,fun w hw => h.permits w (MaximalSupports.retained_subset src hw)⟩

private theorem class_lift {src dst : Data} (h : Match src dst) {a : Choice} (ha : a ∈ src.2.2) :
    classOf dst (liftOffer a) = liftOffer (classOf src a) := by
  simp only [classOf,h.pool,List.find?_map]
  have tests : src.2.2.find? ((fun b => liftOffer a == b || !coherent dst.2.1 (liftOffer a) b) ∘ liftOffer) =
    src.2.2.find? (fun b => a == b || !coherent src.2.1 a b) := by
    apply List.find?_congr
    intro b hb
    simp [beq_image lift_offer_injective,h.together a ha b hb]
  rw [tests]
  cases src.2.2.find? (fun b => a == b || !coherent src.2.1 a b) <;> rfl

private def liftClass (p : Choice × Choice) : Choice × Choice := (liftOffer p.1,liftOffer p.2)

private theorem class_tags_lift {src dst : Data} (h : Match src dst) : tagged dst = (tagged src).map liftClass := by
  simp only [tagged,h.pool,List.dedup_map_of_injective lift_offer_injective,List.map_map]
  apply List.map_congr_left
  intro a ha
  exact Prod.ext (class_lift h (List.mem_dedup.mp ha)) rfl

theorem Match.shape {src dst : Data} (h : Match src dst) : shape dst (tagged dst) = shape src (tagged src) := by
  simp only [ProductCoverage.shape,class_tags_lift h,List.all_map]
  apply all_agree
  intro a ha
  apply all_agree
  intro b hb
  obtain ⟨ha,_⟩ := tagged_spec.mp ha
  obtain ⟨hb,_⟩ := tagged_spec.mp hb
  simp [liftClass,h.together _ ha _ hb,beq_image lift_offer_injective,bne]

private theorem cell_keys_lift (ls : Tagged) : keys (ls.map liftClass) = (keys ls).map liftOffer := by
  simp only [keys,List.map_map,← List.dedup_map_of_injective lift_offer_injective]
  rfl

private theorem block_lift (ls : Tagged) (k : Choice) : block (ls.map liftClass) (liftOffer k) =
    liftSig (block ls k) := by
  simp only [block,List.filter_map,List.map_map,liftSig]
  rw [List.filter_congr (p := (fun t : Choice × Choice => t.1 == liftOffer k) ∘ liftClass)
    (fun p _ => beq_image lift_offer_injective p.1 k)]
  rfl

private theorem cells_lift {src dst : Data} (h : Match src dst) : cells (tagged dst) = (cells (tagged src)).map liftSig := by
  simp only [cells,class_tags_lift h,cell_keys_lift,List.map_map]
  exact List.map_congr_left (fun k _ => block_lift _ k)

private theorem separate_lift {src dst : Data} (h : Match src dst) {w v : Lit} (hw : w ∈ src.1.2.1) (hv : v ∈ src.1.2.1) :
    separated dst (cells (tagged dst)) (liftVal w) (liftVal v) = separated src (cells (tagged src)) w v := by
  simp only [separated,cells_lift h,List.any_map]
  apply any_agree
  intro cs seen
  simp only [liftSig,List.any_map,Function.comp_apply]
  have sub (a : Choice) (ha : a ∈ cs) : a ∈ src.2.2 := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp seen
    exact (block_spec.mp ha).1
  congr 1
  apply any_agree
  intro a ha
  simp only [Function.comp_apply,h.permits w hw a (sub a ha),h.permits v hv a (sub a ha)]

theorem Match.disjoint {src dst : Data} (h : Match src dst) :
    disjoint dst (cells (tagged dst)) = disjoint src (cells (tagged src)) := by
  simp only [ProductCoverage.disjoint,h.menu,List.dedup_map_of_injective lift_value_injective,List.all_map]
  apply all_agree
  intro w hw
  apply all_agree
  intro v hv
  simp only [Function.comp_apply,beq_image lift_value_injective,
    separate_lift h (List.mem_dedup.mp hw) (List.mem_dedup.mp hv)]

def reduceAtEntry (f : CNF Nat) : Data := MaximalSupports.compress (reduceEntry f)

theorem entry_wide_matches (f : CNF Nat) : Match (reduceWide f) (reduceAtEntry f) := (query_matches _).compress

theorem entry_wide_bounds (f : CNF Nat) : shape (reduceAtEntry f) (tagged (reduceAtEntry f)) = true ∧
    3 < (reduceAtEntry f).1.2.1.length ∧ disjoint (reduceAtEntry f) (cells (tagged (reduceAtEntry f))) = false := by
  have h := entry_wide_matches f
  obtain ⟨wide,overlap⟩ := reduce_wide_bounds f
  exact ⟨h.shape.trans (reduce_wide_shape f),by rw [h.menu,List.length_map]; exact wide,h.disjoint.trans overlap⟩

theorem entry_wide_exact (f : CNF Nat) : ¬ AllCoherent (reduceAtEntry f) ↔ f ∈ ThreeSAT :=
  (not_congr (entry_wide_matches f).all_coherent).trans (reduce_wide_exact f)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.Entry
