import BoxV2Irregular

/-! Check the fanout's actual CNF table on its original ports. The comparison
uses the existing wire soundness in both directions, not a new compiler. -/
namespace CanonicalResidual.Coverage.BoxV2Irregular.FanoutReplay

open Cslib.Logic.PL ProjectionWidth SemanticSupport ConflictTransversal ConflictFanout
open BinaryAffine (Lit blocked boundary binaryCore summary)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

def graph := named rawGraph
def out : CNF Nat := compiled graph
def ports : CNF Nat := portRows graph
def wires : CNF Nat := route (baseOf graph) id graph.2
def reference : CNF Nat := graph.2.map (fun (u,v) => [(u,false),(v,false)])
def palette : List Lit := ports.flatten

private theorem neg_form (r : Clause Nat) (h : r ∈ reference) :
    ∃ u v : Nat, r = [(u,false),(v,false)] := by
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp h
  exact ⟨u,v,rfl⟩

private theorem ref_models (a : Nat → Bool) : reference.eval a = true ↔ Independent a graph.2 := by
  rw [CNF.eval_eq_true_iff]
  simp only [reference,Independent,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,beq_iff_eq,Bool.or_false,Bool.or_eq_true]
  constructor
  · intro h e he ea
    exact (h e he).resolve_left (fun no => Bool.false_ne_true (no.symm.trans ea))
  · intro h e he
    cases aa : a e.1
    · exact Or.inl rfl
    · exact Or.inr (h e he aa)

private theorem loopless : ∀ e ∈ graph.2, e.1 ≠ e.2 := by
  have check : graph.2.all (fun (u,v) => u != v) = true := by decide +kernel
  exact fun e he => bne_iff_ne.mp (List.all_eq_true.mp check e he)

private theorem out_binary : binaryCore out = wires := by decide +kernel
private theorem out_rows : ChoicePath.remaining out = ports := by decide +kernel

private theorem pin_geometry {l : Lit} (hl : l ∈ palette) :
    l.1 < baseOf graph ∧ Unate.flip l ∈ boundary out ∧ l.2 = true := by
  have check : palette.all (fun l =>
      decide (l.1 < baseOf graph) && (boundary out).contains (Unate.flip l) && l.2) = true :=
    by decide +kernel
  have h := List.all_eq_true.mp check l hl
  simp only [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem wires_exact (a : Nat → Bool) : Independent a graph.2 ↔
    ∃ w : Nat → Bool, (∀ v < baseOf graph, w v = a v) ∧ wires.eval w = true := by
  constructor
  · intro model
    exact forward (edge_scoped graph loopless) (fun _ h => h) (u := a) (fun _ _ => rfl) model
  · rintro ⟨w,same,model⟩
    exact backward (edge_scoped graph loopless) (t := id)
      (fun v hv yes => (same v hv).trans yes) model

private theorem fits_projection {pins : List Lit} (covered : pins ⊆ palette) :
    (∃ a, wires.eval a = true ∧ BoundaryStates.Fits a pins) ↔
      ∃ a, reference.eval a = true ∧ BoundaryStates.Fits a pins := by
  constructor
  · rintro ⟨a,model,pin⟩
    exact ⟨a,(ref_models a).mpr ((wires_exact a).mpr ⟨a,fun _ _ => rfl,model⟩),pin⟩
  · rintro ⟨a,model,pin⟩
    obtain ⟨w,eq,yes⟩ := (wires_exact a).mp ((ref_models a).mp model)
    exact ⟨w,yes,fun l hl => (eq _ (pin_geometry (covered hl)).1).trans (pin l hl)⟩

attribute [local irreducible] out

def table : CNF Nat := summary (binaryCore out) (boundary out)

private theorem table_summary : table = summary (binaryCore out) (boundary out) := by
  unfold table
  exact Eq.refl (summary (binaryCore out) (boundary out))

private theorem context_generic (f : CNF Nat) :
    ChoiceLearning.context f = (summary (binaryCore f) (boundary f),ChoicePath.remaining f) := rfl

private theorem context_view : ChoiceLearning.context out = (table,ChoicePath.remaining out) := by
  unfold table
  exact context_generic out

attribute [local irreducible] table

private theorem agrees {pins : List Lit} (covered : pins ⊆ palette) :
    blocked table pins = blocked reference pins := by
  have near : ∀ l ∈ pins, Unate.flip l ∈ boundary out := fun _ h => (pin_geometry (covered h)).2.1
  have pos : ∀ l ∈ pins, l.2 = true := fun _ h => (pin_geometry (covered h)).2.2
  have wideRef : ∀ r ∈ reference, r.length ≤ 2 := by
    intro r h
    obtain ⟨u,v,rfl⟩ := neg_form _ h
    exact Nat.le_refl _
  have wideWire : ∀ r ∈ wires, r.length ≤ 2 := by
    rw [← out_binary]
    exact BinaryAffine.binaryCore_width out
  have neg : blocked (summary reference (boundary out)) pins = blocked reference pins :=
    ChoiceLeaf.negative_pairs_blocked neg_form near pos
  rw [table_summary,out_binary,← neg]
  apply Bool.eq_iff_iff.mpr
  exact (BinaryAffine.summary_blocks_iff wideWire near).trans
    ((not_congr (fits_projection covered)).trans (BinaryAffine.summary_blocks_iff wideRef near).symm)

private theorem empty_trim : PinnedChoices.trim table [] ports = ports := by
  have check : palette.all (fun l => !blocked reference [l]) = true := by decide +kernel
  unfold PinnedChoices.trim
  conv_rhs => rw [← List.map_id ports]
  apply List.map_congr_left
  intro r hr
  apply List.filter_eq_self.mpr
  intro l hl
  have old : l ∈ palette := List.mem_flatten.mpr ⟨r,hr,hl⟩
  change (!blocked table [l]) = true
  rw [agrees (by simpa [List.subset_def] using old)]
  exact List.all_eq_true.mp check l old

private theorem site_scope (x : Site) (hx : x ∈ sites ports) : x.2 ∈ palette := by
  have live := List.mem_map_of_mem (f := Prod.snd) hx
  rwa [sites_values] at live

theorem actual_graph : directGraph out = graphWith reference ports := by
  unfold directGraph
  simp only [context_view,out_rows,empty_trim]
  unfold graphWith
  apply congrArg (Prod.mk (blocks ports))
  apply List.flatMap_congr
  intro x hx
  congr 1
  apply List.filter_congr
  intro y hy
  have pins : [x.2,y.2] ⊆ palette := by simp [List.subset_def,site_scope x hx,site_scope y hy]
  simp only [ChoicePath.compatible,agrees pins]

theorem zero_declines : DirectRecognition.solve 0 out = none := by
  have good : DirectRecognition.blockedBase out = false := by
    simp only [DirectRecognition.blockedBase,context_view]
    rw [agrees (List.nil_subset _)]
    decide +kernel
  have bad : DirectRecognition.check (graphWith reference ports) = false := by decide +native
  simp [DirectRecognition.solve,good,actual_graph,DirectRecognition.recognize,bad]

private theorem exception_lists_congr (a b : CNF Nat) (xs : List ChoicePair.Choice)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, ChoicePath.compatible a x.2 y.2 = ChoicePath.compatible b x.2 y.2) :
    ChoiceRelaxation.exceptions a (ChoiceMatching.tags a xs) =
      ChoiceRelaxation.exceptions b (ChoiceMatching.tags b xs) := by
  have conflict (x y : ChoicePair.Choice) (hx : x ∈ xs) (hy : y ∈ xs) :
      ChoiceMatching.conflict a x y = ChoiceMatching.conflict b x y := by
    unfold ChoiceMatching.conflict
    rw [same x hx y hy]
  have tags : ChoiceMatching.tags a xs = ChoiceMatching.tags b xs := by
    apply List.map_congr_left
    intro x hx
    congr 1
    unfold ChoiceMatching.label
    congr 1
    apply List.find?_congr
    intro y hy
    unfold ChoiceMatching.near
    rw [conflict x y hx hy]
    congr 1
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    constructor <;> rintro ⟨m,hm,hit⟩ <;> refine ⟨m,hm,?_⟩
    · simpa only [conflict x m hx hm,conflict m y hm hy] using hit
    · simpa only [conflict x m hx hm,conflict m y hm hy] using hit
  rw [tags]
  unfold ChoiceRelaxation.exceptions
  congr 1
  apply List.flatMap_congr
  intro x hx
  congr 1
  apply List.filter_congr
  intro y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  simp only [ChoiceRelaxation.mismatch,ChoiceMatching.checkPair,same p hp q hq]

private theorem option_scope (x : ChoicePair.Choice) (hx : x ∈ ChoicePair.options ports.zipIdx) :
    x.2 ∈ palette := by
  obtain ⟨d,hd,fromRow⟩ := List.mem_flatMap.mp hx
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fromRow
  have seen := List.mem_map_of_mem (f := Prod.fst) hd
  rw [List.zipIdx_map_fst] at seen
  exact List.mem_flatten.mpr ⟨d.1,seen,hl⟩

theorem not_single : ¬ ThreeGroupsOneException.WholeTableSingle out := by
  have raw : (ChoiceRelaxation.exceptions reference
      (ChoiceMatching.tags reference (ChoicePair.options ports.zipIdx))).length ≠ 1 := by
    decide +native
  intro h
  obtain ⟨e,one,_⟩ := h
  simp only [ThreeGroupsOneException.table,ThreeGroupsOneException.pool,ThreeGroupsOneException.liveRows,
    context_view,out_rows,empty_trim] at one
  have exactList := exception_lists_congr table reference (ChoicePair.options ports.zipIdx) (by
    intro x hx y hy
    unfold ChoicePath.compatible
    have pins : [x.2,y.2] ⊆ palette := by simp [List.subset_def,option_scope x hx,option_scope y hy]
    rw [agrees pins])
  rw [exactList] at one
  exact raw (congrArg List.length one)

end CanonicalResidual.Coverage.BoxV2Irregular.FanoutReplay

