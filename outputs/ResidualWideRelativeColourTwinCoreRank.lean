import ResidualWideRelativeColourTwinCoreNative
import ResidualWideRelativeColourPivotDecision

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open ColourApexFold.OpenTwinQuotient
open RelativePositiveBoundary.Barrier.ReadyImage (mutex mutexRow)
open PairCut.Ordered (ordered_mem)

set_option maxHeartbeats 550000

private theorem colour_mutex_present {g : Graph} {v : Nat} (live : v ∈ g.1)
    (c d : Color) (order : key v c < key v d) :
    mutexRow (key v c,key v d) ∈ (state g).2 := by
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨v,live,List.mem_map_of_mem
    (ordered_mem.mpr ⟨in_scope v c,in_scope v d,order⟩)⟩

theorem colour_state_keeps_all_labels (g : Graph) : XORSAT.labels (state g).1 ⊆ (state g).2.vars := by
  intro n shown
  obtain ⟨e,he,hn⟩ := XORSAT.mem_labels.mp shown
  have equationPresent : e ∈ g.1.dedup.map equation := he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp equationPresent
  have live := List.mem_dedup.mp hv
  obtain ⟨c,rfl⟩ := scope_mem.mp hn
  have firstOrder : key v 0 < key v 1 := by simp [key]
  have secondOrder : key v 0 < key v 2 := by simp [key]
  fin_cases c
  · exact CNF.mem_vars.mpr ⟨_,colour_mutex_present live 0 1 firstOrder,false,List.mem_cons_self⟩
  · exact CNF.mem_vars.mpr ⟨_,colour_mutex_present live 0 1 firstOrder,false,List.mem_cons_of_mem _ List.mem_cons_self⟩
  · exact CNF.mem_vars.mpr ⟨_,colour_mutex_present live 0 2 secondOrder,false,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem colour_state_compressed_rank (g : Graph) :
    (Packets.separate (AffineRelativeBasis.project (state g))).1.length = g.1.dedup.length := by
  let h : Graph := (g.1.dedup,[])
  let code := Function.Embedding.refl Nat
  have same : parityBoard code h = (state g).1 := by
    change g.1.dedup.map (taggedEquation code) = g.1.dedup.map equation
    apply List.map_congr_left
    intro v _
    change (⟨(scope v).map id,true⟩ : AffineEquation Nat) = ⟨scope v,true⟩
    rw [List.map_id]
  apply separate_colour_board_count (code := code) (g := h) (List.nodup_dedup _)
  intro a
  rw [same]
  exact project_preserves_visible _ (colour_state_keeps_all_labels g) a

private theorem literal_pair_edge (f : CNF Nat) {x : Nat} (hx : x ∈ f.vars) :
    (SAT.literalVertex f (x,true),SAT.literalVertex f (x,false)) ∈ (compactAttack f).2 := by
  let e : Edge := (SAT.literalVertex f (x,true),SAT.literalVertex f (x,false))
  have input : e ∈ SAT.coloringEdges f := by
    simp only [SAT.coloringEdges,List.mem_append,List.mem_flatMap]
    exact Or.inl (Or.inr ⟨x,hx,List.mem_cons_self⟩)
  have left : e.1 ∈ (SAT.toThreeColoring f).vertices :=
    List.mem_flatMap.mpr ⟨e,input,List.mem_cons_self⟩
  have right : e.2 ∈ (SAT.toThreeColoring f).vertices :=
    List.mem_flatMap.mpr ⟨e,input,List.mem_cons_of_mem _ List.mem_cons_self⟩
  have different : e.1 ≠ e.2 := by
    simp [e,SAT.literalVertex,Nat.pair_eq_pair]
  change e ∈ (SAT.toThreeColoring f).edges.filter (ColourApexFold.SquareParityPadding.keep (SAT.toThreeColoring f))
  exact List.mem_filter.mpr ⟨input,by simp [ColourApexFold.SquareParityPadding.keep,left,right,different]⟩

private theorem literals_on_same_edge {f : CNF Nat} {x y : Nat} {p q : Bool} (hx : x ∈ f.vars)
    (edge : (SAT.literalVertex f (x,p),SAT.literalVertex f (y,q)) ∈ (compactAttack f).2) : x = y := by
  have input : (SAT.literalVertex f (x,p),SAT.literalVertex f (y,q)) ∈ SAT.coloringEdges f :=
    (List.mem_filter.mp edge).1
  simp only [SAT.coloringEdges,SAT.clauseEdges,SAT.stageEdges,SAT.variableEdges,List.mem_append,
    List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at input
  rcases input with (pal | ⟨z,_,vars⟩) | ⟨⟨cl,i⟩,_,ends | ⟨⟨lit,j⟩,_,stage⟩⟩
  · rcases pal with hi | hi | hi <;> simp [SAT.literalVertex,SAT.paletteVertex,Nat.pair_eq_pair] at hi
  · rcases vars with hi | hi | hi
    · have xIndex := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp (Prod.mk.inj hi).1).2).1
      have yIndex := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp (Prod.mk.inj hi).2).2).1
      exact (List.idxOf_inj hx).mp (xIndex.trans yIndex.symm)
    · simp [SAT.literalVertex,SAT.paletteVertex,Nat.pair_eq_pair] at hi
    · simp [SAT.literalVertex,SAT.paletteVertex,Nat.pair_eq_pair] at hi
  · rcases ends with hi | hi | hi | hi <;> simp [SAT.literalVertex,SAT.gadgetVertex,Nat.pair_eq_pair] at hi
  · rcases stage with hi | hi | hi | hi | hi <;> simp [SAT.literalVertex,SAT.gadgetVertex,Nat.pair_eq_pair] at hi

theorem collapsed_attack_many_vertices (f : CNF Nat) : f.numVars ≤ (collapsedAttack f).1.dedup.length := by
  let repr (x : Nat) := representative (compactAttack f) (SAT.literalVertex f (x,true))
  have inGraph {x : Nat} (hx : x ∈ f.distinctVars) :=
    ColourApexFold.SquareParityPadding.fromStandard_scoped (SAT.toThreeColoring f) _
      (literal_pair_edge f (CNF.mem_distinctVars.mp hx))
  have distinct : (f.distinctVars.map repr).Nodup := (CNF.nodup_distinctVars _).map_on (by
    intro x hx y hy eq
    have near := (representatives_equal_iff (inGraph hx).1 (inGraph hy).1).mp eq
    have linked := (ColourApexFold.adjacent_iff ..).mpr (Or.inl (literal_pair_edge f (CNF.mem_distinctVars.mp hx)))
    have between : adjacent (compactAttack f) (SAT.literalVertex f (y,true)) (SAT.literalVertex f (x,false)) = true :=
      (near _ (inGraph hx).2).symm.trans linked
    rcases (ColourApexFold.adjacent_iff ..).mp between with xy | yx
    · exact (literals_on_same_edge (CNF.mem_distinctVars.mp hy) xy).symm
    · exact literals_on_same_edge (CNF.mem_distinctVars.mp hx) yx)
  have count := distinct.length_le_of_subset (fun _ hv => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact List.mem_dedup.mpr (representative_survives (inGraph hx).1))
  simpa only [collapsedAttack,List.length_map,CNF.length_distinctVars] using count

theorem collapsed_attack_budget_rejects (f : CNF Nat) {k : Nat} (large : k < f.numVars) :
    AffineRelativeBasis.solveBudget k (Packets.separate (AffineRelativeBasis.project (state (collapsedAttack f)))) = none := by
  let input := Packets.separate (AffineRelativeBasis.project (state (collapsedAttack f)))
  change AffineRelativeBasis.solveBudget k input = none
  cases found : AffineRelativeBasis.solveBudget k input with
  | none => rfl
  | some a =>
    have checked : (AffineRelativeBasis.solveBudget k input).isSome = true := by rw [found]; rfl
    have fit := ((AffineRelativeBasis.solveBudget_domain k input).mp checked).1
    change (Packets.separate (AffineRelativeBasis.project (state (collapsedAttack f)))).1.length ≤ k at fit
    rw [colour_state_compressed_rank] at fit
    exact (Nat.not_le_of_lt (large.trans_le (collapsed_attack_many_vertices f)) fit).elim

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
