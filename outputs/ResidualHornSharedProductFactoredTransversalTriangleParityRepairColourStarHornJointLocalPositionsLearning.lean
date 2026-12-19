import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointLocalPositions

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge adjacent)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

noncomputable section

attribute [local irreducible] model

private theorem pair_support_bound (q : Query) : (support q.1 ∪ support q.2).card ≤ 4 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (support_card q.1) (support_card q.2))

/-- A compatible local position keeps the associated two-unit Horn problem satisfiable. -/
theorem trial_accepts_locally {g h : ColourGraph} (strategy : Strategy g)
    {pins : Finset Nat} (budget : pins.card ≤ 6) {paint : Nat → Color}
    (position : strategy.position pins paint) (extra : ExtraEdges g h pins paint)
    {q : Query} (first : support q.1 ⊆ pins) (second : support q.2 ⊆ pins)
    (a : readsTest paint q.1) (b : readsTest paint q.2) :
    HornSAT.solve (trial (board h) q) = true :=
  (HornSAT.solve_eq_true_iff _).mpr ⟨trial_horn (board_horn h) q,model strategy pins paint,
    trial_exact.mpr ⟨model_pins_true first a,model_pins_true second b,
      local_board_model strategy budget position extra⟩⟩

theorem local_compiled_model {g h : ColourGraph} (strategy : Strategy g)
    {edgePins pins : Finset Nat} (edgeWidth : edgePins.card ≤ 2) (width : pins.card ≤ 4)
    (includesEdge : edgePins ⊆ pins) {paint : Nat → Color} (position : strategy.position pins paint)
    (extra : ExtraEdges g h edgePins paint) : (compiled h).eval (model strategy pins paint) = true := by
  unfold compiled
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨local_board_model strategy (width.trans (by decide)) position
    (extra_restrict extra includesEdge (fun _ _ => rfl)),?_⟩
  rw [CNF.eval_eq_true_iff]
  intro row used
  obtain ⟨q,chosen,rfl⟩ := List.mem_map.mp used
  have failed := (List.mem_filter.mp chosen).2
  apply implication_exact.mpr
  intro known
  let zone := support q.1 ∪ support q.2
  have cap : (pins ∪ zone).card ≤ 10 := (Finset.card_union_le _ _).trans
    ((Nat.add_le_add width (pair_support_bound q)).trans (by decide))
  have right : support (other q.2) ⊆ zone := by rw [support_other]; exact Finset.subset_union_right
  apply lift_head strategy (fixed := pins) (scope := zone) (p := paint) (t := other q.2) cap right
  intro next pos agreement
  apply reads_other.mpr
  intro tookSecond
  have left : support q.1 ⊆ zone := Finset.subset_union_left
  have tookFirst := test_at_extension (t := q.1) Finset.subset_union_left pos agreement
    (left.trans Finset.subset_union_right) known
  let needed := edgePins ∪ zone
  have within : needed ⊆ pins ∪ zone := Finset.union_subset_union includesEdge (fun _ a => a)
  have small : needed.card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add edgeWidth (pair_support_bound q))
  have newPos := strategy.restrict within pos
  have newExtra := extra_restrict extra (Finset.subset_union_left : edgePins ⊆ needed)
    (fun x seen => agreement x (includesEdge seen))
  have yes := trial_accepts_locally strategy small newPos newExtra
    (left.trans Finset.subset_union_right) (Finset.subset_union_right.trans Finset.subset_union_right)
    tookFirst tookSecond
  simp [rejects,yes] at failed

/-- The fixed vertices are empty for the source graph and may contain the two endpoints of an added edge. -/
structure Witnesses {g : ColourGraph} (strategy : Strategy g) (h : ColourGraph) where
  edgePins : Finset Nat
  edgeWidth : edgePins.card ≤ 2
  openPosition : ∃ p, strategy.position edgePins p ∧ ExtraEdges g h edgePins p
  oppositePosition : ∀ t : Test, ¬ ShortCycles.Original h t →
    ∃ p, strategy.position (edgePins ∪ support t) p ∧ ExtraEdges g h edgePins p ∧ readsTest p (other t)

private theorem model_original {g h : ColourGraph} {strategy : Strategy g} {pins : Finset Nat}
    {paint : Nat → Color} (extra : ExtraEdges g h pins paint) :
    ∀ t, ShortCycles.Original h t → model strategy pins paint (atomOf t) = true := by
  rintro ⟨k,u,v⟩ trueBefore
  apply (model_true _ _ _ _).mpr
  intro q position agree
  cases k with
  | false =>
    change u = v at trueBefore
    subst v
    rfl
  | true =>
    exact active_edge strategy extra position Finset.subset_union_left agree
      (Finset.mem_union_right _ (by simp [support])) (Finset.mem_union_right _ (by simp [support])) trueBefore

private theorem opposite_formula_model {g h : ColourGraph} {strategy : Strategy g}
    (w : Witnesses strategy h) {t : Test} (new : ¬ ShortCycles.Original h t) :
    ∃ σ : Nat → Bool, (compiled h).eval σ = true ∧ σ (atomOf (other t)) = true ∧ σ (atomOf t) = false ∧
      (∀ v, ShortCycles.Original h v → σ (atomOf v) = true) := by
  obtain ⟨p,live,extra,opposite⟩ := w.oppositePosition t new
  let fixed := w.edgePins ∪ support t
  have cap : fixed.card ≤ 4 := (Finset.card_union_le _ _).trans (Nat.add_le_add w.edgeWidth (support_card t))
  have old : w.edgePins ⊆ fixed := Finset.subset_union_left
  have now : support t ⊆ fixed := Finset.subset_union_right
  have wrong : model strategy fixed p (atomOf t) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have inFixed : fixed ∪ support t ⊆ fixed := Finset.union_subset (fun _ a => a) now
    have readOld := (model_true _ _ _ _).mp yes p (strategy.restrict inFixed live) (fun _ _ => rfl)
    exact reads_other.mp opposite readOld
  refine ⟨model strategy fixed p,local_compiled_model strategy w.edgeWidth cap old live extra,?_,wrong,?_⟩
  · apply model_pins_true (p := p) (s := fixed) (strategy := strategy) _ opposite
    rwa [support_other]
  · exact model_original (extra_restrict extra old (fun _ _ => rfl))

theorem rounds_only_original {g h : ColourGraph} {strategy : Strategy g}
    (w : Witnesses strategy h) (n : Nat) :
    ∀ t ∈ Probe.rounds (Joint.setup h) n, ShortCycles.Original h t := by
  induction n with
  | zero => simp [Probe.rounds]
  | succ n ih =>
    rw [Probe.rounds,Function.iterate_succ_apply']
    intro t used
    change t ∈ Probe.step (Joint.setup h,Probe.rounds (Joint.setup h) n) at used
    simp only [Probe.step] at used
    split at used
    · rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used).2 with previous | failed
      · exact ih t (List.contains_iff_mem.mp previous)
      · by_contra new
        obtain ⟨σ,comp,opposite,_,original⟩ := opposite_formula_model w new
        let state := (Joint.setup h,Probe.rounds (Joint.setup h) n)
        have formulaModel : (formula state).eval σ = true :=
          formula_eval.mpr ⟨comp,fun v seen => original v (ih v seen)⟩
        have yes := (HornSAT.solve_eq_true_iff _).mpr
          ⟨negate_horn (formula_horn (compiled_horn h)) t,σ,negate_eval.mpr ⟨opposite,formulaModel⟩⟩
        change (!HornSAT.solve (negateTest (formula state) t)) = true at failed
        rw [yes] at failed
        cases failed
    · exact ih t used

theorem finish_accepts_locally {g h : ColourGraph} {strategy : Strategy g} (w : Witnesses strategy h) :
    HornSAT.solve (Joint.finish h) = true := by
  obtain ⟨p,live,extra⟩ := w.openPosition
  let σ := model strategy w.edgePins p
  have base : (compiled h).eval σ = true := local_compiled_model strategy w.edgeWidth
    (w.edgeWidth.trans (by decide)) (fun _ a => a) live extra
  have keep : (Joint.finish h).eval σ = true :=
    formula_eval.mpr ⟨base,fun t used => model_original extra t (rounds_only_original w _ t used)⟩
  exact (HornSAT.solve_eq_true_iff _).mpr ⟨Joint.finish_horn h,σ,keep⟩

theorem finish_knows_only_original {g h : ColourGraph} {strategy : Strategy g}
    (w : Witnesses strategy h) {t : Test}
    (known : (knownFacts (Joint.finish h)).contains (atomOf t) = true) : ShortCycles.Original h t := by
  by_contra new
  obtain ⟨σ,base,_,wrong,original⟩ := opposite_formula_model w new
  have finishFit : (Joint.finish h).eval σ = true :=
    formula_eval.mpr ⟨base,fun v used => original v (rounds_only_original w _ v used)⟩
  change HornSAT.assignment (Joint.finish h) (atomOf t) = true at known
  have lower := HornSAT.assignment_le_of_eval (Joint.finish_horn h) finishFit (atomOf t)
  rw [known,wrong] at lower
  exact (by decide : ¬ true ≤ false) lower

theorem board_knows_only_original {g h : ColourGraph} {strategy : Strategy g}
    (w : Witnesses strategy h) {t : Test}
    (known : (knownFacts (board h)).contains (atomOf t) = true) : ShortCycles.Original h t := by
  by_contra new
  obtain ⟨σ,base,_,wrong,_⟩ := opposite_formula_model w new
  change HornSAT.assignment (board h) (atomOf t) = true at known
  have lower := HornSAT.assignment_le_of_eval (board_horn h) (compiled_keeps_board base) (atomOf t)
  rw [known,wrong] at lower
  exact (by decide : ¬ true ≤ false) lower

end

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions
