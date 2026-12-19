import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointNative
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCyclesRun

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (ShortCycleFree adjacent_iff)

set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

/-- Keep the vertex names and all original edges when extending a graph. -/
def ExtendsGraph (g h : ColourGraph) : Prop := g.1 ⊆ h.1 ∧ g.2 ⊆ h.2

private theorem star_of_extension {g h : ColourGraph} (ext : ExtendsGraph g h)
    {t : StarHorn.Triple} (star : hasStar g t = true) : hasStar h t = true := by
  obtain ⟨c,inG,first,second,third⟩ := has_star_exact.mp star
  have lift {u v : Nat} (edge : ColourApexFold.adjacent g u v = true) :
      ColourApexFold.adjacent h u v = true :=
    adjacent_iff.mpr ((adjacent_iff.mp edge).imp (ext.2 ·) (ext.2 ·))
  exact has_star_exact.mpr ⟨c,ext.1 inG,lift first,lift second,lift third⟩

theorem rule_subset {g h : ColourGraph} (ext : ExtendsGraph g h) : rules g ⊆ rules h := by
  have names : g.1.dedup ⊆ h.1.dedup :=
    fun _ seen => List.mem_dedup.mpr (ext.1 (List.mem_dedup.mp seen))
  have ps : pairs g.1.dedup ⊆ pairs h.1.dedup := by
    rintro ⟨u,v⟩ used
    exact mem_pairs.mpr ((mem_pairs.mp used).imp (names ·) (names ·))
  have ts : triples g.1.dedup ⊆ triples h.1.dedup := by
    rintro ⟨u,v,w⟩ used
    obtain ⟨p,q,r⟩ := mem_triples.mp used
    exact mem_triples.mpr ⟨names p,names q,names r⟩
  intro rule present
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter] at present ⊢
  rcases present with ⟨v,used,found⟩ | ⟨e,used,found⟩ | ⟨e,used,found⟩ |
    ⟨t,used,found⟩ | ⟨t,⟨used,star⟩,found⟩
  · exact .inl ⟨v,names used,found⟩
  · exact .inr (.inl ⟨e,ext.2 used,found⟩)
  · exact .inr (.inr (.inl ⟨e,ps used,found⟩))
  · exact .inr (.inr (.inr (.inl ⟨t,ts used,found⟩)))
  · exact .inr (.inr (.inr (.inr ⟨t,⟨ts used,star_of_extension ext star⟩,found⟩)))

theorem board_restrict {g h : ColourGraph} (ext : ExtendsGraph g h) {v : Nat → Bool}
    (model : (board h).eval v = true) : (board g).eval v = true :=
  (board_exact g v).mpr (fun r present => (board_exact h v).mp model r (rule_subset ext present))

theorem rejects_of_extension {g h : ColourGraph} (ext : ExtendsGraph g h) {q : Query}
    (fails : rejects (board g) q = true) : rejects (board h) q = true := by
  have rejected : HornSAT.solve (trial (board h) q) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,v,model⟩ := (HornSAT.solve_eq_true_iff _).mp yes
    obtain ⟨first,second,old⟩ := trial_exact.mp model
    have pass := (HornSAT.solve_eq_true_iff _).mpr
      ⟨trial_horn (board_horn g) q,v,trial_exact.mpr ⟨first,second,board_restrict ext old⟩⟩
    simp [rejects,pass] at fails
  simp [rejects,rejected]

theorem target_listed {g : ColourGraph} (kind : Bool) {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) :
    (kind,(u,v)) ∈ targets g := by
  apply List.mem_dedup.mpr
  refine List.mem_flatMap.mpr ⟨(u,v),mem_pairs.mpr ⟨List.mem_dedup.mpr hu,List.mem_dedup.mpr hv⟩,?_⟩
  cases kind <;> simp

theorem targets_subset {g h : ColourGraph} (ext : ExtendsGraph g h) : targets g ⊆ targets h := by
  rintro ⟨kind,u,v⟩ seen
  obtain ⟨⟨a,b⟩,live,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp seen)
  have same : u = a ∧ v = b := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
    exact listed.elim And.right And.right
  obtain ⟨rfl,rfl⟩ := same
  obtain ⟨ha,hb⟩ := mem_pairs.mp live
  exact target_listed kind (ext.1 (List.mem_dedup.mp ha)) (ext.1 (List.mem_dedup.mp hb))

theorem compiled_keeps_board {g : ColourGraph} {v : Nat → Bool}
    (model : (compiled g).eval v = true) : (board g).eval v = true := by
  unfold compiled at model
  exact (Bool.and_eq_true_iff.mp ((CNF.eval_append _ _ _).symm ▸ model)).1

theorem compiled_restrict {g h : ColourGraph} (ext : ExtendsGraph g h) {v : Nat → Bool}
    (model : (compiled h).eval v = true) : (compiled g).eval v = true := by
  unfold compiled
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨board_restrict ext (compiled_keeps_board model),?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c used
  obtain ⟨q,chosen,rfl⟩ := List.mem_map.mp used
  obtain ⟨listed,rejected⟩ := List.mem_filter.mp chosen
  obtain ⟨first,second⟩ := mem_combinations.mp listed
  exact implication_exact.mpr (compiled_carries_implication
    (mem_combinations.mpr ⟨targets_subset ext first,targets_subset ext second⟩)
    (rejects_of_extension ext rejected) model)

theorem opposite_trial_rejects_of_extension {g h : ColourGraph} (ext : ExtendsGraph g h) {t : Test}
    (failed : HornSAT.solve (negateTest (compiled g) t) = false) :
    HornSAT.solve (negateTest (compiled h) t) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨_,v,valid⟩ := (HornSAT.solve_eq_true_iff _).mp yes
  obtain ⟨assumption,model⟩ := negate_eval.mp valid
  have pass := (HornSAT.solve_eq_true_iff _).mpr
    ⟨negate_horn (compiled_horn g) t,v,negate_eval.mpr ⟨assumption,compiled_restrict ext model⟩⟩
  rw [failed] at pass
  cases pass

theorem learned_of_failed_trial {g : ColourGraph} {t : Test} (listed : t ∈ targets g)
    (failed : HornSAT.solve (negateTest (compiled g) t) = false)
    (pass : HornSAT.solve (finish g) = true) : t ∈ learned (setup g) := by
  have extended : HornSAT.solve (negateTest (finish g) t) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,v,valid⟩ := (HornSAT.solve_eq_true_iff _).mp yes
    obtain ⟨assumption,model⟩ := negate_eval.mp valid
    have old : (compiled g).eval v = true := (formula_eval.mp model).1
    have newly := (HornSAT.solve_eq_true_iff _).mpr
      ⟨negate_horn (compiled_horn g) t,v,negate_eval.mpr ⟨assumption,old⟩⟩
    rw [failed] at newly
    cases newly
  have supported : t ∈ advance (setup g) (learned (setup g)) := by
    change t ∈ (if HornSAT.solve (finish g) then
      (targets g).filter (acceptsFact (finish g) (learned (setup g))) else learned (setup g))
    rw [ite_eq_left pass]
    exact List.mem_filter.mpr ⟨listed,by simp [acceptsFact,extended]⟩
  exact learned_fixed (setup g) ▸ supported

theorem opposite_trials_refute {g : ColourGraph} {t : Test}
    (listed : other t ∈ targets g)
    (one : HornSAT.solve (negateTest (compiled g) t) = false)
    (two : HornSAT.solve (negateTest (compiled g) (other t)) = false) :
    HornSAT.solve (finish g) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have learnedOpposite := learned_of_failed_trial listed two pass
  obtain ⟨_,v,model⟩ := (HornSAT.solve_eq_true_iff _).mp pass
  have values := (formula_eval (s := (setup g,learned (setup g)))).mp model
  have impossible : (negateTest (compiled g) t).eval v = true :=
    negate_eval.mpr ⟨values.2 _ learnedOpposite,values.1⟩
  have yes := (HornSAT.solve_eq_true_iff _).mpr ⟨negate_horn (compiled_horn g) t,v,impossible⟩
  rw [one] at yes
  cases yes

theorem portable_refutation {g h : ColourGraph} (ext : ExtendsGraph g h) {t : Test}
    (listed : other t ∈ targets g)
    (one : HornSAT.solve (negateTest (compiled g) t) = false)
    (two : HornSAT.solve (negateTest (compiled g) (other t)) = false) :
    HornSAT.solve (finish h) = false :=
  opposite_trials_refute (targets_subset ext listed)
    (opposite_trial_rejects_of_extension ext one) (opposite_trial_rejects_of_extension ext two)

theorem compiled_keeps_original_model {g : ColourGraph} (free : ShortCycleFree g) :
    (compiled g).eval (ShortCycles.reads (ShortCycles.baseRelations free)) = true := by
  unfold compiled
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨ShortCycles.reads_board _,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c used
  obtain ⟨q,chosen,rfl⟩ := List.mem_map.mp used
  have rejected := (List.mem_filter.mp chosen).2
  apply implication_exact.mpr
  intro onLeft
  apply (ShortCycles.reads_base free (other q.2)).mpr
  by_contra missing
  have real : ShortCycles.Original g q.1 := (ShortCycles.reads_base free q.1).mp onLeft
  have before : ∀ t ∈ [q.1], ShortCycles.Original g t := by
    intro t found
    obtain rfl := List.mem_singleton.mp found
    exact real
  have survives := ShortCycles.opposite_trial_survives free before missing
  obtain ⟨_,v,model⟩ := (HornSAT.solve_eq_true_iff _).mp survives
  obtain ⟨onRight,formulaModel⟩ := negate_eval.mp model
  have twice : other (other q.2) = q.2 := by
    rcases q.2 with ⟨kind,u,w⟩
    cases kind <;> rfl
  rw [twice] at onRight
  obtain ⟨boardModel,fact⟩ := (formula_eval (s := (Probe.setup g,[q.1]))).mp formulaModel
  have yes := (HornSAT.solve_eq_true_iff _).mpr
    ⟨trial_horn (board_horn g) q,v,trial_exact.mpr ⟨fact _ List.mem_cons_self,onRight,boardModel⟩⟩
  simp [rejects,yes] at rejected

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint
