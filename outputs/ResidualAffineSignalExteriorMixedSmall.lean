import ResidualAffineSignalExteriorMixed

/-! At most three positive profiles are reconstructed by affine parity and
joint support on pairs of coordinates. Consequently a four-profile
exterior table never fails for lack of a summary. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.Small

open Cslib Cslib.Logic.PL
open PhaseJoin
open TwoTerminal (Names outsideRows mem_outside)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases rowYes row_yes_exact accepts hull hull_shape hull_accepts hull_implies)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (replies phase prepare positives positives_subset sites)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (localState)

set_option maxRecDepth 6600
set_option maxHeartbeats 2500000

def Stamped (ns : Names) (p : Pins) : Prop := p = ns.map fun v => (v,AffineHull.bit p v)

theorem stamped_map (ns : Names) (a : Nat → Bool) : Stamped ns (ns.map fun v => (v,a v)) := by
  apply List.map_congr_left
  intro v used
  exact congrArg (v,·) (stamp_reads used).symm

theorem stamped_eq {ns : Names} {p q : Pins} (hp : Stamped ns p) (hq : Stamped ns q)
    (same : ∀ v ∈ ns,AffineHull.bit p v = AffineHull.bit q v) : p = q :=
  hp.trans ((List.map_congr_left fun v hv => congrArg (v,·) (same v hv)).trans hq.symm)

theorem selection_sublist (ps : Phases) (u : Nat → Bool) : (AffineHull.selection ps u).Sublist ps := by
  simpa only [AffineHull.selection,List.zipIdx_map_fst] using
    (List.filter_sublist (l := ps.zipIdx) (p := fun p => u (label p.2))).map Prod.fst

theorem odd_small {ps : Phases} (cap : ps.length ≤ 4) (parity : AffineHull.odd ps = true) :
    (∃ x, ps = [x]) ∨ (∃ x y z, ps = [x,y,z]) := by
  rcases ps with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
  · contradiction
  · exact Or.inl ⟨a,rfl⟩
  · contradiction
  · exact Or.inr ⟨a,b,c,rfl⟩
  · have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at cap; omega)
    subst tail
    contradiction

private theorem eq_flip (b c : Bool) : b = !c ↔ b ≠ c := by
  cases b <;> cases c <;> decide

theorem pair_supported {ns : Names} {positive : Phases} {p : Pins}
    (stamped : ∀ r ∈ positive,Stamped ns r) (form : Stamped ns p)
    (admitted : accepts (hull ns positive) p = true) {v w : Nat} (hv : v ∈ ns) (hw : w ∈ ns) :
    ∃ r ∈ positive,AffineHull.bit r v = AffineHull.bit p v ∧ AffineHull.bit r w = AffineHull.bit p w := by
  classical
  by_contra missing
  let r : Clause Nat := [(v,!AffineHull.bit p v),(w,!AffineHull.bit p w)]
  have shape : ∀ l ∈ r,l.1 ∈ ns := by
    intro l seen
    rcases List.mem_cons.mp seen with rfl | seen
    · exact hv
    · obtain rfl := List.mem_singleton.mp seen
      exact hw
  have reads {t : Pins} (st : Stamped ns t) :
      rowYes t r = true ↔ AffineHull.bit t v ≠ AffineHull.bit p v ∨ AffineHull.bit t w ≠ AffineHull.bit p w := by
    have run := (congrArg (rowYes · r) st).trans (row_yes_exact shape (AffineHull.bit t))
    rw [run]
    simp only [r,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true,
      Literal.eval_eq_true_iff,eq_flip]
  have acceptsRow {t : Pins} (seen : t ∈ positive) : rowYes t r = true := by
    apply (reads (stamped t seen)).mpr
    by_cases same : AffineHull.bit t v = AffineHull.bit p v
    · exact Or.inr fun other => missing ⟨t,seen,same,other⟩
    · exact Or.inl same
  have allowed : accepts [r] p = true := hull_implies
    (fun row used => by
      obtain rfl := List.mem_singleton.mp used
      exact ⟨Nat.le_refl 2,shape⟩) (fun _ seen => by simpa [accepts] using acceptsRow seen) admitted
  have hit : rowYes p r = true := by simpa [accepts] using allowed
  exact ((reads form).mp hit).elim (fun bad => bad rfl) (fun bad => bad rfl)

theorem xor_matches (b x y z : Bool) (value : b = x + (y + z)) :
    (b = x ∧ b = y ∧ b = z) ∨ (b = x ∧ y ≠ b ∧ z ≠ b) ∨
      (b = y ∧ x ≠ b ∧ z ≠ b) ∨ (b = z ∧ x ≠ b ∧ y ≠ b) := by
  revert value
  cases b <;> cases x <;> cases y <;> cases z <;> decide

theorem candidates_exact_three {ns : Names} {positive : Phases} {p : Pins}
    (form : Stamped ns p) (stamped : ∀ r ∈ positive,Stamped ns r) (cap : positive.length ≤ 3) :
    Admits (candidates (ns,positive)) p ↔ p ∈ positive := by
  constructor
  · rintro ⟨aff,binary⟩
    obtain ⟨u,parity,values⟩ := (AffineHull.equations_exact (ns,positive) _).mp aff
    have selected := selection_sublist positive u
    have length : (AffineHull.selection positive u).length ≤ 4 := selected.length_le.trans (by omega)
    rcases odd_small length parity with ⟨x,single⟩ | ⟨x,y,z,triple⟩
    · have used : x ∈ positive := selected.subset (by simp [single])
      have px : p = x := stamped_eq form (stamped x used) fun v hv => by
        simpa [single,AffineHull.blend] using values v hv
      exact px ▸ used
    · have full : AffineHull.selection positive u = positive :=
        selected.eq_of_length_le (by simpa [triple] using cap)
      have all : positive = [x,y,z] := full.symm.trans triple
      have hx : x ∈ positive := by simp [all]
      have hy : y ∈ positive := by simp [all]
      have hz : z ∈ positive := by simp [all]
      have witness {r : Pins} (hr : r ∈ positive) {v : Nat} (hv : v ∈ ns)
          (unique : ∀ t ∈ positive,AffineHull.bit t v = AffineHull.bit p v → t = r) : p ∈ positive := by
        have same : p = r := stamped_eq form (stamped r hr) fun w hw => by
          obtain ⟨t,ht,hit,other⟩ := pair_supported stamped form binary hv hw
          exact (unique t ht hit ▸ other).symm
        exact same ▸ hr
      by_cases same : ∀ v ∈ ns,AffineHull.bit p v = AffineHull.bit x v
      · exact (stamped_eq form (stamped x hx) same) ▸ hx
      · have diff : ∃ v ∈ ns,AffineHull.bit p v ≠ AffineHull.bit x v := by
          simpa only [not_forall,exists_prop] using same
        obtain ⟨v,hv,diff⟩ := diff
        have equal : AffineHull.bit p v = AffineHull.bit x v + (AffineHull.bit y v + AffineHull.bit z v) := by
          simpa [triple,AffineHull.blend] using values v hv
        rcases xor_matches _ _ _ _ equal with both | onlyX | onlyY | onlyZ
        · exact (diff both.1).elim
        · exact (diff onlyX.1).elim
        · apply witness hy hv
          intro t used hit
          rw [all,List.mem_cons,List.mem_cons,List.mem_singleton] at used
          rcases used with rfl | rfl | rfl
          · exact (onlyY.2.1 hit).elim
          · rfl
          · exact (onlyY.2.2 hit).elim
        · apply witness hz hv
          intro t used hit
          rw [all,List.mem_cons,List.mem_cons,List.mem_singleton] at used
          rcases used with rfl | rfl | rfl
          · exact (onlyZ.2.1 hit).elim
          · exact (onlyZ.2.2 hit).elim
          · rfl
  · intro used
    exact ⟨AffineHull.contains_positive (q := (ns,positive)) used,hull_accepts used⟩

theorem summarize_three {ns : Names} {phases positive : Phases} (subset : positive ⊆ phases)
    (stamped : ∀ p ∈ phases,Stamped ns p) (small : positive.dedup.length ≤ 3) :
    (summarize (ns,phases,positive)).isSome = true := by
  apply (summarize_iff subset).mpr
  let sample := positive.dedup
  have form : ∀ p ∈ sample,Stamped ns p := fun p hp => stamped p (subset (List.mem_dedup.mp hp))
  refine ⟨candidates (ns,sample),⟨fun _ used => AffineHull.equations_scope used,hull_shape _ _⟩,?_⟩
  exact fun p used => (candidates_exact_three (stamped p used) form small).trans List.mem_dedup

private theorem summarize_four_sublist {ns : Names} {phases positive : Phases} (subset : positive.Sublist phases)
    (stamped : ∀ p ∈ phases,Stamped ns p) (cap : phases.length ≤ 4) :
    (summarize (ns,phases,positive)).isSome = true := by
  by_cases small : positive.length ≤ 3
  · exact summarize_three subset.subset stamped ((List.dedup_sublist _).length_le.trans small)
  · have eq : positive = phases := subset.eq_of_length_le (by omega)
    subst positive
    apply (summarize_iff (List.Subset.refl phases)).mpr
    exact ⟨([],[]),by simp [Scoped],fun p used => by simp [Admits,AffineSystem.Holds,accepts,used]⟩

theorem summarize_four {ns : Names} {phases positive : Phases} (subset : positive ⊆ phases)
    (stamped : ∀ p ∈ phases,Stamped ns p) (cap : phases.dedup.length ≤ 4) :
    (summarize (ns,phases,positive)).isSome = true := by
  let domain := phases.dedup
  let kept := domain.filter positive.contains
  have filtered : kept.Sublist domain := List.filter_sublist
  have canonical : ∀ p ∈ domain,Stamped ns p := fun p hp => stamped p (List.mem_dedup.mp hp)
  obtain ⟨g,scope,exactOn⟩ := (summarize_iff filtered.subset).mp (summarize_four_sublist filtered canonical cap)
  apply (summarize_iff subset).mpr
  refine ⟨g,scope,fun p hp => (exactOn p (List.mem_dedup.mpr hp)).trans ?_⟩
  simp [kept,domain,hp]

theorem inspect_isSome_iff {k : Nat} {base : CNF Nat} {q : State} {ns : Names}
    (thin : ProjectedPins.Binary base) :
    (inspect k base q ns).isSome = true ↔ (ProjectedPins.projection base ns).length ≤ 4 ∧
      ∀ p ∈ ProjectedPins.projection base ns,(phase k (prepare q ns) p).isSome = true := by
  let ps := ProjectedPins.projection base ns
  have stamped : ∀ p ∈ ps, Stamped ns p := by
    intro p used
    obtain ⟨a,_,rfl⟩ := (ProjectedPins.projection_exact thin ns p).mp used
    exact stamped_map ns a
  have answered : ((replies k (prepare q ns) ps).all (fun r => r.2.isSome) = true) ↔
      ∀ p ∈ ps, (phase k (prepare q ns) p).isSome = true := by
    simp only [replies,List.all_eq_true,List.forall_mem_map]
  rw [inspect,ProjectedPins.run_exact thin]
  by_cases size : ps.length ≤ 4
  · have run : ProjectedPins.fit 4 (ProjectedPins.projection base ns) = some ps := by simp [ProjectedPins.fit,size,ps]
    rw [run,Option.bind_some,fromPhases]
    change _ ↔ ps.length ≤ 4 ∧ ∀ p ∈ ps,(phase k (prepare q ns) p).isSome = true
    rw [and_iff_right size]
    by_cases done : ∀ p ∈ ps,(phase k (prepare q ns) p).isSome = true
    · have found := summarize_four (positives_subset k (prepare q ns) ps) stamped
        ((List.dedup_sublist _).length_le.trans size)
      simpa only [answered.mpr done,ite_true,found,true_iff] using done
    · have fail := fun h => done (answered.mp h)
      simp only [ite_eq_right fail,Option.isSome_none,Bool.false_eq_true,done]
  · have run : ProjectedPins.fit 4 (ProjectedPins.projection base ns) = none := by simp [ProjectedPins.fit,ps,size]
    rw [run]
    change false = true ↔ ps.length ≤ 4 ∧ ∀ p ∈ ps,(phase k (prepare q ns) p).isSome = true
    simp only [size, false_and,Bool.false_eq_true]

theorem advance_isSome_iff {k : Nat} {s : State} (thin : ProjectedPins.Binary s.2) :
    (advance k s).isSome = true ↔ ∃ b ∈ sites s.1, (localState s b).1.isEmpty = false ∧
      let ns := ports s b
      let ps := ProjectedPins.projection (outsideRows s.2 b) ns
      ps.length ≤ 4 ∧ ∀ p ∈ ps,(phase k (prepare (localState s b) ns) p).isSome = true := by
  have fit : fits s.2 = true := List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  rw [advance,Option.isSome_map,MixedSummary.select,ite_eq_left fit]
  change ((sites s.1).findSome? (offer k s)).isSome ↔ _
  rw [List.findSome?_isSome_iff]
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  have outside : ProjectedPins.Binary (outsideRows s.2 b) := fun r hr => thin r (mem_outside.mp hr).1
  cases empty : (localState s b).1.isEmpty
  · simpa only [offer,empty,Bool.false_eq_true,ite_false,Option.isSome_map,true_and] using
      (inspect_isSome_iff (k := k) (q := localState s b) (ns := ports s b) outside)
  · simp [offer,empty]

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.Small
