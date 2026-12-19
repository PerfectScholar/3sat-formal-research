import ResidualAffinePhaseMaskDenialAntichainSolve

/-! Two proper affine denial regions cover a live board exactly when they are complementary halves. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered deny deny_exact worlds mem_worlds nonempty_worlds bad extend)
open AffineRelativeBasis (holds_append)
open DenialRank (RankAtLeast rank_volume)

def Whole (F : Equations) (c : Row) : Prop := ∀ a : Assignment, F.Holds a → c.eval a = false

def CoverTwo (F : Equations) (c d : Row) : Prop :=
  ∀ a : Assignment, F.Holds a → c.eval a = false ∨ d.eval a = false

private theorem rank_positive {F : Equations} {c : Row} (proper : ¬ Whole F c) :
    1 ≤ (AffineRelativeBasis.select F (deny c)).length := by
  by_contra! h
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by omega : (AffineRelativeBasis.select F (deny c)).length ≤ 0))
  apply proper
  intro a on
  apply (deny_exact ..).mp
  apply (AffineRelativeBasis.select_exact F (deny c) a on).mp
  simp [empty,AffineSystem.Holds]

private theorem denial_live {F : Equations} {c d : Row} (cover : CoverTwo F c d)
    (notD : ¬ Whole F d) : XORSAT.Satisfiable (deny c ++ F) := by
  have missing : ∃ a : Assignment, F.Holds a ∧ d.eval a ≠ false := by
    by_contra! no
    exact notD no
  obtain ⟨a,on,no⟩ := missing
  exact ⟨a,(holds_append ..).mpr ⟨(deny_exact ..).mpr ((cover a on).resolve_right no),on⟩⟩

/-- Each proper covering denial is live and has relative codimension one. -/
theorem halves_of_cover {F : Equations} {c d : Row}
    (cover : CoverTwo F c d) (notC : ¬ Whole F c) (notD : ¬ Whole F d) :
    (XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = 1) ∧
    (XORSAT.Satisfiable (deny d ++ F) ∧ (AffineRelativeBasis.select F (deny d)).length = 1) := by
  classical
  have swapped : CoverTwo F d c := fun a on => (cover a on).symm
  have liveC := denial_live cover notD
  have liveD := denial_live swapped notC
  let e : AffineRows.Eqn := ⟨[],false⟩
  let s := (XORSAT.labels (e :: F ++ ([c,d] : CNF Nat).flatMap deny)).toFinset
  obtain ⟨board,_,seen⟩ := DenialRank.scope F [c,d] e
  have coveredC : Covered s (deny c) := seen c (by simp)
  have coveredD : Covered s (deny d) := seen d (by simp)
  have both : bad s F c ∪ bad s F d = worlds s F := by
    ext a
    simp only [bad,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun on =>
      (cover _ (mem_worlds.mp on)).elim (fun h => Or.inl ⟨on,h⟩) (fun h => Or.inr ⟨on,h⟩)⟩
  have sum := Finset.card_union_le (bad s F c) (bad s F d)
  rw [both] at sum
  have capacityC : 2 * (bad s F c).card ≤ (worlds s F).card :=
    DenialRank.bad_bound board coveredC (fun _ => rank_positive notC)
  have capacityD : 2 * (bad s F d).card ≤ (worlds s F).card :=
    DenialRank.bad_bound board coveredD (fun _ => rank_positive notD)
  have positive : 0 < (worlds s F).card := by
    obtain ⟨a,ha⟩ := liveC
    exact Finset.card_pos.mpr ((nonempty_worlds board).mpr ⟨a,((holds_append ..).mp ha).2⟩)
  have oneC : (AffineRelativeBasis.select F (deny c)).length = 1 := by
    have lower := rank_positive notC
    by_contra tooHigh
    have less : 4 * (bad s F c).card ≤ (worlds s F).card :=
      DenialRank.bad_bound board coveredC (k := 2) (fun _ => by omega)
    omega
  have oneD : (AffineRelativeBasis.select F (deny d)).length = 1 := by
    have lower := rank_positive notD
    by_contra tooHigh
    have less : 4 * (bad s F d).card ≤ (worlds s F).card :=
      DenialRank.bad_bound board coveredD (k := 2) (fun _ => by omega)
    omega
  exact ⟨⟨liveC,oneC⟩,⟨liveD,oneD⟩⟩

theorem complementary_of_cover {F : Equations} {c d : Row}
    (cover : CoverTwo F c d) (notC : ¬ Whole F c) (notD : ¬ Whole F d) :
    ∀ a : Assignment, F.Holds a → c.eval a = !(d.eval a) := by
  have ⟨⟨liveC,oneC⟩,⟨liveD,oneD⟩⟩ := halves_of_cover cover notC notD
  let e : AffineRows.Eqn := ⟨[],false⟩
  let s := (XORSAT.labels (e :: F ++ ([c,d] : CNF Nat).flatMap deny)).toFinset
  obtain ⟨board,_,seen⟩ := DenialRank.scope F [c,d] e
  have unit (r : Row) (used : r ∈ [c,d]) : 2 * (bad s F r).card = (worlds s F).card := by
    have card (live : XORSAT.Satisfiable (deny r ++ F)) :
        2^(AffineRelativeBasis.select F (deny r)).length * (bad s F r).card = (worlds s F).card := by
      rw [DenialRank.bad_eq_worlds]
      exact rank_volume board (seen r used) live
    rcases List.mem_cons.mp used with same | remains
    · subst r
      simpa [oneC] using card liveC
    · have same := List.mem_singleton.mp remains
      subst r
      simpa [oneD] using card liveD
  have closed (a : Assignment) (on : F.Holds a) : CNF.eval a [c,d] = false := by
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_false_iff]
    exact cover a on
  have separated := (Crossing.uniform_full (m := 2) (by decide) (by rfl) board seen unit).mp closed
  have apart := (List.pairwise_cons.mp separated).1 d (by simp)
  intro a on
  have covered := cover a on
  cases hc : c.eval a <;> cases hd : d.eval a <;> simp_all [CoverTwo,AffineClauseVolume.Apart]

theorem trim_rank {F : Equations} {c t : Row} (named : SharedAffineDenialReplay.Covers F c)
    (hit : MinimumClause.trim (SharedAffineDenialReplay.build F,c) = some t) :
    t.length = (AffineRelativeBasis.select F (deny c)).length := by
  have good : MinimumClause.live (SharedAffineDenialReplay.build F) c = true := by
    by_contra no
    simp [MinimumClause.trim,no] at hit
  have same : (MinimumClause.selected (SharedAffineDenialReplay.build F) c).reverse = t := by
    simpa [MinimumClause.trim,good] using hit
  have namedLength := congrArg List.length (MinimumClause.selected_denial named)
  simpa [← same,deny] using namedLength

theorem trim_singleton_of_half {F : Equations} {c : Row} (named : SharedAffineDenialReplay.Covers F c)
    (half : XORSAT.Satisfiable (deny c ++ F) ∧ (AffineRelativeBasis.select F (deny c)).length = 1) :
    ∃ l : Literal Nat, MinimumClause.trim (SharedAffineDenialReplay.build F,c) = some [l] := by
  let r := (MinimumClause.selected (SharedAffineDenialReplay.build F) c).reverse
  have hit : MinimumClause.trim (SharedAffineDenialReplay.build F,c) = some r := by
    rw [MinimumClause.trim,ite_eq_left ((MinimumClause.live_exact named).mpr half.1)]
  have size : r.length = 1 := (trim_rank named hit).trans half.2
  obtain ⟨l,eq⟩ := List.length_eq_one_iff.mp size
  exact ⟨l,eq ▸ hit⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.CollectiveDenial
