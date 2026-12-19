import ResidualAffinePhaseMaskPentadScan

/-! Five rank-three clauses cannot force two independent affine equations. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineClauseVolume (Covered bad worlds mem_worlds nonempty_worlds)
open DenialRank (Entails RankAtLeast covered_prepend read_world)
open PairHalf (holds_cons affine_half)

private theorem rejected_bound {s : Finset Nat} {F : Equations} {f : CNF Nat} (base : Covered s F)
    (scope : ∀ c ∈ f, Covered s (AffineClauseVolume.deny c)) (rank : ∀ c ∈ f, RankAtLeast F c 3) :
    8 * (AffineClauseVolume.rejected s F f).card ≤ f.length * (worlds s F).card := by
  induction f with
  | nil => simp [AffineClauseVolume.rejected]
  | cons c cs ih =>
    have head : 8 * (bad s F c).card ≤ (worlds s F).card :=
      DenialRank.bad_bound base (scope c List.mem_cons_self) (rank c List.mem_cons_self)
    have tail := ih (fun d hd => scope d (List.mem_cons_of_mem _ hd)) (fun d hd => rank d (List.mem_cons_of_mem _ hd))
    rw [DenialRank.rejected_cons,List.length_cons,Nat.succ_mul cs.length]
    refine (Nat.mul_le_mul_left 8 (Finset.card_union_le (bad s F c) (AffineClauseVolume.rejected s F cs))).trans ?_
    rw [Nat.mul_add]
    omega

theorem unique_consequence {F : Equations} {f : CNF Nat} {e g : Eqn} (size : f.length ≤ 5)
    (ranks : ∀ c ∈ f, RankAtLeast F c 3)
    (onE : XORSAT.Satisfiable (e::F)) (offE : XORSAT.Satisfiable (AffineWidthTwo.negate e::F))
    (onG : XORSAT.Satisfiable (g::F)) (offG : XORSAT.Satisfiable (AffineWidthTwo.negate g::F))
    (lawE : Entails F f e) (lawG : Entails F f g) :
    ∀ a : Assignment, F.Holds a → (e.Holds a ↔ g.Holds a) := by
  classical
  let s := (XORSAT.labels (g::e::F ++ f.flatMap AffineClauseVolume.deny)).toFinset
  have read (r : Eqn) (hr : r ∈ g::e::F ++ f.flatMap AffineClauseVolume.deny) (v : Nat) (hv : v ∈ r.vars) :
      v ∈ s := List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨r,hr,hv⟩)
  have namesE := read e (List.mem_cons_of_mem _ List.mem_cons_self)
  have namesG := read g List.mem_cons_self
  have base : Covered s F := fun r hr => read r (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_append_left _ hr)))
  have used (c : Row) (hc : c ∈ f) : Covered s (AffineClauseVolume.deny c) :=
    fun r hr => read r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,hc,hr⟩))))
  let A := SmallCoverage.survivors s F [] f
  let B := AffineClauseVolume.rejected s F f
  let W := worlds s F
  let E := worlds s (e::F)
  let G := worlds s (g::F)
  let I := worlds s (g::e::F)
  have bound : 8 * B.card ≤ f.length * W.card := rejected_bound base used ranks
  have sub : B ⊆ W := Finset.filter_subset _ _
  have remain : A = W \ B := by
    ext u
    simp only [A,B,W,SmallCoverage.survivors,AffineClauseVolume.rejected,List.nil_append,Finset.mem_sdiff,
      Finset.mem_filter,Bool.eq_false_iff]
    tauto
  have total : A.card + B.card = W.card := by
    rw [remain,Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]
  have minimum : 3 * W.card ≤ 8 * A.card := by
    have fixed := bound.trans (Nat.mul_le_mul_right W.card size)
    omega
  have pos : 0 < W.card := by
    obtain ⟨a,yes⟩ := onE
    exact Finset.card_pos.mpr ((nonempty_worlds base).mpr ⟨a,((holds_cons ..).mp yes).2⟩)
  have halfE : 2 * E.card = W.card := affine_half base namesE onE offE
  have halfG : 2 * G.card = W.card := affine_half base namesG onG offG
  have both : A ⊆ I := by
    intro a ha
    obtain ⟨inBoard,yes⟩ := Finset.mem_filter.mp ha
    have on : F.Holds (AffineClauseVolume.extend s a) := mem_worlds.mp inBoard
    exact mem_worlds.mpr ((holds_cons ..).mpr ⟨lawG _ on yes,(holds_cons ..).mpr ⟨lawE _ on yes,on⟩⟩)
  have noSplit : ¬ XORSAT.Satisfiable (AffineWidthTwo.negate g::e::F) := by
    intro opposite
    have nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
    have first : XORSAT.Satisfiable (g::e::F) :=
      (nonempty_worlds (covered_prepend (covered_prepend base namesE) namesG)).mp (nonempty.mono both)
    have halfI : 2 * I.card = E.card := affine_half (covered_prepend base namesE) namesG first opposite
    have subset := Finset.card_le_card both
    omega
  have subset : E ⊆ G := by
    intro a ha
    have contains := mem_worlds.mp ha
    have gTrue : g.Holds (AffineClauseVolume.extend s a) := by
      by_contra missing
      exact noSplit ⟨_,(holds_cons ..).mpr ⟨(AffineWidthTwo.negate_exact ..).mpr missing,contains⟩⟩
    exact mem_worlds.mpr ((holds_cons ..).mpr ⟨gTrue,((holds_cons ..).mp contains).2⟩)
  have same : E = G := Finset.eq_of_subset_of_card_le subset (by omega)
  intro a hypothesis
  have seeE := read_world (covered_prepend base namesE) a
  have seeG := read_world (covered_prepend base namesG) a
  have eq : (fun v : ↥s => a v) ∈ E ↔ (fun v : ↥s => a v) ∈ G := by rw [same]
  rw [seeE,seeG,holds_cons,holds_cons] at eq
  simpa [hypothesis] using eq

theorem learned_recovers {q : Query} {f : CNF Nat} {e : Eqn} (size : f.length = 5)
    (listed : f.Sublist (Quartet.pending q))
    (on : XORSAT.Satisfiable (e::q.1)) (off : XORSAT.Satisfiable (AffineWidthTwo.negate e::q.1))
    (law : Entails q.1 f e) :
    ∃ g ∈ learned q, ∀ a : Assignment, q.1.Holds a → (g.Holds a ↔ e.Holds a) := by
  have used : f ∈ groups q := groups_exact.mpr ⟨size,listed⟩
  have eligibleRows (c : Row) (hc : c ∈ f) := (groups_ready used c hc).2
  obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp
    (inspectReady_complete (q := (q.1,f)) (e := e) size eligibleRows on off law)
  have output : check ((q.1,f),g) = true := List.find?_some (p := fun g => check ((q.1,f),g))
    (by simpa [inspectReady,size] using hit)
  have small (c : Row) (hc : c ∈ f) := ((Quartet.eligible_exact ..).mp (eligibleRows c hc)).1.le
  have ranks (c : Row) (hc : c ∈ f) : RankAtLeast q.1 c 3 :=
    fun _ => ((Quartet.eligible_exact ..).mp (eligibleRows c hc)).2.2.ge
  obtain ⟨inside,outside,lawG⟩ := (check_exact (q := (q.1,f)) size.le small).mp output
  exact ⟨g,List.mem_filterMap.mpr ⟨f,used,hit⟩,unique_consequence size.le ranks inside outside on off lawG law⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Pentad
