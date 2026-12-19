import ResidualAffineObservationRankPrivateGroupOverlap

/-! At exact mass one, a fibre is blocked precisely by a disjoint cover of live denials. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable Bits Covered Apart deny bad worlds rejected scopeOf)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PrivateGroupMass (locked directions bill charge_bounds_fibre)

set_option maxHeartbeats 2500000
set_option maxRecDepth 15500

private theorem failure_in {s : Finset Nat} {H : Equations} {g : CNF Nat} {b : Bits s} :
    b ∈ rejected s H g ↔ ∃ c ∈ g, b ∈ bad s H c := by
  classical
  induction g with
  | nil => simp [rejected]
  | cons c cs ih =>
    rw [DenialRank.rejected_cons,Finset.mem_union,ih]
    simp only [List.mem_cons]
    aesop

private theorem union_tightness {s : Finset Nat} {H : Equations} {g : CNF Nat} {m N : Nat}
    {w : Clause Nat → Nat} (positive : 0 < m)
    (each : ∀ c ∈ g, m * (bad s H c).card ≤ w c * N) :
    (m * (rejected s H g).card ≤ (g.map w).sum * N) ∧
      (m * (rejected s H g).card = (g.map w).sum * N ↔
        (∀ c ∈ g, m * (bad s H c).card = w c * N) ∧
          g.Pairwise (fun c d => Disjoint (bad s H c) (bad s H d))) := by
  classical
  induction g with
  | nil => simp [rejected]
  | cons c cs ih =>
    have head := each c List.mem_cons_self
    obtain ⟨tail,tailExact⟩ := ih (fun d hd => each d (List.mem_cons_of_mem _ hd))
    have scale := congrArg (m * ·) (Finset.card_union_add_card_inter (bad s H c) (rejected s H cs))
    rw [← DenialRank.rejected_cons,Nat.mul_add,Nat.mul_add] at scale
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,List.pairwise_cons]
    refine ⟨by omega,?_⟩
    constructor
    · intro tight
      have first : m * (bad s H c).card = w c * N := by omega
      have next : m * (rejected s H cs).card = (cs.map w).sum * N := by omega
      obtain ⟨tailSmall,tailApart⟩ := tailExact.mp next
      have zero : m * (bad s H c ∩ rejected s H cs).card = 0 := by omega
      have clean : Disjoint (bad s H c) (rejected s H cs) :=
        Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.card_eq_zero.mp ((Nat.mul_eq_zero.mp zero).resolve_left positive.ne'))
      refine ⟨fun d hd => (List.mem_cons.mp hd).elim (fun h => h.symm ▸ first) (tailSmall d),?_,tailApart⟩
      intro d hd
      exact clean.mono_right fun x hx => failure_in.mpr ⟨d,hd,hx⟩
    · rintro ⟨full,apart,heaps⟩
      have first := full c List.mem_cons_self
      have rest := tailExact.mpr ⟨fun d hd => full d (List.mem_cons_of_mem _ hd),heaps⟩
      have clean : Disjoint (bad s H c) (rejected s H cs) := by
        apply Finset.disjoint_left.mpr
        intro a headBad tailBad
        obtain ⟨d,hd,failed⟩ := failure_in.mp tailBad
        exact Finset.disjoint_left.mp (apart d hd) headBad failed
      have zero : (bad s H c ∩ rejected s H cs).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp clean)
      rw [zero,Nat.mul_zero,Nat.add_zero,first,rest] at scale
      exact scale

private theorem apart_exact {s : Finset Nat} {H : Equations} {c d : Clause Nat}
    (base : Covered s H) (left : Covered s (deny c)) (right : Covered s (deny d)) :
    Disjoint (bad s H c) (bad s H d) ↔ Apart H c d := by
  classical
  constructor
  · intro apart a ha hc hd
    have hLeft : (fun v : ↥s => a v) ∈ bad s H c := by
      rw [DenialRank.bad_eq_worlds]
      exact AffineClauseVolume.restrict_world (DenialRank.covered_append left base)
        ((holds_append ..).mpr ⟨(AffineClauseVolume.deny_exact ..).mpr hc,ha⟩)
    have hRight : (fun v : ↥s => a v) ∈ bad s H d := by
      rw [DenialRank.bad_eq_worlds]
      exact AffineClauseVolume.restrict_world (DenialRank.covered_append right base)
        ((holds_append ..).mpr ⟨(AffineClauseVolume.deny_exact ..).mpr hd,ha⟩)
    exact Finset.disjoint_left.mp apart hLeft hRight
  · intro apart
    apply Finset.disjoint_left.mpr
    intro b hc hd
    obtain ⟨live,failC⟩ := Finset.mem_filter.mp hc
    exact apart _ (AffineClauseVolume.mem_worlds.mp live) failC (Finset.mem_filter.mp hd).2

theorem tight_fibre_blocked_iff {width : Nat} {F : Equations} {exterior : List Nat} {a : Assignment}
    {g : CNF Nat} (ha : F.Holds a) (small : ∀ c ∈ g, c.length ≤ width)
    (tight : bill width (directions F exterior) g = 2^width) :
    ¬ Satisfiable (locked F exterior a,g) ↔
      (∀ c ∈ g, XORSAT.Satisfiable (deny c ++ locked F exterior a)) ∧
      g.Pairwise (Apart (locked F exterior a)) := by
  classical
  let H := locked F exterior a
  let s := scopeOf (H,g)
  let W := (worlds s H).card
  let D := 2^width
  let w := PrivateGroupMass.charge width (directions F exterior)
  have base : Covered s H := AffineClauseVolume.eqnsScope (H,g)
  have names (c : Clause Nat) (hc : c ∈ g) : Covered s (deny c) := by
    intro e he v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    have ev : v = l.1 := List.mem_singleton.mp hv
    subst v
    exact AffineClauseVolume.cnfScope (H,g) c hc l hl
  have live : XORSAT.Satisfiable H :=
    ⟨a,(PrivateGroupMass.locked_exact F exterior a a).mpr ⟨ha,fun _ _ => rfl⟩⟩
  have positive : 0 < W := Finset.card_pos.mpr ((AffineClauseVolume.nonempty_worlds base).mpr live)
  have mPositive : 0 < D := by exact Nat.pow_pos (by decide)
  have each (c : Clause Nat) (hc : c ∈ g) : D * (bad s H c).card ≤ w c * W :=
    charge_bounds_fibre base (names c hc) (small c hc)
  have cardIff : ¬ Satisfiable (H,g) ↔ D * (rejected s H g).card = (g.map w).sum * W := by
    have score : (g.map w).sum = D := tight
    rw [AffineClauseVolume.rejected_lt_worlds (H,g) |>.symm,score]
    have subset : (rejected s H g).card ≤ W := Finset.card_le_card (Finset.filter_subset _ _)
    exact ⟨fun no => congrArg (D * ·) (Nat.le_antisymm subset (Nat.le_of_not_gt no)),
      fun equal val => (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left val mPositive)) equal⟩
  have first (c : Clause Nat) (hc : c ∈ g) :
      D * (bad s H c).card = w c * W ↔ XORSAT.Satisfiable (deny c ++ H) := by
    refine ⟨fun eq => ?_,fun denied => (live_charge base (names c hc) (small c hc) denied).symm⟩
    by_contra dead
    have empty : (bad s H c).card = 0 := by
      rw [DenialRank.bad_eq_worlds]
      apply Finset.card_eq_zero.mpr
      exact Finset.not_nonempty_iff_eq_empty.mp fun existsWorld =>
        dead ((AffineClauseVolume.nonempty_worlds (DenialRank.covered_append (names c hc) base)).mp existsWorld)
    rw [empty,Nat.mul_zero] at eq
    have weight : 0 < w c := Nat.pow_pos (by decide)
    exact (Nat.ne_of_gt (Nat.mul_pos weight positive)) eq.symm
  have second :
      g.Pairwise (fun c d => Disjoint (bad s H c) (bad s H d)) ↔ g.Pairwise (Apart H) := by
    refine ⟨List.Pairwise.imp_of_mem (fun {c d} hc hd => (apart_exact base (names c hc) (names d hd)).mp),
      List.Pairwise.imp_of_mem (fun {c d} hc hd => (apart_exact base (names c hc) (names d hd)).mpr)⟩
  exact cardIff.trans ((union_tightness mPositive each).2.trans
    (and_congr (forall₂_congr first) second))

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap

