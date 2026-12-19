import ResidualLinearPacketSyndromeWedgeComponentReadout
import ResidualAffineBoundedOverlap

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineClauseVolume (weight)
open CanonicalResidual.PhaseJoin.AffineClauseLearning (pin)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple (normalEdge)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

local notation "jointPackets" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.packets
local notation "jointDirect" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.direct

set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

theorem embed_readout (a : Potential) (e : Edge) : embed a (readoutName e) = edgeBit a e := by
  rw [readoutName,embed_port]
  unfold normalEdge
  split
  · rfl
  · exact Bool.xor_comm _ _

theorem mixed_width (s : State) {r : Clause Nat} (hr : r ∈ (mixed s).2) : r.length = 2 := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  rfl

theorem mixed_full {s : State} (fixed : step s = s) {w : Wedge} (used : w ∈ s.2.2) (x y : Bool) :
    ∃ b : Potential, (mixed s).1.Holds b ∧ b (readoutName (xy w)) = x ∧ b (readoutName (xz w)) = y := by
  obtain ⟨a,hx,hy,base⟩ := (trial_exact _ _ _ _).mp
    (pending_full ((step_fixed_iff s).mp fixed w used) x y)
  exact ⟨embed a,embed_board base,(embed_readout _ _).trans hx,(embed_readout _ _).trans hy⟩

private theorem unit_weight {s : State} (fixed : step s = s) {w : Wedge} (used : w ∈ s.2.2) :
    weight 3 (mixed s).1 (readoutClause w) = 2 := by
  let u := readoutName (xy w)
  let v := readoutName (xz w)
  let F := (mixed s).1
  have first : XORSAT.solve (pin (u,true)::F) = true := by
    obtain ⟨a,ha,hu,_⟩ := mixed_full fixed used true false
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨a,(AffineClauseVolume.cons_holds (u,true) a).mpr ⟨hu,ha⟩⟩
  have second (b : Bool) : XORSAT.solve (pin (v,b)::pin (u,false)::F) = true := by
    obtain ⟨a,ha,hu,hv⟩ := mixed_full fixed used false b
    exact (XORSAT.solve_eq_true_iff _).mpr
      ⟨a,(AffineClauseVolume.cons_holds (v,b) a).mpr
        ⟨hv,(AffineClauseVolume.cons_holds (u,false) a).mpr ⟨hu,ha⟩⟩⟩
  change weight 3 F [(u,true),(v,true)] = 2
  simp [weight,AffineClauseVolume.opposite,first,second]

theorem fixed_mixed_mass {s : State} (fixed : step s = s) :
    AffineClauseVolume.totalWeight (mixed s) = 2 * (mixed s).2.length := by
  have unit (c : Clause Nat) (hc : c ∈ (mixed s).2) : weight 3 (mixed s).1 c = 2 := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hc)
    exact unit_weight fixed hw
  have total (rows : CNF Nat) : (rows.map (fun _ => (2 : Nat))).sum = 2 * rows.length := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
      omega
  rw [AffineClauseVolume.totalWeight,List.map_congr_left unit,total]

theorem global_overlap_bound {s : State} (fixed : step s = s) (live : XORSAT.Satisfiable (active s))
    (shallow : AffineClauseVolume.BoundedOverlap.AtMostTwo (mixed s).1 (mixed s).2) :
    (mixed s).2.length ≤ 8 := by
  obtain ⟨a,ha⟩ := live
  have mass := AffineClauseVolume.BoundedOverlap.two_hit_mass_le (mixed s)
    ⟨embed a,embed_board ha⟩ (fun r hr => (mixed_width s hr).le.trans (by decide)) shallow
  rw [fixed_mixed_mass fixed] at mass
  omega

theorem observed_free {q : AffineClauseVolume.Query}
    (onto : ∀ b : Potential, ∃ a : Potential, q.1.Holds a ∧ ∀ v ∈ q.2.vars, a v = b v)
    (b : Potential) : (observed q).1.Holds b := by
  obtain ⟨a,base,values⟩ := onto b
  let c : Potential := fun v => if v ∈ XORSAT.labels q.1 then a v else b v
  have hc : q.1.Holds c := by
    intro e he
    have equal : e.vars.map c = e.vars.map a := List.map_congr_left (fun v hv => by
      have h := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
      simp [c,h])
    simpa only [AffineEquation.Holds,equal] using base e he
  apply (AffineRows.project_exact q.1 _ b).mpr
  refine ⟨c,fun v kept => ?_,hc⟩
  by_cases named : v ∈ XORSAT.labels q.1
  · have visible : v ∈ q.2.distinctVars := by
      by_contra hv
      exact kept (List.mem_filter.mpr ⟨named,by simp [hv]⟩)
    exact (ite_eq_left named).trans (values v (CNF.mem_distinctVars.mp visible))
  · exact ite_eq_right named

theorem ready_locally (s : State)
    (localBound : ∀ p ∈ jointPackets (mixed s), AffineClauseVolume.BoundedOverlap.AtMostTwo p.1 p.2) :
    (readoutJudge s).isSome = true := by
  have packetReady (p : AffineClauseVolume.Query) (hp : p ∈ jointPackets (mixed s)) :
      (AffineClauseVolume.BoundedOverlap.solve p).isSome = true := by
    have fits : AffineClauseVolume.fits p = true := by
      apply List.all_eq_true.mpr
      intro c hc
      rw [decide_eq_true_eq,mixed_width s (Joint.packets_clause hp hc)]
      decide
    have limit := (AffineClauseVolume.BoundedOverlap.shallow_exact p).mpr (localBound p hp)
    unfold AffineClauseVolume.BoundedOverlap.solve
    cases h : XORSAT.solve p.1 <;> simp [fits,limit]
  let answers := (jointPackets (mixed s)).map AffineClauseVolume.BoundedOverlap.solve
  have direct : (jointDirect (mixed s)).isSome = true := by
    change (CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect answers).isSome = true
    unfold CanonicalResidual.PinSummary.ExteriorScope.GuardFactor.collect
    by_cases no : answers.any (· == some false) = true
    · simp [no]
    · have yes : answers.all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro a ha
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        have seen := packetReady p hp
        cases hit : AffineClauseVolume.BoundedOverlap.solve p with
        | none => simp [hit] at seen
        | some b =>
          cases b with
          | false => exact (no (List.any_eq_true.mpr ⟨_,ha,by simp [hit]⟩)).elim
          | true => simp
      simp [no,yes]
  unfold readoutJudge Joint.solve
  cases h : jointDirect (mixed s) <;> simp_all

theorem solve_ready_locally (s : State)
    (localBound : ∀ p ∈ jointPackets (mixed (CoverFour.fastClose s)),
      AffineClauseVolume.BoundedOverlap.AtMostTwo p.1 p.2) :
    (solve s).isSome = true := by
  unfold solve judge
  cases h : CoverFour.judge (CoverFour.fastClose s) <;>
    simp [ready_locally _ localBound]

theorem singleton_packets_of_free (q : AffineClauseVolume.Query)
    (nodup : q.2.Nodup)
    (nonempty : ∀ r ∈ q.2, r ≠ [])
    (separate : ∀ r ∈ q.2, ∀ t ∈ q.2, ∀ v, v ∈ r.map Prod.fst → v ∈ t.map Prod.fst → r = t)
    (free : ∀ a : Potential, (observed q).1.Holds a) :
    ∀ p ∈ jointPackets q, p.2.length ≤ 1 := by
  let z := Joint.normalized (observed q)
  intro p hp
  change p ∈ Joint.nullary z :: (Joint.groups z).map (Joint.packet z) at hp
  rcases List.mem_cons.mp hp with rfl | found
  · have empty : (Joint.nullary z).2 = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr isEmpty
      exact nonempty r hr (List.isEmpty_iff.mp isEmpty)
    simp [empty]
  · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp found
    have allLocal : ∀ r ∈ TwoTerminal.localRows q.2 B, ∀ t ∈ TwoTerminal.localRows q.2 B, r = t := by
      intro r hr t ht
      obtain ⟨baseR,l,hl,lInside⟩ := TwoTerminal.mem_local.mp hr
      obtain ⟨baseT,k,hk,kInside⟩ := TwoTerminal.mem_local.mp ht
      let cut := r.map Prod.fst
      have live : XORSAT.Satisfiable (observed q).1 := ⟨_,free (fun _ => false)⟩
      have unjoined : CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Independent (observed q).1 cut :=
        (independent_iff_merge live).mpr (fun _ _ _ _ => free _)
      have localizes : Joint.Respects (observed q).2 cut := by
        intro f hf v hv u hu shared
        have same := separate r baseR f hf v shared hv
        change u ∈ r.map Prod.fst
        rw [same]
        exact hu
      have sub := Joint.groups_finest (observed q) live localizes unjoined hB lInside
        (List.mem_map_of_mem hl)
      exact separate r baseR t baseT k.1 (sub kInside) (List.mem_map_of_mem hk)
    change (TwoTerminal.localRows q.2 B).length ≤ 1
    have unique : (TwoTerminal.localRows q.2 B).Nodup := List.filter_sublist.nodup nodup
    cases rows : TwoTerminal.localRows q.2 B with
    | nil => simp
    | cons r rest =>
      cases rest with
      | nil => simp
      | cons t ts =>
        rw [rows] at unique allLocal
        have same := allLocal r (by simp) t (by simp)
        exact False.elim ((List.nodup_cons.mp unique).1 (by simp [same]))

theorem ready_of_free_disjoint (s : State)
    (separate : ∀ r ∈ (mixed s).2, ∀ t ∈ (mixed s).2, ∀ v,
      v ∈ r.map Prod.fst → v ∈ t.map Prod.fst → r = t)
    (free : ∀ a : Potential, (observed (mixed s)).1.Holds a) :
    (readoutJudge s).isSome = true := by
  have locals := singleton_packets_of_free (mixed s) (mixed_rows_nodup s)
    (fun r hr no => by have h := mixed_width s hr; simp [no] at h) separate free
  have ready := Joint.direct_ready (mixed s) (fun p hp => (locals p hp).trans (by decide))
    (fun r hr => (mixed_width s hr).le.trans (by decide))
  unfold readoutJudge Joint.solve
  cases h : jointDirect (mixed s) <;> simp_all

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout
