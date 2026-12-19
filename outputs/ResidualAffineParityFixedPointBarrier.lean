import ResidualAffineParityFixedPointNative

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)

local notation "value" => PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear

private theorem arm_indices {c j c' j' : Nat} {d d' : Bool} (hj : j < 3) (hj' : j' < 3)
    (same : pack c j d = pack c' j' d') : c = c' ∧ j = j' ∧ d = d' := by
  cases d <;> cases d' <;>
    simp only [pack,Bool.toNat_false,Bool.toNat_true] at same <;>
    first | (exfalso; omega) | exact ⟨by omega,by omega,rfl⟩

private theorem local_accepts {f : CNF Nat} {c j : Nat} {d : Bool} {ns : Support}
    (hc : c < f.length) (hj : j < 3) (scope : ∀ v, v ∈ ns ↔ v ∈ pair (pack c j d))
    (a : Nat → Bool) :
    (localRows (ordinary f) ns).eval a = true ↔
      (a (selector (pack c j d)) = true → a (datum (pack c j d)) = (literalAt f c j).2) := by
  rw [CNF.eval_eq_true_iff]
  have selected : ordinaryRow f c j d ∈ localRows (ordinary f) ns :=
    mem_local.mpr ⟨ordinary_mem.mpr ⟨c,hc,j,hj,d,rfl⟩, (selector (pack c j d),false),
      List.mem_cons_self,(scope _).mpr List.mem_cons_self⟩
  constructor
  · intro all
    exact (row_eval f a c j d).mp (all _ selected)
  · intro fits r used
    obtain ⟨source,lit,inR,inScope⟩ := mem_local.mp used
    obtain ⟨c',_,j',hj',d',rfl⟩ := ordinary_mem.mp source
    have here := (scope lit.1).mp inScope
    have own : lit.1 ∈ pair (pack c' j' d') := by
      rcases List.mem_pair.mp inR with h | h
      · exact List.mem_pair.mpr (.inl (congrArg Prod.fst h))
      · exact List.mem_pair.mpr (.inr (congrArg Prod.fst h))
    have same : pack c j d = pack c' j' d' := by
      rcases List.mem_pair.mp here with h | h <;>
        rcases List.mem_pair.mp own with h' | h' <;>
        simp only [selector,datum] at h h' <;> omega
    obtain ⟨rfl,rfl,rfl⟩ := arm_indices hj hj' same
    exact (row_eval f a c j d).mpr fits

private theorem holds_triple {g : Equations} {a b w : Nat → Bool}
    (ha : g.Holds a) (hb : g.Holds b) (hw : g.Holds w) :
    g.Holds (fun v => a v + (b v + w v)) := by
  intro e used
  change value e.vars (fun v => a v + (b v + w v)) = e.rhs
  rw [PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear_add,
    PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear_add,
    show value e.vars a = e.rhs from ha e used,show value e.vars b = e.rhs from hb e used,
    show value e.vars w = e.rhs from hw e used]
  cases e.rhs <;> decide

theorem no_affine_packet_at_pair {f : CNF Nat} {ns : Support} {c j : Nat} {d : Bool}
    (hc : c < f.length) (hj : j < 3) (scope : ∀ v, v ∈ ns ↔ v ∈ pair (pack c j d))
    (summary : Equations) : ¬ PacketLaw (BatchRepair.expose (build f)) ns summary := by
  intro law
  let bit := (literalAt f c j).2
  let s := selector (pack c j d)
  let v := datum (pack c j d)
  obtain ⟨a,ha,sa,va⟩ := exposed_profiles (f := f) (c := c) hj d false false
  obtain ⟨b,hb,sb,vb⟩ := exposed_profiles (f := f) (c := c) hj d false true
  obtain ⟨w,hw,sw,vw⟩ := exposed_profiles (f := f) (c := c) hj d true bit
  have hA := law.accepts ha ((local_accepts hc hj scope a).mpr (by simp [sa]))
  have hB := law.accepts hb ((local_accepts hc hj scope b).mpr (by simp [sb]))
  have hW := law.accepts hw ((local_accepts hc hj scope w).mpr (fun _ => vw))
  let joined (k : Nat) := a k + (b k + w k)
  have merged : (exposed f).Holds joined := holds_triple ha hb hw
  obtain ⟨out,model,ordinaryGood,away⟩ := law.repair merged (holds_triple hA hB hW)
  have patched : patch ns joined out = out := by
    funext k
    by_cases reached : k ∈ ns
    · exact ite_eq_left (List.contains_iff_mem.mpr reached)
    · exact (ite_eq_right (fun yes => reached (List.contains_iff_mem.mp yes))).trans (away k reached).symm
  have same := (patch_pair_exact hc hj scope merged).mp (patched.symm ▸ model)
  have p : joined s = true := by
    change a s + (b s + w s) = true
    rw [show a s = false from sa,show b s = false from sb,show w s = true from sw]
    decide
  have q : joined v ≠ bit := by
    change a v + (b v + w v) ≠ bit
    rw [show a v = false from va,show b v = true from vb,show w v = bit from vw]
    cases bit <;> decide
  have permits := (local_accepts hc hj scope out).mp ordinaryGood (same.1.symm.trans p)
  exact q (same.2.trans permits)

theorem no_affine_packet (f : CNF Nat) {ns : Support}
    (active : ns ∈ CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.regions
      (ordinary f)) (summary : Equations) :
    ¬ PacketLaw (BatchRepair.expose (build f)) ns summary := by
  obtain ⟨c,hc,j,hj,d,scope⟩ := region_pair active
  exact no_affine_packet_at_pair hc hj scope summary

private def yesSource : CNF Nat := [[(0,true),(0,true),(0,true)]]
private def noSource : CNF Nat := yesSource ++ [[(0,false),(0,false),(0,false)]]

theorem matched_sat : Satisfiable (build yesSource) := by
  apply (build_exact (by decide : ∀ r ∈ yesSource,r.length = 3)).mpr
  exact ⟨fun _ => true,by decide⟩

theorem matched_unsat : ¬ Satisfiable (build noSource) := by
  have width : ∀ r ∈ noSource,r.length = 3 := by decide
  rw [build_exact width]
  rintro ⟨a,model⟩
  cases h : a 0 <;> simp [noSource,yesSource,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at model

/-- info: (none, none) -/
#guard_msgs in
#eval (Feedback.attempt (build yesSource),Feedback.attempt (build noSource))

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback.FixedPoint
