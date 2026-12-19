import ResidualLinearPacketSyndromeCutKernelCore

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 2100000

theorem triple_positive {r : Clause Nat} (width : r.length = 3)
    (positive : ∀ l ∈ r,l.2 = true) :
    (PacketBarrier.triple r).1.2 = true ∧ (PacketBarrier.triple r).2.1.2 = true ∧
      (PacketBarrier.triple r).2.2.2 = true := by
  obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp width
  have pa := positive a (by simp)
  have pb := positive b (by simp)
  have pc := positive c (by simp)
  unfold PacketBarrier.triple ordered orderPair
  simp only [CanonicalResidual.NonGrowingPivot.Overlap.anchor,List.headD_cons,List.tail_cons]
  by_cases ab : a.1 ≤ b.1 <;> by_cases ba : b.1 ≤ a.1 <;>
    by_cases ac : a.1 ≤ c.1 <;> by_cases bc : b.1 ≤ c.1 <;>
    simp [ab,ba,ac,bc,pa,pb,pc]

theorem raw_positive_wedges {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (linear : LinearPacket.SourceLinear f) (positive : OneSAT.positiveCheck f = true) :
    ∀ m ∈ read (compiled f), ∃ a b c : Nat, a < b ∧ b < c ∧
      m = (((a,b),true),((a,c),true)) := by
  intro m used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have projected := (LinearPacket.direct_projected shape linear).mem_iff.mp hr
  obtain ⟨e,he,localRow⟩ := List.mem_flatMap.mp projected
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have inF := List.fst_mem_of_mem_zipIdx hp
  have order := PacketBarrier.ordered_triple (shape p.1 inF)
  have signs := triple_positive (shape p.1 inF).1 ((OneSAT.positiveCheck_iff _).mp positive _ inF)
  rw [Direct.projected,List.mem_singleton] at localRow
  subst r
  let t := PacketBarrier.triple p.1
  refine ⟨f.length+t.1.1,f.length+t.2.1.1,f.length+t.2.2.1,
    Nat.add_lt_add_left order.1 _,Nat.add_lt_add_left order.2 _,?_⟩
  simp [readTest,Direct.test,parity,lits,PacketBarrier.attach,PacketBarrier.visible,t,
    signs.1,signs.2.1,signs.2.2]
  rfl

theorem menusFor_positive_wedges (f : CNF Nat) :
    ∀ m ∈ menusFor f, ∃ a b c : Nat, a < b ∧ b < c ∧ m = (((a,b),true),((a,c),true)) := by
  unfold menusFor
  let g := NAE.PairedPivot.fanoWire
  let p := toPositiveOneInExactThreeSATThree f
  have positive : OneSAT.positiveCheck (LinearPacket.Hardness.source g p) = true := by
    unfold LinearPacket.Hardness.source
    split <;> exact LinearPacket.Hardness.normalize_positive _
  exact raw_positive_wedges (LinearPacket.Hardness.source_shape _ _)
    (LinearPacket.Hardness.source_linear _ _) positive

theorem menusFor_positive (f : CNF Nat) : PositiveMenus (menusFor f) := by
  intro m hm
  obtain ⟨_,_,_,_,_,rfl⟩ := menusFor_positive_wedges f m hm
  exact ⟨rfl,rfl⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome
