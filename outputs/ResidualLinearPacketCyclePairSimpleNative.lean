import ResidualLinearPacketCyclePairHall
import ResidualLinearPacketCyclePairClass
import ResidualLinearPacketCyclePairRecognition

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

def attempt (ms : Menus) : Option Bool :=
  if simpleCheck (allEdges ms) && pairedDomain ms then some true else none

theorem attempt_domain (ms : Menus) : attempt ms = some true ↔
    simpleCheck (allEdges ms) = true ∧ pairedDomain ms = true := by
  unfold attempt
  split <;> simp_all [Bool.and_eq_true]

theorem admitted_feasible {ms : Menus} (simple : simpleCheck (allEdges ms) = true)
    (admitted : pairedDomain ms = true) : ∃ bs p, Fits (select ms bs) p :=
  layout_feasible simple (layoutCheck_exact.mp ((Bool.and_eq_true_iff.mp admitted).2))

theorem attempt_sound {ms : Menus} {answer : Bool} (h : attempt ms = some answer) :
    answer = true ∧ ∃ bs p, Fits (select ms bs) p := by
  unfold attempt at h
  split at h
  · next works =>
    obtain ⟨simple,admitted⟩ := Bool.and_eq_true_iff.mp works
    exact ⟨(Option.some.inj h).symm,admitted_feasible simple admitted⟩
  · cases h

private abbrev E := encPair encNat encNat
private abbrev ES := encList E
private abbrev B := encBool

theorem normalEdge_poly : ComputableInPolyTime normalEdge E E := by
  let swapped := (snd encNat encNat).prod (fst encNat encNat)
  apply (binary_lt.ite id' swapped).of_enc_eq
  intro e
  apply congrArg E
  change (if e.1 < e.2 then e else (e.2,e.1)) = (if decide (e.1 < e.2) = true then e else (e.2,e.1))
  simp only [decide_eq_true_eq]

theorem simpleCheck_poly : ComputableInPolyTime simpleCheck ES B := by
  let e := snd ES E
  have test : ComputableInPolyTime (fun p : List Edge × Edge => !(p.2.1 == p.2.2)) (encPair ES E) B :=
    bool_not.comp (beq e.fst' e.snd')
  have noLoops := allWithInput (test := fun (_ : List Edge) d => !(d.1 == d.2)) (id' (encIn := ES)) test
  have distinct := (Batch.nodup_poly E).comp (map normalEdge_poly)
  exact bool_and' noLoops distinct

theorem attempt_poly : ComputableInPolyTime attempt encPairMenus (encOption B) := by
  have simple := simpleCheck_poly.comp Batch.allEdges_poly
  exact (bool_and' simple pairedDomain_poly).ite (const (some true)) (const none)

def SimplePairedSAT : Set Menus := {ms | simpleCheck (allEdges ms) = true ∧ ms ∈ PairedMenuSAT}

theorem simple_paired_mem_P : SimplePairedSAT ∈ P encPairMenus := by
  let guard (ms : Menus) := simpleCheck (allEdges ms) && pairedDomain ms
  have cost : ComputableInPolyTime guard encPairMenus B :=
    bool_and' (simpleCheck_poly.comp Batch.allEdges_poly) pairedDomain_poly
  apply mem_P.mpr
  refine ⟨guard,cost,?_⟩
  intro ms
  change (simpleCheck (allEdges ms) = true ∧ pairedDomain ms = true ∧ ∃ bs p, Fits (select ms bs) p) ↔
    (simpleCheck (allEdges ms) && pairedDomain ms) = true
  rw [Bool.and_eq_true_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,admitted_feasible h.1 h.2⟩⟩

private theorem source_order {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : LinearPacket.SourceLinear f) :
    ∀ e ∈ allEdges (read (compiled f)), e.1 < e.2 := by
  intro e he
  obtain ⟨m,hm,hit⟩ := List.mem_flatMap.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  have pairedRows := Direct.compile_shape
    (CanonicalResidual.NonGrowingPivot.Overlap.PairModes.extract (PacketBarrier.raw f))
  obtain ⟨left,right,rfl⟩ := List.length_eq_two.mp (pairedRows r hr).1
  have inside (l : ParityLiteral) (usingIt : l ∈ [left,right]) :
      (readTest l).1.1 < (readTest l).1.2 := by
    obtain ⟨u,v,order,lt⟩ := LinearPacket.direct_support_order shape linear hr usingIt
    simp [readTest,order,lt]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact inside left (by simp)
  · exact inside right (by simp)

theorem menusFor_simple (f : CNF Nat) : simpleCheck (allEdges (menusFor f)) = true := by
  unfold menusFor
  let source := LinearPacket.Hardness.source NAE.PairedPivot.fanoWire (toPositiveOneInExactThreeSATThree f)
  have shape : source.IsExactThreeDistinct := LinearPacket.Hardness.source_shape _ _
  have linear : LinearPacket.SourceLinear source := LinearPacket.Hardness.source_linear _ _
  have order := source_order shape linear
  have unique := (compiled_choices shape linear).1
  have normals : (allEdges (read (compiled source))).map normalEdge = allEdges (read (compiled source)) := by
    conv_rhs => rw [← List.map_id (allEdges (read (compiled source)))]
    apply List.map_congr_left
    intro e he
    simp [normalEdge,order e he]
  apply (simple_exact _).mpr
  exact ⟨fun e he => Nat.ne_of_lt (order e he),normals.symm ▸ unique⟩

theorem original_admitted_sat (f : CNF Nat) (admitted : pairedDomain (menusFor f) = true) : f ∈ ThreeSAT := by
  have simple := menusFor_simple f
  have distinct := List.Nodup.of_map normalEdge ((simple_exact _).mp simple).2
  obtain ⟨bits,p,fit⟩ := admitted_feasible simple admitted
  exact (learnThreeSAT_exact f).mp ⟨bits,(learn_none distinct bits).mpr ⟨p,fit⟩⟩

theorem original_negative_layout_fails (f : CNF Nat) (negative : f ∉ ThreeSAT) :
    layoutCheck (Batch.fullBoard (menusFor f)) (blocksFor (Batch.fullBoard (menusFor f))) = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  have distinct := List.Nodup.of_map normalEdge ((simple_exact _).mp (menusFor_simple f)).2
  exact negative (original_admitted_sat f (Bool.and_eq_true_iff.mpr ⟨decide_eq_true distinct,good⟩))

theorem original_negative_has_branch (f : CNF Nat) (negative : f ∉ ThreeSAT) :
    let rows := (Batch.fullBoard (menusFor f)).zipIdx
    ∃ p ∈ rows, ∃ q ∈ rows, ∃ r ∈ rows, q ≠ r ∧ touches p q = true ∧ touches p r = true := by
  let rows := Batch.fullBoard (menusFor f)
  have bad : ¬ OneNeighbor rows.zipIdx := by
    intro sparse
    have pass := recognition_of_oneNeighbor rows sparse
    rw [original_negative_layout_fails f negative] at pass
    cases pass
  classical
  unfold OneNeighbor at bad
  push Not at bad
  obtain ⟨p,hp,q,hq,r,hr,a,b,different⟩ := bad
  exact ⟨p,hp,q,hq,r,hr,different,a,b⟩

def attemptThreeSAT (f : CNF Nat) : Option Bool := attempt (menusFor f)

attribute [local irreducible] attempt menusFor

theorem attemptThreeSAT_poly : ComputableInPolyTime attemptThreeSAT encCNF (encOption B) := by
  unfold attemptThreeSAT
  exact attempt_poly.comp menusFor_poly

theorem attemptThreeSAT_admit (f : CNF Nat) : attemptThreeSAT f = some true ↔ pairedDomain (menusFor f) = true :=
  (attempt_domain (menusFor f)).trans (and_iff_right (menusFor_simple f))

theorem attemptThreeSAT_sound {f : CNF Nat} {answer : Bool} (h : attemptThreeSAT f = some answer) :
    answer = true ∧ f ∈ ThreeSAT := by
  have eq := (attempt_sound h).1
  subst answer
  exact ⟨rfl,original_admitted_sat f ((attemptThreeSAT_admit f).mp h)⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple
