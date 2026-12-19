import ResidualAffineCoverGuardLinearStall
import ResidualAffineCoverGuardNative
import ResidualScopeGuardStarLinearNative
import ResidualHornPairLinearFixtures
import ResidualScopeGuardStarTriangleFreePadding

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
  (relabel_linear support_relabel)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift encode)

set_option maxRecDepth 12500
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private def first : Clause Nat := [(0,true),(1,true),(2,true)]
private def second : Clause Nat := [(3,true),(4,true),(5,true)]
private def third : Clause Nat := [(6,true),(7,true),(8,true)]
private def anchors : CNF Nat := [first,second,third]

private def move (v : Nat) : Nat := v + 9

def pad (f : CNF Nat) : CNF Nat := f.relabel move ++ anchors

private theorem anchors_linear : HornPair.LinearThree anchors := by
  unfold HornPair.LinearThree
  decide +kernel

private theorem anchor_spare_one :
    ∀ c ∈ anchors, ∃ r ∈ anchors, Disjoint (support r) (support c) := by decide +kernel

private theorem anchor_spare_two :
    ∀ c ∈ anchors, ∀ d ∈ anchors, ∃ r ∈ anchors, Disjoint (support r) (support c ∪ support d) := by
  decide +kernel

private theorem anchor_small {c : Clause Nat} (used : c ∈ anchors) {v : Nat} (hv : v ∈ support c) :
    v < 9 := by
  simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;>
    simp [first,second,third,support] at hv <;> omega

private theorem moved_large {f : CNF Nat} {c : Clause Nat} (used : c ∈ f.relabel move)
    {v : Nat} (hv : v ∈ support c) : 9 ≤ v := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  simp [move]

private theorem apart {f : CNF Nat} {c r : Clause Nat} (old : c ∈ f.relabel move) (new : r ∈ anchors) :
    Disjoint (support r) (support c) := Finset.disjoint_left.mpr fun _ hr hc =>
  (Nat.not_lt_of_ge (moved_large old hc)) (anchor_small new hr)

theorem pad_linear {f : CNF Nat} (linear : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
  have body := relabel_linear linear (name := move) (by intro x y same; simp [move] at same; exact same)
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim (body.1 r) (anchors_linear.1 r)
  · intro r hr s hs diff
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
    · exact body.2 r hr s hs diff
    · simp [(Finset.disjoint_iff_inter_eq_empty.mp (apart hr hs).symm)]
    · simp [(Finset.disjoint_iff_inter_eq_empty.mp (apart hs hr))]
    · exact anchors_linear.2 r hr s hs diff

theorem pad_triangle_shape {f : CNF Nat}
    (shape : CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding.Shape f) :
    CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding.Shape (pad f) := by
  have disjoint : ∀ c ∈ anchors,∀ d ∈ anchors,c ≠ d → Disjoint (support c) (support d) := by
    decide +kernel
  have noTriangle : CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.NoTriangle
      anchors := by
    intro c hc d hd t ht cd dt tc v hv
    exact (Finset.disjoint_left.mp (disjoint c hc d hd cd)
      (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).elim
  have injection : Function.Injective move := fun _ _ h => Nat.add_right_cancel h
  refine (shape.relabel injection).append ⟨anchors_linear,noTriangle⟩ 0 ?_
  intro c hc r hr x hit
  exact (Finset.disjoint_left.mp (apart hc hr) (Finset.mem_inter.mp hit).2 (Finset.mem_inter.mp hit).1).elim

theorem pad_reserves (f : CNF Nat) : Reserves (pad f) := by
  intro c hc d hd
  rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hd with hd | hd
  · have firstUsed : first ∈ anchors := by simp [anchors]
    exact ⟨first,List.mem_append_right _ firstUsed,
      Finset.disjoint_union_right.mpr ⟨apart hc firstUsed,apart hd firstUsed⟩⟩
  · obtain ⟨r,hr,off⟩ := anchor_spare_one d hd
    exact ⟨r,List.mem_append_right _ hr,Finset.disjoint_union_right.mpr ⟨apart hc hr,off⟩⟩
  · obtain ⟨r,hr,off⟩ := anchor_spare_one c hc
    exact ⟨r,List.mem_append_right _ hr,Finset.disjoint_union_right.mpr ⟨off,apart hd hr⟩⟩
  · obtain ⟨r,hr,off⟩ := anchor_spare_two c hc d hd
    exact ⟨r,List.mem_append_right _ hr,off⟩

theorem pad_nonempty (f : CNF Nat) : pad f ≠ [] := by simp [pad,anchors]

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    rw [pad,CNF.eval_append,CNF.eval_relabel,Bool.and_eq_true] at ha
    exact ⟨a ∘ move,ha.1⟩
  · rintro ⟨a,ha⟩
    let b : Nat → Bool := fun v => if v < 9 then true else a (v - 9)
    have recovered : b ∘ move = a := by
      funext v
      simp [b,move]
    have atAnchors : anchors.eval b = true := by
      simp [anchors,first,second,third,b,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
        Clause.eval_nil,Literal.eval]
    exact ⟨b,by simp [pad,recovered,ha,atAnchors]⟩

private theorem shifted_reserves {f : CNF Nat} (reserve : Reserves f) : Reserves (shift f) := by
  intro c hc d hd
  obtain ⟨c0,hc0,rfl⟩ := List.mem_map.mp hc
  obtain ⟨d0,hd0,rfl⟩ := List.mem_map.mp hd
  obtain ⟨r,hr,gap⟩ := reserve c0 hc0 d0 hd0
  refine ⟨r.relabel (· + 1),List.mem_map_of_mem hr,?_⟩
  rw [support_relabel,support_relabel,support_relabel,← Finset.image_union]
  exact (Finset.disjoint_image (fun x y same => by omega)).mpr gap

private theorem shifted_nonzero (f : CNF Nat) : Nonzero (shift f) := by
  intro c hc hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  rw [support_relabel] at hz
  obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hz
  omega

theorem padded_stalls {f : CNF Nat} (linear : HornPair.LinearThree f) :
    runCNF (pad f) = none := by
  have valid := CoveredPivot.Linear.exact_three (pad_linear linear)
  have well := (EUThreeSAT.syntaxCheck_iff _).mpr valid
  have shape : HornPair.LinearThree (shift (pad f)) :=
    relabel_linear (pad_linear linear) (name := (· + 1)) (fun _ _ same => Nat.add_right_cancel same)
  have nonempty : shift (pad f) ≠ [] := by
    have he := pad_nonempty f
    simpa [shift,CNF.relabel] using he
  have fixed := run_stalls shape (shifted_nonzero _) (shifted_reserves (pad_reserves _)) nonempty
  unfold runCNF
  rw [ite_eq_left well]
  exact fixed

private abbrev C := encCNF
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem pad_poly : ComputableInPolyTime pad C C := by
  let name : ComputableInPolyTime move N N := binary_add' id' (const 9)
  let lit : ComputableInPolyTime (fun l : Literal Nat => (move l.1,l.2)) L L :=
    (name.comp (fst N encBool)).prod (snd N encBool)
  exact listAppend' (map (map lit)) (const anchors)

private abbrev LinearEncoding := CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.reduce

def reduction (f : CNF Nat) : CNF Nat := pad (LinearEncoding f)

def Stalled (f : CNF Nat) : Prop := f.IsExactThreeDistinct ∧ runCNF f = none

def stalledSAT : Set (CNF Nat) := {f | Stalled f ∧ f.Satisfiable}

theorem reduction_poly : ComputableInPolyTime reduction C C :=
  pad_poly.comp CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.reduce_poly

theorem reduction_exact (f : CNF Nat) :
    Stalled (reduction f) ∧ ((reduction f).Satisfiable ↔ f ∈ EUThreeSAT) := by
  have shape := (CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.reduce_linear f).1
  exact ⟨⟨CoveredPivot.Linear.exact_three (pad_linear shape),padded_stalls shape⟩,
    (pad_sat _).trans (CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.reduce_preserves f)⟩

private def stalledCheck (f : CNF Nat) : Bool := EUThreeSAT.syntaxCheck f && (runCNF f == none)

private theorem stalledCheck_exact (f : CNF Nat) : stalledCheck f = true ↔ Stalled f := by
  simp [stalledCheck,Stalled,Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff]

theorem stalled_npComplete : NPComplete C stalledSAT := by
  have lower : NPHard C stalledSAT := EUThreeSAT_npHard.trans ⟨reduction,reduction_poly,fun f =>
    ((and_iff_right (reduction_exact f).1).trans (reduction_exact f).2).symm⟩
  have checkPoly : ComputableInPolyTime stalledCheck C encBool :=
    bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck (beq runCNF_poly (const none))
  have upper : PolyTimeReducible C C stalledSAT EUThreeSAT := by
    refine ⟨fun f => if stalledCheck f then f else ([[]] : CNF Nat),
      checkPoly.ite id' (const [[]]),?_⟩
    intro f
    change (Stalled f ∧ f.Satisfiable) ↔ (if stalledCheck f then f else [[]]) ∈ EUThreeSAT
    cases checked : stalledCheck f with
    | true =>
      have ready := (stalledCheck_exact f).mp checked
      change (Stalled f ∧ f.Satisfiable) ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨ready,h.2⟩⟩
    | false =>
      have no : ¬ Stalled f := fun ready =>
        Bool.false_ne_true (checked.symm.trans ((stalledCheck_exact f).mpr ready))
      simp [no,EUThreeSAT,CNF.IsExactThreeDistinct,Clause.IsExactThreeDistinct]
  exact ⟨upper.mem_NP EUThreeSAT_npComplete.1,lower⟩

theorem opposite_padded_instances :
    runCNF (pad HornPair.exampleUnsat) = none ∧ ¬ (pad HornPair.exampleUnsat).Satisfiable ∧
      runCNF (pad HornPair.exampleSat) = none ∧ (pad HornPair.exampleSat).Satisfiable :=
  ⟨padded_stalls HornPair.example_linear,fun model => HornPair.example_unsat ((pad_sat _).mp model),
    padded_stalls HornPair.example_sat_linear,(pad_sat _).mpr HornPair.example_sat⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear
