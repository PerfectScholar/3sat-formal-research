import ResidualColourNeighbourhoodBoundaryNAEAffineGuideConditionedComponentsSearch
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open PhaseJoin.AffineClauseLearning (pin_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 10500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev M := encPair G C
private abbrev O := encOption B

private theorem on_port_poly : ComputableInPolyTime (fun q : Lit × Row => onPort q.1 q.2) (encPair L R) B := by
  let ctx := encPair L R
  have hit := anyWithInput (test := fun (q : Lit × Row) l => l.1 == q.1.1) (snd L R)
    (beq (snd ctx L).fst' (fst ctx L).fst'.fst')
  exact hit.of_enc_eq (fun q => by
    apply congrArg B
    apply Bool.eq_iff_iff.mpr
    change onPort q.1 q.2 = true ↔ (q.2.any (fun l => l.1 == q.1.1) = true)
    simp only [List.any_eq_true,onPort,TwoTerminal.touches_iff,List.mem_singleton,beq_iff_eq])

private theorem pool_poly :
    ComputableInPolyTime (fun q : Lit × Row => q.2.filter (canBeOn q.1)) (encPair L R) R := by
  let ctx := encPair L R
  let read := (fst ctx L).fst'
  let opposite := read.fst'.prod (bool_not.comp read.snd')
  exact filterWithInput (test := fun (q : Lit × Row) l => canBeOn q.1 l) (snd L R)
    (bool_not.comp (beq (snd ctx L) opposite))

theorem row_pins_poly :
    ComputableInPolyTime (fun q : Lit × Row => rowPins q.1 q.2) (encPair L R) G := by
  let len := (length_list L).comp (snd L R)
  let kept := (length_list L).comp pool_poly
  let pins := (map pin_poly).comp pool_poly
  let blocked : ComputableInPolyTime (fun _ : Lit × Row => [impossible]) (encPair L R) G := const [impossible]
  let skip : ComputableInPolyTime (fun _ : Lit × Row => []) (encPair L R) G := const []
  let ternary := (beq kept (const 3)).ite skip ((beq kept (const 2)).ite pins blocked)
  exact on_port_poly.ite ((beq len (const 1)).ite blocked ((beq len (const 3)).ite ternary skip)) skip

theorem condition_poly :
    ComputableInPolyTime (fun q : Board × Lit => condition q.1 q.2) (encPair M L) M := by
  let get := fst M L
  let port := snd M L
  let arg := encPair M L
  let each := mapWithInput (f := fun (q : Board × Lit) r => rowPins q.2 r) get.snd'
    (row_pins_poly.comp ((fst arg R).snd'.prod (snd arg R)))
  let adds := (flatten E).comp each
  let eqs := cons' (pin_poly.comp port) (listAppend' adds get.fst')
  let retained := TwoTerminal.outsideRows_poly.comp (get.snd'.prod (cons' port.fst' (const ([] : List Nat))))
  exact eqs.prod retained

private theorem refuted_poly : ComputableInPolyTime refuted M B := by
  let nonempty := allWithInput (test := fun (_ : Formula) (r : Row) => !r.isEmpty) (id' (encIn := C))
    (bool_not.comp ((listIsEmpty' L).comp (snd C R)))
  exact bool_not.comp (bool_and' (XORSAT.computableInPolyTime_solve.comp (fst G C)) (nonempty.comp (snd G C)))

theorem bounded_poly (k : Nat) : ComputableInPolyTime (bounded k) M B := by
  let count := (length_list R).comp (filter (beq (length_list L) (const 3)))
  let body := count.comp ((snd M M).snd')
  have test : ComputableInPolyTime (fun p : Board × Board => decide (ResidualProduct.ternaryCount p.2.2 ≤ k))
      (encPair M M) B := unary_le' body (const k)
  exact allWithInput (test := fun (_ : Board) (b : Board) => decide (ResidualProduct.ternaryCount b.2 ≤ k))
    (CoupledComponents.bundle_poly.comp ReducedComponents.board_poly) test

theorem leaf_poly (k : Nat) : ComputableInPolyTime (leaf k) M O :=
  refuted_poly.ite (const (some false))
    ((ReducedComponents.certified_poly k).ite (const (some true)) ((bounded_poly k).ite (const (some false)) (const none)))

private theorem combine_poly : ComputableInPolyTime (fun q : Option Bool × Option Bool => combine q.1 q.2)
    (encPair O O) O :=
  (bool_or' (optionGetDWithInput (fst O O) (const false)) (optionGetDWithInput (snd O O) (const false))).ite
    (const (some true)) ((bool_and' (optionIsSome (fst O O)) (optionIsSome (snd O O))).ite
      (const (some false)) (const none))

/-- Fixed depth accounts for every candidate name, both Boolean sections, and
    all transformations and local checks inside each recursive invocation. -/
theorem assess_poly (k d : Nat) : ComputableInPolyTime (assess k d) M O := by
  induction d with
  | zero => exact leaf_poly k
  | succ d ih =>
    let pack (b : Bool) := condition_poly.comp ((fst M N).prod ((snd M N).prod (const b)))
    have offers := combine_poly.comp ((ih.comp (pack false)).prod (ih.comp (pack true)))
    let names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
    have scan := findSome_poly (encA := N) (encO := B)
      (offer := fun (s : Board) v => combine (assess k d (condition s (v,false))) (assess k d (condition s (v,true))))
      names offers
    exact FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly (leaf_poly k) scan

def preprocess (k d : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (assess k d (Propagation.close (Propagation.init f))).getD false

theorem preprocess_sound {k d : Nat} {f : Formula} (yes : preprocess k d f = true) : f.NAESatisfiable := by
  let s := Propagation.close (Propagation.init f)
  obtain ⟨short,arg⟩ := Bool.and_eq_true_iff.mp yes
  have sub : s.2 ⊆ f := (Propagation.close_raw_sublist (Propagation.init f)).subset
  have charted : RankSearch.Charted s := by
    intro e used
    obtain ⟨r,owned,rfl⟩ := List.mem_map.mp used
    exact Propagation.close_extends (Propagation.init f) (List.mem_map_of_mem (sub owned))
  have width : ∀ r ∈ s.2,r.length ≤ 3 := fun r used =>
    (FiveBoundary.widthCheck_exact f).mp short r (sub used)
  have found : assess k d s = some true := by
    change (assess k d s).getD false = true at arg
    cases answer : assess k d s with
    | none => simp [answer] at arg
    | some b => simpa [answer] using arg
  obtain ⟨a,model⟩ := (assess_exact charted width found).mp rfl
  exact ⟨a,((Propagation.close_exact (Propagation.init f) a).mp model).2⟩

theorem preprocess_of_common_port {f : Formula} {v : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (common : ∀ r ∈ f,∃ l ∈ r,l.1 = v) (sat : FourBoundary.Affine.BoardSat (Propagation.init f)) :
    preprocess 0 1 f = true := by
  let s := Propagation.close (Propagation.init f)
  have sub : s.2 ⊆ f := (Propagation.close_raw_sublist (Propagation.init f)).subset
  have charted : RankSearch.Charted s := by
    intro e used
    obtain ⟨r,owned,rfl⟩ := List.mem_map.mp used
    exact Propagation.close_extends (Propagation.init f) (List.mem_map_of_mem (sub owned))
  obtain ⟨answer,found⟩ := one_port_total (s := s) (fun r used => common r (sub used))
  obtain ⟨a,model⟩ := sat
  have good := (assess_exact charted (fun r used => width r (sub used)) found).mpr
    ⟨a,(Propagation.close_exact (Propagation.init f) a).mpr model⟩
  have yes : assess 0 1 s = some true := found.trans (congrArg some good)
  change (FiveBoundary.widthCheck f && (assess 0 1 s).getD false) = true
  simp [yes,(FiveBoundary.widthCheck_exact f).mpr width]

theorem preprocess_poly (k d : Nat) : ComputableInPolyTime (preprocess k d) C B :=
  bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput
    ((assess_poly k d).comp (Propagation.close_poly.comp (chart_poly.prod id'))) (const false))

def solve (k d : Nat) (f : Formula) : Option Bool :=
  if preprocess k d f then some true else ReducedComponents.solve k f

theorem solve_exact {k d : Nat} {f : Formula} {b : Bool} (found : solve k d f = some b) :
    b = true ↔ f.NAESatisfiable := by
  by_cases yes : preprocess k d f = true
  · have answer : true = b := by simpa [solve,yes] using found
    exact iff_of_true answer.symm (preprocess_sound yes)
  · exact ReducedComponents.solve_exact (by simpa [solve,yes] using found)

theorem solves_prior {k d : Nat} {f : Formula} {b : Bool} (prior : ReducedComponents.solve k f = some b) :
    solve k d f = some b := by
  by_cases yes : preprocess k d f = true
  · have answer := (ReducedComponents.solve_exact prior).mpr (preprocess_sound yes)
    simp [solve,yes,answer]
  · simpa [solve,yes] using prior

theorem solve_poly (k d : Nat) : ComputableInPolyTime (solve k d) C O :=
  (preprocess_poly k d).ite (const (some true)) (ReducedComponents.solve_poly k)

def decision (k d : Nat) (f : Formula) : Bool := FiveBoundary.widthCheck f && (solve k d f).getD false

theorem P_eq_NP_of_total_ternary {k d : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve k d f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (decision k d) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (solve_poly k d) (const false))
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision k d,time,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision k d f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have width := (FiveBoundary.widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,width,found] using (solve_exact found).symm
  · have invalid : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,invalid]

#print axioms row_pins_poly
#print axioms condition_poly
#print axioms bounded_poly
#print axioms leaf_poly
#print axioms assess_poly
#print axioms preprocess_sound
#print axioms preprocess_of_common_port
#print axioms preprocess_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ConditionedComponents
