import ResidualThreeGuardMatchingBudgetBarrier
import ResidualThreeGuardMatchingBudgetStar
import ResidualThreeGuardMatchingAutomaticControls

namespace CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut
open CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

set_option maxHeartbeats 700000

private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev NS := encList N

private theorem home_poly (k : Nat) : ComputableInPolyTime (home k) N N :=
  binary_add' (binary_mul' (const 2) id') (const (floor k))

private theorem spare_poly (k : Nat) : ComputableInPolyTime (spare k) N N :=
  binary_add' (home_poly k) (const 1)

theorem anchors_poly (k : Nat) : ComputableInPolyTime (anchors k) C NS := by
  have ordinary := (map (home_poly k)).comp (CNF.computableInPolyTime_distinctVars N)
  exact listAppend' ordinary (const ((List.range (k+1)).map (spare k)))

private theorem wire_poly (b : Bool) : ComputableInPolyTime (fun p : Nat × Nat => wire p.1 p.2 b) (encPair N N) R := by
  let i := fst N N
  let x := snd N N
  let overL := binary_mul' (const 2) i
  let overR := binary_add' overL (const 1)
  have bit : ComputableInPolyTime (fun _ : Nat × Nat => b) (encPair N N) encBool := const b
  exact cons' (x.prod bit) (cons' (overL.prod bit) (cons' (overR.prod bit) (const [])))

private theorem both_poly : ComputableInPolyTime (fun p : Nat × Nat =>
    [wire p.1 p.2 true,wire p.1 p.2 false]) (encPair N N) C :=
  cons' (wire_poly true) (cons' (wire_poly false) (const []))

attribute [local irreducible] anchors wire in
theorem wires_poly (k : Nat) : ComputableInPolyTime (wires k) C C := by
  let input := encPair C N
  have pair : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat => (p.1.2,p.2))
      (encPair input N) (encPair N N) :=
    ((snd C N).comp (fst input N)).prod (snd input N)
  have edge := both_poly.comp pair
  have scan : ComputableInPolyTime (fun p : CNF Nat × Nat => anchors k p.1) input NS :=
    (anchors_poly k).comp (fst C N)
  have inner : ComputableInPolyTime (fun p : CNF Nat × Nat =>
      (anchors k p.1).flatMap (fun x => [wire p.2 x true,wire p.2 x false])) input C :=
    flatMapWithInput (f := fun (p : CNF Nat × Nat) x => [wire p.2 x true,wire p.2 x false]) scan edge
  exact flatMapWithInput (f := fun (f : CNF Nat) i =>
    (anchors k f).flatMap (fun x => [wire i x true,wire i x false]))
    (const (encOut := NS) (List.range (k+1))) inner

theorem pad_poly (k : Nat) : ComputableInPolyTime (pad k) C C := by
  let atom := ((home_poly k).comp (fst N encBool)).prod (snd N encBool)
  exact listAppend' (map (map atom)) (wires_poly k)

def reduce (k : Nat) (f : CNF Nat) : CNF Nat := pad k (StarConsequences.LinearEncoding.reduce f)

theorem reduce_poly (k : Nat) : ComputableInPolyTime (reduce k) C C :=
  (pad_poly k).comp StarConsequences.LinearEncoding.reduce_poly

theorem reduce_sat (k : Nat) (f : CNF Nat) : (reduce k f).Satisfiable ↔ f ∈ EUThreeSAT :=
  (pad_sat k _).trans (StarConsequences.LinearEncoding.reduce_preserves f)

theorem reduce_width (k : Nat) (f : CNF Nat) : ∀ r ∈ reduce k f,r.length ≤ 3 := by
  intro r h
  exact ((pad_shape (StarConsequences.LinearEncoding.reduce_linear f).1 r h).1.le)

theorem reduce_open {k : Nat} (large : 3 ≤ k) (f : CNF Nat) : Automatic.solve (reduce k f) = none := by
  change Star.solve (closure (reduce k f)) = none
  rw [show closure (reduce k f) = reduce k f from closure_eq large _]
  exact pad_star_none k (StarConsequences.LinearEncoding.reduce_linear f).1

def unresolvedSAT : Set (CNF Nat) :=
  {f | (∀ r ∈ f,r.length ≤ 3) ∧ Automatic.solve f = none ∧ f.Satisfiable}

private def unresolvedCheck (f : CNF Nat) : Bool :=
  StarConsequences.widthCheck f && (Automatic.solve f == none)

private theorem unresolvedCheck_exact (f : CNF Nat) :
    unresolvedCheck f = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ Automatic.solve f = none := by
  simp [unresolvedCheck,StarConsequences.widthCheck,List.all_eq_true]

private theorem unresolvedCheck_poly : ComputableInPolyTime unresolvedCheck C encBool :=
  bool_and' (computableInPolyTime_all_length_le 3) (beq Automatic.solve_poly (const none))

theorem unresolved_complete : NPComplete C unresolvedSAT := by
  have lower : NPHard C unresolvedSAT := EUThreeSAT_npHard.trans ⟨reduce 3,reduce_poly 3,fun f =>
    ⟨fun h => ⟨reduce_width 3 f,reduce_open (Nat.le_refl _) f,(reduce_sat 3 f).mpr h⟩,
      fun h => (reduce_sat 3 f).mp h.2.2⟩⟩
  have upper : PolyTimeReducible C C unresolvedSAT ThreeSAT := by
    refine ⟨fun f => if unresolvedCheck f then f else ([[]] : CNF Nat),
      unresolvedCheck_poly.ite id' (const [[]]),?_⟩
    intro f
    cases h : unresolvedCheck f with
    | true =>
      have good := (unresolvedCheck_exact f).mp h
      change _ ↔ (if unresolvedCheck f then f else [[]]) ∈ ThreeSAT
      rw [h,ite_eq_left rfl]
      exact ⟨fun yes => ⟨yes.1,yes.2.2⟩,fun yes => ⟨good.1,good.2,yes.2⟩⟩
    | false =>
      have notOpen : f ∉ unresolvedSAT := fun yes =>
        Bool.false_ne_true (h.symm.trans ((unresolvedCheck_exact f).mpr ⟨yes.1,yes.2.1⟩))
      simp [h,notOpen,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,lower⟩

theorem P_eq_NP_if_residual_decided (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask C encBool)
    (exactOn : ∀ f, (∀ r ∈ f,r.length ≤ 3) → Automatic.solve f = none → (ask f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  have test : unresolvedSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => unresolvedCheck f && ask f,bool_and' unresolvedCheck_poly native,?_⟩
    intro f
    rw [Bool.and_eq_true,unresolvedCheck_exact]
    exact ⟨fun yes => ⟨⟨yes.1,yes.2.1⟩,(exactOn f yes.1 yes.2.1).mpr yes.2.2⟩,
      fun yes => ⟨yes.1.1,yes.1.2,(exactOn f yes.1.1 yes.1.2).mp yes.2⟩⟩
  exact unresolved_complete.P_eq_NP_of_mem_P test enc

theorem previous_pair_stalls (changed : Bool) :
    (find (Automatic.Controls.raw changed)).isSome = true ∧ find (pad 3 (Automatic.Controls.raw changed)) = none := by
  obtain ⟨g,h,_⟩ := Automatic.Controls.find_from_raw changed
  exact ⟨by simp [h],find_none (Nat.le_refl _) _⟩

theorem previous_pair_preserves_answers :
    ¬ (pad 3 (Automatic.Controls.raw false)).Satisfiable ∧ (pad 3 (Automatic.Controls.raw true)).Satisfiable := by
  obtain ⟨dead,live⟩ := Automatic.Controls.opposite_after_saturation
  exact ⟨fun yes => dead ((closure_sat _).mpr ((pad_sat 3 _).mp yes)),(pad_sat 3 _).mpr ((closure_sat _).mp live)⟩

end CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.Padding
