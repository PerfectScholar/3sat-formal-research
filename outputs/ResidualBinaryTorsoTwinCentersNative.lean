import ResidualBinaryTorsoTwinCenters

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.TwinCenters

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev V := encList N
private abbrev R := encList (encPair N B)

set_option maxHeartbeats 400000

theorem anchors_poly : ComputableInPolyTime anchors Q V := by
  let p := snd C E
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C E)
  exact (AutarkyProfile.dedup_poly N).comp (cons' p.fst' (cons' p.snd' names))

theorem center_poly : ComputableInPolyTime center Q N := by
  let p := snd C E
  exact binary_add' (binary_add' (Cycle.fresh_poly.comp (fst C E)) p.fst') p.snd'

private theorem wire_poly : ComputableInPolyTime (fun p : Nat × Nat => wire p.1 p.2) E R := by
  let h := fst N N
  let v := snd N N
  let h' := binary_add' h (const 1)
  exact cons' (v.prod (const true (encOut := B))) (cons' (h.prod (const true (encOut := B)))
    (cons' (h'.prod (const true (encOut := B))) (const [])))

attribute [local irreducible] center anchors ComputableInPolyTime encPair encList in
theorem wires_poly : ComputableInPolyTime wires Q C := by
  let k := encPair N V
  have getCenter := (fst k N).fst'
  have build := mapWithInput (f := fun (p : Nat × List Nat) v => wire p.1 v) (snd N V)
    (wire_poly.comp (getCenter.prod (snd k N)))
  exact build.comp (center_poly.prod anchors_poly)

attribute [local irreducible] wires ComputableInPolyTime encPair encList in
theorem reinforce_poly : ComputableInPolyTime reinforce Q Q :=
  (listAppend' (fst C E) wires_poly).prod (snd C E)

end CanonicalResidual.BinaryTorsoPath.TwoCut.TwinCenters

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath
open Articulation.Contraction.Sweep (direct direct_exact direct_poly)

local notation "sweepRun" => Articulation.Contraction.Sweep.run

def reinforcedGuard (p : Located) (different : Bool) : CNF Nat :=
  (TwoCut.TwinCenters.reinforce (TwoCut.Guards.attach (asQuery p) different)).1

theorem reinforced_guard_poly (different : Bool) :
    ComputableInPolyTime (reinforcedGuard · different) encoding encCNF :=
  (TwoCut.TwinCenters.reinforce_poly.comp
    (TwoCut.Guards.attach_poly.comp (asQuery_poly.prod (const different (encOut := encBool))))).fst'

theorem reinforced_guard_width (p : Located) (different : Bool) :
    ∀ r ∈ reinforcedGuard p different, r.length ≤ 3 :=
  TwoCut.TwinCenters.reinforce_width (guarded_width p different)

theorem opposite_reinforced_exact (p : Located) :
    (reinforcedGuard p true).Satisfiable ↔ Pinned (regionQuery p) :=
  (TwoCut.TwinCenters.reinforce_sat _).trans (different_guard_sat p)

theorem opposite_reinforced_center_profile (p : Located) (b : TwoCut.Bits) :
    TwoCut.admits (TwoCut.TwinCenters.centerQuery (TwoCut.Guards.attach (asQuery p) true)) b ↔
      (b.1 || b.2) = true ∧ Pinned (regionQuery p) := by
  rw [TwoCut.TwinCenters.center_profile]
  change ((b.1 || b.2) = true ∧ (guarded p true).Satisfiable) ∨ (guarded p true).eval (fun _ => true) = true ↔ _
  have noConstant : (guarded p true).eval (fun _ => true) ≠ true := by
    intro yes
    have both : ((asQuery p).1.eval (fun _ => true) &&
        (TwoCut.Guards.screen (asQuery p).2 true).eval (fun _ => true)) = true := by
      simpa only [guarded,TwoCut.Guards.attach,CNF.eval_append] using yes
    exact Bool.noConfusion ((TwoCut.Guards.screen_exact ..).mp (Bool.and_eq_true_iff.mp both).2)
  simp [noConstant,different_guard_sat]

theorem reinforced_guard_fixed {p : Located} {different : Bool} (h : direct (reinforcedGuard p different) = none) :
    sweepRun (reinforcedGuard p different) = reinforcedGuard p different :=
  TwoCut.TwinCenters.fixed_when_open _ h

theorem reinforced_screen_fixed {p : Located} {different : Bool} (h : direct (reinforcedGuard p different) = none) :
    TwoCut.Guards.screen (asQuery p).2 different ⊆ sweepRun (reinforcedGuard p different) :=
  TwoCut.TwinCenters.keeps_screen_when_open (asQuery p) different h

private def solveOr (fallback : CNF Nat → Bool) (f : CNF Nat) : Bool :=
  match direct f with
  | none => fallback f
  | some b => b

private theorem solveOr_poly {fallback : CNF Nat → Bool}
    (cost : ComputableInPolyTime fallback encCNF encBool) : ComputableInPolyTime (solveOr fallback) encCNF encBool := by
  have dispatch := optionElimWithInput (body := fun (_ : CNF Nat) b => b) direct_poly cost (snd encCNF encBool)
  exact dispatch.of_enc_eq fun f => by cases h : direct f <;> simp [solveOr,h]

attribute [local irreducible] solveOr reinforcedGuard ComputableInPolyTime encPair encList in
theorem P_eq_NP_of_open_reinforced_solver (answer : CNF Nat → Bool)
    (cost : ComputableInPolyTime answer encCNF encBool)
    (correct : ∀ p, Admissible p → direct (reinforcedGuard p true) = none →
      (answer (reinforcedGuard p true) = true ↔ (reinforcedGuard p true).Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  have transform : ComputableInPolyTime (fun f => reinforcedGuard (image g f) true) encCNF encCNF :=
    (reinforced_guard_poly true).comp (image_poly g)
  have decides : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨fun f => solveOr answer (reinforcedGuard (image g f) true),
      (solveOr_poly cost).comp transform,?_⟩
    intro f
    have reduce := (opposite_reinforced_exact (image g f)).trans (image_exact g f)
    have sound : solveOr answer (reinforcedGuard (image g f) true) = true ↔
        (reinforcedGuard (image g f) true).Satisfiable := by
      unfold solveOr
      cases h : direct (reinforcedGuard (image g f) true) with
      | none => exact correct _ (image_promise g f) h
      | some b => exact direct_exact h
    exact (sound.trans reduce).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decides enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
