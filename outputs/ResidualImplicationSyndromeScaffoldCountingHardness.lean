import ResidualImplicationSyndromeScaffoldCountingNative
import ResidualImplicationSyndromeScaffoldCountingReplay

/-! Testing modulo-three consistency leaves an NP-hard Boolean lifting problem. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple triple render)
open ModThreeDense (F)

set_option maxHeartbeats 1300000
attribute [local irreducible] ComputableInPolyTime

private abbrev T := encPair encNat (encPair encNat encNat)
abbrev encTriples := encList T

def source (f : CNF Nat) : List Triple := (toPositiveOneInExactThreeSATThree f).map triple

def image (f : CNF Nat) : List Triple :=
  let ts := source f
  if compatible ts then ts else Replay.missed

theorem source_exact (f : CNF Nat) : (render (source f)).Satisfiable ↔ f ∈ ThreeSAT := by
  have target : render (source f) = Barrier.image f := rfl
  rw [target]
  exact ⟨fun yes => (Barrier.image_exact f).mp ⟨Barrier.render_width _,yes⟩,
    fun yes => ((Barrier.image_exact f).mpr yes).2⟩

theorem image_compatible (f : CNF Nat) : compatible (image f) = true := by
  by_cases h : compatible (source f) = true
  · simp [image,h]
  · simpa [image,h] using Replay.missed_compatible

private theorem source_distinct (f : CNF Nat) : Barrier.Distinct (source f) := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  obtain ⟨w,nd⟩ := exactClauses_toPositiveOneInExactThreeSATThree f r hr
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp w
  exact nd

theorem image_distinct (f : CNF Nat) : Barrier.Distinct (image f) := by
  by_cases h : compatible (source f) = true
  · simpa [image,h] using source_distinct f
  · have missedDistinct : Barrier.Distinct Replay.missed := by
      simp [Barrier.Distinct,Barrier.names,Replay.missed]
    simpa [image,h] using missedDistinct

theorem image_exact (f : CNF Nat) : (render (image f)).Satisfiable ↔ f ∈ ThreeSAT := by
  by_cases h : compatible (source f) = true
  · simpa [image,h] using source_exact f
  · have no : ¬ f ∈ ThreeSAT := by
      intro member
      obtain ⟨a,model⟩ := (source_exact f).mpr member
      exact h ((compatible_exact _).mpr ⟨_,(boolean_exact _ _).mp model⟩)
    simp [image,h,Replay.missed_unsat,no]

theorem image_poly : ComputableInPolyTime image encCNF encTriples := by
  have read (n : Nat) : ComputableInPolyTime
      (fun r : Clause Nat => r.getD n (0,false)) BatchBinary.encRow BatchBinary.encLit := by
    simp_rw [List.getD_eq_getElem?_getD]
    exact listGetDWithInput id' (const n) (0,false)
  have encode : ComputableInPolyTime triple BatchBinary.encRow T :=
    (read 0).fst'.prod ((read 1).fst'.prod (read 2).fst')
  have prepare : ComputableInPolyTime source encCNF encTriples :=
    (map encode).comp computableInPolyTime_toPositiveOneInExactThreeSATThree
  have choose := compatible_poly.ite' (id' (encIn := encTriples)) (const Replay.missed)
  exact choose.comp prepare

def Omits (ts : List Triple) : Prop := ∃ a c,Models ts a ∧ ∀ v ∈ columns ts,a v ≠ c

def CompatibleBooleanLift : Set (List Triple) :=
  {ts | compatible ts = true ∧ Barrier.Distinct ts ∧ Omits ts}

theorem image_omits (f : CNF Nat) : Omits (image f) ↔ f ∈ ThreeSAT :=
  (omit_colour (image f)).symm.trans (image_exact f)

theorem image_passes_raw (f : CNF Nat) : reject (render (image f)) = false := by
  obtain ⟨a,ha⟩ := (compatible_exact _).mp (image_compatible f)
  have ok : compatible (recover (render (image f))) = true := (compatible_exact _).mpr
    ⟨a,fun t ht => ha t ((recover_render (image f) t).mp ht)⟩
  simp [reject,ok]

def CompatibleRawSAT : Set (CNF Nat) :=
  {f | reject f = false ∧ Barrier.Fixed (Grounded.prepareCNF f) ∧ f ∈ ThreeSAT}

theorem raw_reduction : PolyTimeReducible encCNF encCNF ThreeSAT CompatibleRawSAT :=
  ⟨render ∘ image,Barrier.render_poly.comp image_poly,fun f =>
    ⟨fun h => ⟨image_passes_raw f,Barrier.raw_fixed (image_distinct f),
      Barrier.render_width _,(image_exact f).mpr h⟩,
      fun h => (image_exact f).mp h.2.2.2⟩⟩

theorem compatible_raw_npHard : NPHard encCNF CompatibleRawSAT :=
  ThreeSAT_npHard.trans raw_reduction

theorem reduction : PolyTimeReducible encCNF encTriples ThreeSAT CompatibleBooleanLift :=
  ⟨image,image_poly,fun f => ⟨fun h => ⟨image_compatible f,image_distinct f,(image_omits f).mpr h⟩,
    fun h => (image_omits f).mp h.2.2⟩⟩

theorem compatible_boolean_lift_npHard : NPHard encTriples CompatibleBooleanLift :=
  ThreeSAT_npHard.trans reduction

theorem P_eq_NP_of_lift_solver (ask : List Triple → Bool)
    (cost : ComputableInPolyTime ask encTriples encBool)
    (correct : ∀ ts, compatible ts = true → Barrier.Distinct ts → (ask ts = true ↔ Omits ts))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ image) (cost.comp image_poly)
    (fun f => (correct _ (image_compatible f) (image_distinct f)).trans (image_omits f)) enc

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Hardness
