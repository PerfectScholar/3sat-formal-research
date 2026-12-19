import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSingleScope

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open SignedSharing (Form encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev L := encList N

abbrev encoding : Located ↪ List Bool := encPair encQuery E

private theorem offset_poly (k : Nat) : ComputableInPolyTime (fun n : Nat => 2*n+k) N N :=
  binary_add' (binary_mul' (const 2) id') (const k)

private theorem coreName_poly : ComputableInPolyTime coreName N N := offset_poly 4

private theorem spoke_poly : ComputableInPolyTime spoke N encTriple :=
  coreName_poly.prod ((const 0).prod (offset_poly 5))

private theorem rename_poly : ComputableInPolyTime (Pivot.rename coreName) encTriple encTriple := by
  let tails := snd N E
  exact (coreName_poly.comp (fst N E)).prod
    ((coreName_poly.comp tails.fst').prod (coreName_poly.comp tails.snd'))

theorem localRows_poly : ComputableInPolyTime localRows encQuery encForm := by
  let pins := snd encForm E
  have keys : ComputableInPolyTime Ports.Closure.keys encQuery L :=
    (AutarkyProfile.dedup_poly N).comp
      (cons' pins.fst' (cons' pins.snd' (Pivot.names_poly.comp (fst encForm E))))
  exact listAppend' ((map rename_poly).comp (fst encForm E)) ((map spoke_poly).comp keys)

theorem place_poly : ComputableInPolyTime place encQuery encoding := by
  let pins := snd encForm E
  have aperture := (coreName_poly.comp pins.fst').prod (coreName_poly.comp pins.snd')
  have formula := listAppend' localRows_poly (const [exteriorRow])
  exact (formula.prod (const (1,2))).prod aperture

theorem regionQuery_poly : ComputableInPolyTime regionQuery encoding encQuery := by
  let q := fst encQuery E
  have inside := Ports.Bundle.gathered_poly
  have restricted := Ports.body_poly.comp (q.fst'.prod inside)
  exact restricted.prod (snd encQuery E)

def image {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) : Located := place (wireImage g f)

theorem image_poly {cap : Nat} (g : OrientedWire (cap+2)) : ComputableInPolyTime (image g) encCNF encoding :=
  place_poly.comp (wireImage_poly g)

def Admissible (p : Located) : Prop :=
  HasSingleRegion p ∧ Pinned p.1 ∧ Linear (regionQuery p).1

theorem image_promise {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) :
    Admissible (image g f) := by
  refine ⟨place_single _ ?_,place_ambient_pinned _,scoped_linear _ (wireImage_fixed g f).1.1⟩
  change NAE.rootName 2 ≠ NAE.rootName 3
  decide

theorem image_exact {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) :
    Pinned (regionQuery (image g f)) ↔ f ∈ NAEEUThreeSAT :=
  (scoped_pinned_exact _ (wireImage_fixed g f).1.1.1).trans (wireImage_exact g f)

def RegionOpposite : Set Located := {p | Admissible p ∧ Pinned (regionQuery p)}

def RegionEquality : Set Located :=
  {p | Admissible p ∧ Wires.RoleExpansion.PinsEqualInAllModels (regionQuery p)}

theorem regionOpposite_npHard : NPHard encoding RegionOpposite := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  apply NAEEUThreeSAT_npComplete.2.trans
  refine ⟨image g,image_poly g,fun f => ?_⟩
  change f ∈ NAEEUThreeSAT ↔ Admissible (image g f) ∧ Pinned (regionQuery (image g f))
  rw [and_iff_right (image_promise g f),image_exact]

theorem regionEquality_coNPHard : coNPHard encoding RegionEquality := by
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  apply (NPHard.compl NAEEUThreeSAT_npComplete.2).trans
  refine ⟨image g,image_poly g,fun f => ?_⟩
  change f ∉ NAEEUThreeSAT ↔ Admissible (image g f) ∧
    Wires.RoleExpansion.PinsEqualInAllModels (regionQuery (image g f))
  rw [and_iff_right (image_promise g f),Wires.RoleExpansion.all_models_equal_iff_no_pinned,image_exact]

theorem P_eq_NP_of_regionEquality_solver (answer : Located → Bool)
    (runtime : ComputableInPolyTime answer encoding encBool)
    (spec : ∀ p, Admissible p →
      (answer p = true ↔ Wires.RoleExpansion.PinsEqualInAllModels (regionQuery p)))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  classical
  obtain ⟨g⟩ := exists_orientedWire_unconditional (0+2)
  have inP : NAEEUThreeSAT ∈ P encCNF := by
    refine ⟨fun f => !(answer (image g f)),(bool_not.comp runtime).comp (image_poly g),fun f => ?_⟩
    have answer_exact := (spec _ (image_promise g f)).trans
      ((Wires.RoleExpansion.all_models_equal_iff_no_pinned _).trans (not_congr (image_exact g f)))
    simp only [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_not.symm.trans (not_congr answer_exact).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P inP enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
