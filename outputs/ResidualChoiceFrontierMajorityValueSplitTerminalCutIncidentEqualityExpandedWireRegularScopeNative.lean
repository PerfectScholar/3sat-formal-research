import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularScope

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (encForm encTriple)
open SingleScope (Located coreName exteriorRow encoding regionQuery)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev L := encList N

private theorem coreName_poly : ComputableInPolyTime coreName N N :=
  binary_add' (binary_mul' (const 2) id') (const 4)

private theorem name_poly (k : Tag) : ComputableInPolyTime (fun n => name n k) N N := by
  by_cases zero : k.val = 0
  · simpa only [name,zero,ite_true] using (const (encIn := N) (encOut := N) (0 : Nat))
  by_cases terminal : k.val = 1
  · simpa [name,terminal] using coreName_poly
  have auxiliary : ComputableInPolyTime (fun n : Nat => 8*n+2*(k.val-2)+5) N N :=
    binary_add' (binary_add' (binary_mul' (const 8) id') (const (2*(k.val-2)))) (const 5)
  simpa only [name,zero,terminal,ite_false] using auxiliary

theorem connector_poly : ComputableInPolyTime connector N encForm := by
  have row (p : Pattern) : ComputableInPolyTime (fun n => placement n p) N encTriple :=
    (name_poly p.1).prod ((name_poly p.2.1).prod (name_poly p.2.2))
  have rows (l : List Pattern) :
      ComputableInPolyTime (fun n => l.map (placement n)) N encForm := by
    induction l with
    | nil => exact const []
    | cons p tail ih => exact cons' (row p) ih
  exact rows pattern

private theorem rename_poly : ComputableInPolyTime (Pivot.rename coreName) encTriple encTriple := by
  let tails := snd N E
  exact (coreName_poly.comp (fst N E)).prod
    ((coreName_poly.comp tails.fst').prod (coreName_poly.comp tails.snd'))

theorem localRows_poly : ComputableInPolyTime localRows encQuery encForm := by
  let pins := snd encForm E
  have keys : ComputableInPolyTime Ports.Closure.keys encQuery L :=
    (AutarkyProfile.dedup_poly N).comp
      (cons' pins.fst' (cons' pins.snd' (Pivot.names_poly.comp (fst encForm E))))
  have attachments := flatMapWithInput (f := fun (_ : Query) n => connector n)
    keys (connector_poly.comp (snd encQuery N))
  exact listAppend' ((map rename_poly).comp (fst encForm E)) attachments

theorem place_poly : ComputableInPolyTime place encQuery encoding := by
  let pins := snd encForm E
  have ends := (coreName_poly.comp pins.fst').prod (coreName_poly.comp pins.snd')
  have rows := listAppend' localRows_poly (const [exteriorRow])
  exact (rows.prod (const (1,2))).prod ends

def image {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) : Located := place (wireImage g f)

theorem image_poly {cap : Nat} (g : OrientedWire (cap+2)) : ComputableInPolyTime (image g) encCNF encoding :=
  place_poly.comp (wireImage_poly g)

theorem image_region_poly {cap : Nat} (g : OrientedWire (cap+2)) :
    ComputableInPolyTime (regionQuery ∘ image g) encCNF encQuery :=
  SingleScope.regionQuery_poly.comp (image_poly g)

def Admissible (p : Located) : Prop :=
  SingleScope.Admissible p ∧ NoSingletonName (regionQuery p).1

theorem image_promise {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) : Admissible (image g f) := by
  have linear := (wireImage_fixed g f).1.1
  refine ⟨⟨place_single _ ?_,place_ambient_pinned _,scoped_linear _ linear⟩,scoped_noSingleton _ linear⟩
  change NAE.rootName 2 ≠ NAE.rootName 3
  decide

theorem image_exact {cap : Nat} (g : OrientedWire (cap+2)) (f : CNF Nat) :
    Pinned (regionQuery (image g f)) ↔ f ∈ NAEEUThreeSAT :=
  (scoped_pinned_exact _ (wireImage_fixed g f).1.1).trans (wireImage_exact g f)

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

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope
