import ResidualColourNeighbourhoodBoundaryNAEStall

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev S := encPair H V
private abbrev BankEncoding := encList S
private abbrev Lit := encPair N B
private abbrev T := encPair N E
private abbrev C := encCNF

private theorem signed_name_poly : ComputableInPolyTime signedName Lit N := by
  let main := binary_mul' (const (encIn := Lit) (encOut := N) 3) (fst N B)
  let tag := (snd N B).ite (const (encOut := N) 0) (const (encOut := N) 1)
  exact binary_add' main tag

private theorem ports_poly : ComputableInPolyTime ports T V :=
  cons' (fst N E) (cons' (snd N E).fst' (cons' (snd N E).snd' (const (encOut := V) [])))

theorem triangle_site_poly : ComputableInPolyTime triangleSite T S := by
  let u := fst N E
  let v := (snd N E).fst'
  let w := (snd N E).snd'
  let e₂ := (const (encOut := N) 2).prod u
  let e₅ := (const (encOut := N) 5).prod v
  let e₈ := (const (encOut := N) 8).prod w
  let pendant := const (encIn := T) (encOut := Es) [(2,11),(5,14),(8,17)]
  let cycle := const (encIn := T) (encOut := Es) [(2,5),(5,8),(8,2)]
  let vertices := listAppend' ports_poly (const (encOut := V) [2,5,8,11,14,17])
  let edges := listAppend' cycle (cons' e₂ (cons' e₅ (cons' e₈ pendant)))
  exact (vertices.prod edges).prod ports_poly

theorem palette_poly : ComputableInPolyTime palette V S :=
  (((id' (encIn := V)).prod (const (encOut := Es) [])).prod (id' (encIn := V)))

private theorem wire_poly : ComputableInPolyTime (fun p : Nat × Nat => wire p.1 p.2) E S := by
  let vertices := cons' (fst N N) (cons' (snd N N) (const (encOut := V) []))
  let edge := cons' (id' (encIn := E)) (const (encOut := Es) [])
  exact (vertices.prod edge).prod vertices

theorem source_wire_poly : ComputableInPolyTime sourceWire N S := by
  let read (flag : Bool) := signed_name_poly.comp ((id' (encIn := N)).prod (const (encOut := B) flag))
  exact wire_poly.comp ((read true).prod (read false))

theorem clause_ports_poly : ComputableInPolyTime clausePorts (encClause N) T := by
  let read (i : Nat) := signed_name_poly.comp (EUThreeSAT.computableInPolyTime_literalAt i)
  exact (read 0).prod ((read 1).prod (read 2))

theorem source_palette_poly : ComputableInPolyTime sourcePalette C V := by
  let ctx := snd C N
  let read (flag : Bool) := signed_name_poly.comp (ctx.prod (const (encOut := B) flag))
  let both := cons' (read true) (cons' (read false) (const (encOut := V) []))
  exact flatMapWithInput (f := fun (_ : CNF Nat) v => [signedName (v,true),signedName (v,false)])
    (CNF.computableInPolyTime_distinctVars N) both

theorem image_poly : ComputableInPolyTime image C BankEncoding := by
  let binary := palette_poly.comp source_palette_poly
  let wires := (map source_wire_poly).comp (CNF.computableInPolyTime_distinctVars N)
  let triangles := map (triangle_site_poly.comp clause_ports_poly)
  exact cons' binary (listAppend' wires triangles)

theorem guarded_image_poly : ComputableInPolyTime guardedImage C BankEncoding :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite image_poly (const (encOut := BankEncoding) [wire 0 0])

def RepresentedBanks : Set Bank := {sites | Represented sites}

theorem signed_nae_reduces : PolyTimeReducible C BankEncoding NAEEUThreeSAT RepresentedBanks :=
  ⟨guardedImage,guarded_image_poly,fun f => (guarded_image_exact f).symm⟩

theorem represented_banks_npHard : NPHard BankEncoding RepresentedBanks :=
  NAEEUThreeSAT_npHard.trans signed_nae_reduces

def UndecidedRepresentedBanks : Set Bank := {sites | Join.solve sites = none ∧ Represented sites}

theorem exists_reduction_to_undecided_banks :
    ∃ send : CNF Nat → Bank, ComputableInPolyTime send C BankEncoding ∧
      ∀ f, Join.solve (send f) = none ∧ (Represented (send f) ↔ f ∈ NAEEUThreeSAT) := by
  obtain ⟨yes,no,⟨yesStalls,yesModel⟩,⟨noStalls,noModel⟩⟩ := exists_opposite_undecided_banks
  let send (f : CNF Nat) : Bank :=
    if EUThreeSAT.syntaxCheck f then if f.isEmpty then yes else image f else no
  have time : ComputableInPolyTime send C BankEncoding :=
    EUThreeSAT.computableInPolyTime_syntaxCheck.ite
      ((listIsEmpty' (encClause N)).ite (const yes) image_poly) (const no)
  refine ⟨send,time,?_⟩
  intro f
  change Join.solve (if EUThreeSAT.syntaxCheck f then if f.isEmpty then yes else image f else no) = none ∧
    (Represented (if EUThreeSAT.syntaxCheck f then if f.isEmpty then yes else image f else no) ↔
      f ∈ NAEEUThreeSAT)
  by_cases valid : EUThreeSAT.syntaxCheck f = true
  · rw [ite_eq_left valid]
    have width := (EUThreeSAT.syntaxCheck_iff f).mp valid
    by_cases empty : f = []
    · subst f
      change Join.solve yes = none ∧ (Represented yes ↔ ([] : CNF Nat) ∈ NAEEUThreeSAT)
      have sat : CNF.NAESatisfiable ([] : CNF Nat) := ⟨fun (_ : Nat) => false,rfl⟩
      exact ⟨yesStalls,iff_of_true yesModel ⟨width,sat⟩⟩
    · rw [ite_eq_right (fun atEmpty : f.isEmpty = true => empty (List.isEmpty_iff.mp atEmpty))]
      exact ⟨image_stays_undecided width empty,
        ⟨fun h => ⟨width,(image_exact width).mp h⟩,fun h => (image_exact width).mpr h.2⟩⟩
  · rw [ite_eq_right valid]
    exact ⟨noStalls,iff_of_false noModel (fun h => valid ((EUThreeSAT.syntaxCheck_iff f).mpr h.1))⟩

theorem undecided_represented_banks_npHard : NPHard BankEncoding UndecidedRepresentedBanks := by
  obtain ⟨send,time,exactImage⟩ := exists_reduction_to_undecided_banks
  exact NAEEUThreeSAT_npHard.trans ⟨send,time,fun f =>
    ⟨fun yes => ⟨(exactImage f).1,(exactImage f).2.mpr yes⟩,fun hit => (exactImage f).2.mp hit.2⟩⟩

private def decideSource (fallback : Bank → Bool) (f : CNF Nat) : Bool :=
  if EUThreeSAT.syntaxCheck f then
    if f.isEmpty then true else fallback (image f)
  else false

private theorem decide_source_poly (fallback : Bank → Bool)
    (cost : ComputableInPolyTime fallback BankEncoding B) :
    ComputableInPolyTime (decideSource fallback) C B :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite
    ((listIsEmpty' (encClause N)).ite (const true) (cost.comp image_poly)) (const false)

theorem P_eq_NP_if_decides_nonempty_images (fallback : Bank → Bool)
    (cost : ComputableInPolyTime fallback BankEncoding B)
    (correct : ∀ f : CNF Nat, f.IsExactThreeDistinct → f ≠ [] →
      (fallback (image f) = true ↔ Represented (image f)))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  have decides : NAEEUThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨decideSource fallback,decide_source_poly fallback cost,?_⟩
    intro f
    unfold decideSource
    by_cases valid : EUThreeSAT.syntaxCheck f = true
    · rw [ite_eq_left valid]
      have width := (EUThreeSAT.syntaxCheck_iff f).mp valid
      by_cases empty : f = []
      · subst f
        change ([] : CNF Nat) ∈ NAEEUThreeSAT ↔ true = true
        have sat : CNF.NAESatisfiable ([] : CNF Nat) := ⟨fun (_ : Nat) => false,rfl⟩
        exact ⟨fun _ => rfl,fun _ => ⟨width,sat⟩⟩
      · rw [ite_eq_right (fun yes : f.isEmpty = true => empty (List.isEmpty_iff.mp yes))]
        have exactSource : f ∈ NAEEUThreeSAT ↔ Represented (image f) :=
          ⟨fun h => (image_exact width).mpr h.2,fun h => ⟨width,(image_exact width).mp h⟩⟩
        exact exactSource.trans (correct f width empty).symm
    · rw [ite_eq_right valid]
      have impossible : f ∉ NAEEUThreeSAT := fun yes => valid ((EUThreeSAT.syntaxCheck_iff f).mpr yes.1)
      exact iff_of_false impossible Bool.false_ne_true
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decides enc

#print axioms image_poly
#print axioms represented_banks_npHard
#print axioms exists_reduction_to_undecided_banks
#print axioms undecided_represented_banks_npHard
#print axioms P_eq_NP_if_decides_nonempty_images

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier
