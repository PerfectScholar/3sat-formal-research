import ResidualAffineAdaptiveOrbit
import ResidualBinaryTorsoScopedFlipsNative
import ResidualAffineDenialAdaptiveNative

namespace CanonicalResidual.AffineTriangularPivots

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encSystem)
open PhaseJoin.AffineClauseLearning (pin_poly)

private abbrev N := encNat
private abbrev A := encList N
private abbrev G := encSystem
private abbrev B := encBool
private abbrev E := encPair N encUnary
private abbrev T := encPair G (encPair A N)
private abbrev J := encPair G A

theorem cold_poly : ComputableInPolyTime cold A G := map (pin_poly.comp (id'.prod (const false)))

theorem open_poly : ComputableInPolyTime (fun p : PhaseJoin.AffineRows.Equations × (Names × Nat) =>
    openAt p.1 p.2.1 p.2.2) T B := by
  let t := snd G (encPair A N)
  have pinned := pin_poly.comp (t.snd'.prod (const true))
  have rest := listAppend' (cold_poly.comp t.fst') (fst G (encPair A N))
  exact XORSAT.computableInPolyTime_solve.comp (cons' pinned rest)

set_option maxHeartbeats 1000000 in
theorem pivots_poly : ComputableInPolyTime (fun p : PhaseJoin.AffineRows.Equations × Names => pivots p.1 p.2) J A := by
  let data := fst J E
  let pos := snd J E
  have front := listTakeWithInput data.snd' pos.snd'
  have test := open_poly.comp (data.fst'.prod (front.prod pos.fst'))
  have indexed := (zipIdx N).comp (snd G A)
  have take := filterWithInput (encIn := J) (encA := E)
    (test := fun p i => openAt p.1 (p.2.take i.2) i.1) indexed test
  exact (map (fst N encUnary)).comp take

end CanonicalResidual.AffineTriangularPivots

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn encEqn encSystem)
open AffineTriangularPivots (cold cold_poly pivots_poly)
open AffineClauseVolume (Satisfiable)

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev A := encList N
private abbrev B := encBool
private abbrev Q := encQuery
private abbrev V := encOption B

theorem padRow_poly : ComputableInPolyTime padRow R R := by
  let x := headD (encA := L) (encL := R) (0,false)
  let y := listGetDWithInput (id' (encIn := R)) (const 1) (0,false)
  let len := length_list L
  have one := cons' x (cons' x (cons' x (const ([] : Row))))
  have two := cons' x (cons' y (cons' y (const ([] : Row))))
  have caseOne := decide_eq' len (const 1)
  have caseTwo := decide_eq' len (const 2)
  apply (caseOne.ite one (caseTwo.ite two id')).of_enc_eq
  rintro (_ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩) <;> rfl

theorem pad_poly : ComputableInPolyTime pad C C := map padRow_poly

theorem kernel_poly : ComputableInPolyTime kernel G G := by
  have row : ComputableInPolyTime (fun e : Eqn => (⟨e.vars,false⟩ : Eqn)) encEqn encEqn := by fun_prop
  exact map row

theorem periods_poly : ComputableInPolyTime periods Q G :=
  listAppend' (kernel_poly.comp (fst G C))
    ((BinaryTorsoPath.TwoCut.ScopedFlips.compile_poly.comp pad_poly).comp (snd G C))

private theorem names_poly : ComputableInPolyTime labels Q A :=
  (AutarkyProfile.dedup_poly N).comp (listAppend' (AffineRows.labels_poly.comp (fst G C))
    ((CNF.computableInPolyTime_distinctVars encNat).comp (snd G C)))

set_option maxHeartbeats 1000000 in
theorem selected_poly : ComputableInPolyTime selected Q A := by
  have fits := (BinaryTorsoPath.TwoCut.ScopedFlips.width_poly.comp pad_poly).comp (snd G C)
  have chosen := pivots_poly.comp (periods_poly.prod names_poly)
  exact fits.ite chosen (const (encIn := Q) (encOut := A) [])

theorem representative_poly : ComputableInPolyTime representative Q Q :=
  (listAppend' (cold_poly.comp selected_poly) (fst G C)).prod (snd G C)

theorem drop_pinned_poly : ComputableInPolyTime (fun p : Axis × Axis => dropPinned p.1 p.2) (encPair A A) A := by
  let P := encPair A A
  have member := contains ((fst A A).comp (fst P N)) (snd P N)
  exact filterWithInput (test := fun (p : Axis × Axis) v => !p.1.contains v) (snd A A) (bool_not.comp member)

private theorem refutes_data_poly : ComputableInPolyTime
    (fun p : Axis × Query => (dropPinned p.1 (labels p.2),(cold p.1 ++ p.2.1,p.2.2))) (encPair A Q) (encPair A Q) := by
  let pinned := fst A Q
  let query := snd A Q
  have names := drop_pinned_poly.comp (pinned.prod (names_poly.comp query))
  have board := listAppend' (cold_poly.comp pinned) query.fst'
  exact names.prod (board.prod query.snd')

theorem refutes_poly (k : Nat) : ComputableInPolyTime (refutes k) Q B :=
  (check_poly k).comp (refutes_data_poly.comp (selected_poly.prod id'))

def retry (k : Nat) (q : Query) : Option Bool :=
  (Adaptive.solve k (representative q)).orElse fun _ => Adaptive.solve k q

theorem retry_exact {k : Nat} {q : Query} {b : Bool} (hit : retry k q = some b) :
    b = true ↔ Satisfiable q := by
  cases h : Adaptive.solve k (representative q) with
  | none => exact Adaptive.solve_exact (by simpa [retry,h] using hit)
  | some c =>
    have eq : c = b := by simpa [retry,h] using hit
    exact eq ▸ (Adaptive.solve_exact h).trans (representative_sat q)

theorem retry_poly (k : Nat) : ComputableInPolyTime (retry k) Q V := by
  have direct := (Adaptive.solve_poly k).comp representative_poly
  have prior := Adaptive.solve_poly k
  have stay := (optionSome B).comp (snd Q B)
  exact (optionElimWithInput (body := fun (_ : Query) b => some b) direct prior stay).of_enc_eq
    (fun q => by
      simp only [retry,Function.comp_apply]
      cases Adaptive.solve k (representative q) <;> rfl)

def solve (k : Nat) (q : Query) : Option Bool :=
  if refutes k q then some false else retry k q

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ Satisfiable q := by
  unfold solve at hit
  split at hit
  · rename_i yes
    have eq : b = false := (Option.some.inj hit).symm
    simp only [eq,Bool.false_eq_true,false_iff]
    exact refutes_sound yes
  · exact retry_exact hit

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Q V :=
  (refutes_poly k).ite (const (some false)) (retry_poly k)

def decideCNF (f : CNF Nat) : Option Bool := solve 4 (AffineClauseBatch.body f).2

theorem decideCNF_exact {f : CNF Nat} {b : Bool} (hit : decideCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (AffineClauseBatch.body_exact f))

theorem decideCNF_poly : ComputableInPolyTime decideCNF C V :=
  (solve_poly 4).comp (AffineClauseBatch.body_poly.snd')

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit

#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.refutes_poly
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.decideCNF_exact
#print axioms CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.Orbit.decideCNF_poly
