import ResidualPhaseRelativeBorderPortChainMixedClosure

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable encTable_apply computableInPolyTime_tableRows)

private abbrev V := encNat
private abbrev B := encBool
private abbrev W := encList B
private abbrev C := encConstraint encTable V
private abbrev E := encodeTables
private abbrev O := encOption B

set_option maxHeartbeats 1350000

private theorem constraint_bits {c d : Constraint Table Nat} (sub : FewerRows c d) :
    (C c).length≤(C d).length := by
  have rows : (encList W c.rel.rows).length≤(encList W d.rel.rows).length := by
    simp only [length_encList]
    exact (sub.rows.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  simp only [W,B] at rows
  simp only [C,encConstraint_apply,encTable_apply,length_encPair,sub.scope,sub.arity]
  omega

theorem below_bits {f g : Tables} (sub : Below g f) : (E g).length≤(E f).length := by
  induction sub with
  | nil => rfl
  | @cons c d gt ft h tail ih =>
    have here : ((encConstraint encTable encNat) c).length≤((encConstraint encTable encNat) d).length :=
      constraint_bits h
    simp only [E,encodeTables,encCSP,length_encList,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem volume_bits (f : Tables) : volume f≤(E f).length := by
  induction f with
  | nil => rfl
  | cons c tail ih =>
    have rows := length_le_length_encList W c.rel.rows
    have rowFits : (encList W c.rel.rows).length≤(C c).length := by
      simp only [C,W,B,encConstraint_apply,encTable_apply,length_encPair]
      omega
    have : c.rel.rows.length≤((encConstraint encTable encNat) c).length := rows.trans rowFits
    simp only [E,encodeTables,encCSP,volume,length_encList,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem volume_poly : ComputableInPolyTime volume E encUnary := by
  let table := encConstraint_rel_polyTime (id' (encIn := C))
  have length := (length_list W).comp (computableInPolyTime_tableRows.comp table)
  have rowMarks := replicate length (const (encOut := B) true)
  have program := (length_list B).comp ((flatten B).comp (map rowMarks))
  exact program.of_enc_eq fun f => by
    simp [volume,List.length_flatten,List.map_map,Function.comp_def]

attribute [local irreducible] ProjectedPins.shadow BinaryInterface.trim AffineFrame.board AffineFrame.trim

theorem byBinary_poly : ComputableInPolyTime byBinary E E := by
  have data : ComputableInPolyTime (fun f : Tables => (ProjectedPins.shadow f,f))
      E (encPair encCNF E) := ProjectedPins.shadow_poly.prod id'
  exact (BinaryInterface.trim_poly.comp data).of_enc_eq (fun _ => rfl)

theorem byAffine_poly : ComputableInPolyTime byAffine E E := by
  have data : ComputableInPolyTime (fun f : Tables => (AffineFrame.board f,f))
      E (encPair XORSAT.encoding E) := AffineFrame.board_poly.prod id'
  exact (AffineFrame.trim_poly.comp data).of_enc_eq (fun _ => rfl)

theorem step_poly : ComputableInPolyTime step E E :=
  byAffine_poly.comp byBinary_poly

theorem close_poly : ComputableInPolyTime close E E :=
  (iterate_spec volume_poly id' step_poly (fun f _ g => (E g).length≤(E f).length)
    (fun _ => le_rfl) (fun _ _ g _ h => (below_bits (step_below g)).trans h) PolyBounded.self
    (fun _ _ _ _ h => h)).1

attribute [local irreducible] BinaryExact.direct AffineFrame.screen close AffineFrame.solve

theorem inspect_poly : ComputableInPolyTime inspect E O := by
  have found := (optionSome B).comp (snd E B)
  have routed := BinaryExact.direct_poly.optionElimWithInput (body := fun _ b => some b) AffineFrame.screen_poly found
  exact routed.of_enc_eq (fun f => by cases h : BinaryExact.direct f <;> simp [inspect,h])

attribute [local irreducible] inspect

theorem solve_poly : ComputableInPolyTime solve encodeNet O := by
  have found := (optionSome B).comp (snd encodeNet B)
  have probe := inspect_poly.comp (close_poly.comp BinaryExact.unlifted_poly)
  have routed := probe.optionElimWithInput (body := fun _ b => some b) AffineFrame.solve_poly found
  have branch : ComputableInPolyTime (fun net : Network =>
      match inspect (close (BinaryExact.unlifted net)) with
      | some b => some b
      | none => AffineFrame.solve net) encodeNet O :=
    routed.of_enc_eq (fun net => by cases h : inspect (close (BinaryExact.unlifted net)) <;> simp [h])
  exact narrow_poly.ite branch (const none)

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.MixedClosure
