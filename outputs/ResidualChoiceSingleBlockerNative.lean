import ResidualChoiceSingleBlockerProjection
import ResidualChoiceSideProjectionNative

namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev H := encList V
private abbrev E := encPair encNat encNat
private abbrev ES := encList E
private abbrev B := ConflictTransversal.encVertex
private abbrev T := encPair B L
abbrev encChoices : Choices ↪ List Bool := encPair ES (encPair H H)

theorem leftName_poly : ComputableInPolyTime leftName L encNat :=
  binary_add' (binary_mul' (const 4) (fst encNat encBool))
    ((snd encNat encBool).ite (const 2) (const 0))

theorem rightName_poly : ComputableInPolyTime rightName B encNat := by
  let index := ThreeSATThree.computableInPolyTime_numberCopy.comp
    ((const (encOut := encNat) 0).prod (id' (encIn := B)))
  exact binary_add' (binary_mul' (const 2) index) (const 1)

theorem blocker_poly : ComputableInPolyTime blocker L encNat :=
  leftName_poly.comp ((fst encNat encBool).prod (bool_not.comp (snd encNat encBool)))

private theorem pairs_poly : ComputableInPolyTime pairs C H := by
  have l (b : Bool) : ComputableInPolyTime (fun v : Nat => leftName (v,b)) encNat encNat :=
    leftName_poly.comp (id'.prod (const b))
  have row : ComputableInPolyTime pair encNat V := cons' (l false) (cons' (l true) (const []))
  exact (map row).comp (CNF.computableInPolyTime_distinctVars encNat)

private theorem menus_poly : ComputableInPolyTime menus C H :=
  (map (map rightName_poly)).comp ConflictTransversal.computableInPolyTime_blocks

private theorem arcs_poly : ComputableInPolyTime arcs C ES :=
  (map ((blocker_poly.comp (snd B L)).prod (rightName_poly.comp (fst B L)))).comp
    ConflictTransversal.computableInPolyTime_sites

theorem compile_poly : ComputableInPolyTime compile C encChoices :=
  arcs_poly.prod (pairs_poly.prod menus_poly)

private theorem pad_poly : ComputableInPolyTime pad R R := by
  let one := decide_eq' (length_list L) (const 1)
  exact (one.ite (listAppend' id' id') id').of_enc_eq
    (fun _ => by simp only [decide_eq_true_eq,pad])

private theorem acceptsSyntax_poly : ComputableInPolyTime acceptsSyntax C encBool := by
  let width := allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3))
    (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 3))
  let nonempty := bool_not.comp (contains (id' (encIn := C)) (const ([] : Clause Nat)))
  exact bool_and' width nonempty

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  acceptsSyntax_poly.ite (map pad_poly) (const falseCore)

theorem prepared_poly : ComputableInPolyTime prepared C C :=
  computableInPolyTime_toThreeSATThree.comp normalize_poly

theorem fromThreeSAT_poly : ComputableInPolyTime fromThreeSAT C encChoices :=
  compile_poly.comp prepared_poly

private theorem clauses_poly (sign : Bool) :
    ComputableInPolyTime (fun rs : Rows => rs.map (List.map (·,sign))) H C :=
  map (map (id'.prod (const sign)))

theorem collapsed_poly : ComputableInPolyTime collapsed C C :=
  listAppend' ((clauses_poly true).comp pairs_poly)
    ((clauses_poly false).comp (map (map blocker_poly)))

theorem direct_project_poly : ComputableInPolyTime (project ∘ fromThreeSAT) C C :=
  (collapsed_poly.comp prepared_poly).of_enc_eq (fun f => by
    change C (project (fromThreeSAT f)) = C (collapsed (prepared f))
    rw [project_collapses])

def Decision : Set Choices := {p | Fits p ∧ (project p).Satisfiable}

theorem decision_hard : NPHard encChoices Decision :=
  ThreeSAT_npHard.trans ⟨fromThreeSAT,fromThreeSAT_poly,
    fun f => (output_exact f).symm.trans (and_iff_right (fromThreeSAT_fits f)).symm⟩

theorem P_eq_NP_of_project_decider (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C encBool)
    (correct : ∀ p, Fits p → (ask (project p) = true ↔ (project p).Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ (project ∘ fromThreeSAT))
    (native.comp direct_project_poly)
    (fun f => (correct _ (fromThreeSAT_fits f)).trans (output_exact f)) enc

theorem P_eq_NP_of_shaped_decider (ask : Choices → Bool)
    (native : ComputableInPolyTime ask encChoices encBool)
    (correct : ∀ p, Fits p → (ask p = true ↔ (source p).Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ fromThreeSAT)
    (native.comp fromThreeSAT_poly)
    (fun f => (correct _ (fromThreeSAT_fits f)).trans (fromThreeSAT_exact f)) enc

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker
