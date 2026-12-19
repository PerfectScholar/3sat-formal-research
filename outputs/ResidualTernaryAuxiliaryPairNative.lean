import ResidualTernaryAuxiliaryPair
import ResidualTernaryAuxiliaryLower
import ResidualBinaryFrameSelectorHardness

/-! Native bit-time reduction to the exact image of the two-bit gadget. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn encEqn)
open PhaseJoin.AffineDenialFusion (Query encQuery)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PhaseJoin.AffinePropagationBarrier (selector lifted pickLiteral original_poly selector_poly pickLiteral_poly
  asCNF asCNF_poly asCNF_exact asCNF_width)
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_poly legalize_valid legalize_exact)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIndexed := encPair encRow encUnary

private theorem indexed_literal_poly (k : Nat) :
    ComputableInPolyTime (fun p : Clause Nat × Nat => pickLiteral p.1 k) encIndexed encLit :=
  (pickLiteral_poly k).comp (fst encRow encUnary)

private theorem affineRow_poly : ComputableInPolyTime affineRow encIndexed encEqn := by
  let lit := indexed_literal_poly 0
  let name := (original_poly.comp (fst encNat encBool)).comp lit
  let sign := (bool_not.comp (snd encNat encBool)).comp lit
  let row := cons' name (cons' (selector_poly 0) (cons' (selector_poly 1) (const ([] : List Nat))))
  exact encAffineEquation_mk_polyTime encNat row sign

private theorem binary_link_poly (k i : Nat) (sign : Bool) : ComputableInPolyTime
    (fun p : Clause Nat × Nat => [lifted (pickLiteral p.1 k),(selector p.2 i,sign)]) encIndexed encRow := by
  let renamed := ((original_poly.comp (fst encNat encBool)).prod (snd encNat encBool)).comp (indexed_literal_poly k)
  exact cons' renamed (cons' ((selector_poly i).prod (const sign)) (const ([] : Clause Nat)))

theorem encode_poly : ComputableInPolyTime encode encCNF encQuery := by
  let indexed := zipIdx encRow
  have pair : ComputableInPolyTime links encIndexed encCNF :=
    cons' (binary_link_poly 1 0 true) (cons' (binary_link_poly 2 1 false) (const ([] : CNF Nat)))
  exact ((map affineRow_poly).comp indexed).prod
    (flatMapWithInput (f := fun (_ : CNF Nat) p => links p) indexed (pair.comp (snd encCNF encIndexed)))

def prepare (f : CNF Nat) : Query := encode (legalize f)

theorem prepare_poly : ComputableInPolyTime prepare encCNF encQuery := encode_poly.comp legalize_poly

theorem prepare_exact (f : CNF Nat) : Satisfiable (prepare f) ↔ f ∈ ThreeSAT :=
  (sat_iff _ (legalize_valid f)).trans (legalize_exact f)

abbrev Image := {q : Query // ∃ f : CNF Nat, q = prepare f}

def encImage : Image ↪ List Bool := (Function.Embedding.subtype _).trans encQuery

def imageSAT : Set Image := {q | Satisfiable q.1}

def toImage (f : CNF Nat) : Image := ⟨prepare f,⟨f,rfl⟩⟩

theorem toImage_poly : ComputableInPolyTime toImage encCNF encImage :=
  prepare_poly.of_enc_eq (fun _ => rfl)

theorem image_reduction : PolyTimeReducible encCNF encImage ThreeSAT imageSAT :=
  ⟨toImage,toImage_poly,fun f => (prepare_exact f).symm⟩

theorem image_widths (q : Image) :
    (∀ e ∈ q.1.1, e.vars.length = 3) ∧ (∀ r ∈ q.1.2, r.length = 2) := by
  obtain ⟨q,⟨f,rfl⟩⟩ := q
  exact widths (legalize f)

theorem image_complete : NPComplete encImage imageSAT := by
  have read : ComputableInPolyTime (fun q : Image => q.1) encImage encQuery := by
    obtain ⟨d,b,program⟩ := (id' (encIn := encQuery)).exists_degree
    exact (program.restrict _).computableInPolyTime
  have back : PolyTimeReducible encImage encCNF imageSAT ThreeSAT := by
    refine ⟨fun q => asCNF q.1,asCNF_poly.comp read,fun q => ?_⟩
    obtain ⟨rows,clauses⟩ := image_widths q
    have short (e) (he : e ∈ q.1.1) : e.vars.length ≤ 3 := (rows e he).le
    have width (c) (hc : c ∈ q.1.2) : c.length ≤ 3 := (clauses c hc).le.trans (by decide)
    have exact' : (asCNF q.1).Satisfiable ↔ Satisfiable q.1 := exists_congr (asCNF_exact q.1 short)
    change Satisfiable q.1 ↔ (∀ c ∈ asCNF q.1, c.length ≤ 3) ∧ (asCNF q.1).Satisfiable
    exact ⟨fun h => ⟨asCNF_width _ short width,exact'.mpr h⟩,fun h => exact'.mp h.2⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans image_reduction⟩

theorem P_eq_NP_of_image_solver (ask : Image → Bool) (time : ComputableInPolyTime ask encImage encBool)
    (exact' : ∀ q, ask q = true ↔ Satisfiable q.1) {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ toImage) (time.comp toImage_poly)
    (fun f => (exact' (toImage f)).trans (prepare_exact f)) enc

def cornerBoard (p : Point) : AffineSystem (Vars Bool) :=
  [⟨[.inl 0,.inr false,.inr true],reads p 0⟩]

def cornerLinks (p : Point) : CNF (Vars Bool) :=
  [[(.inl 1,!reads p 1),(.inr false,true)],[(.inl 2,!reads p 2),(.inr true,false)]]

private theorem corner_model (p q : Point) (a : Auxiliary.Assignment Bool) (on : On a q) :
    (cornerBoard p).Holds a ∧ (cornerLinks p).eval a = true ↔
      Gadget (reads q 0 == !reads p 0) (reads q 1 == !reads p 1) (reads q 2 == !reads p 2)
        (a (.inr false)) (a (.inr true)) := by
  have affine : (cornerBoard p).Holds a ↔
      (a (.inr false) ^^ a (.inr true)) = (reads q 0 == !reads p 0) := by
    simpa [cornerBoard,AffineSystem.Holds,AffineEquation.Holds,Bool.add_eq_xor,on 0] using
      parity_eval (reads q 0) (!reads p 0) (a (.inr false)) (a (.inr true))
  simp [affine,Gadget,cornerLinks,CNF.eval_cons,Clause.eval_cons,Literal.eval,on 1,on 2]

private theorem mismatch (p q : Point) :
    ((reads q 0 == !reads p 0) || (reads q 1 == !reads p 1) || (reads q 2 == !reads p 2)) = true ↔ q ≠ p := by
  revert p q
  decide +kernel

theorem corner_exact (p : Point) : OneMissing (cornerBoard p) (cornerLinks p) p := by
  intro q
  constructor
  · rintro ⟨a,on,es,cnf⟩
    exact (mismatch p q).mp (reflects _ _ _ _ _ ((corner_model p q a on).mp ⟨es,cnf⟩))
  · intro diff
    obtain ⟨u,v,good⟩ := (gadget_exact _ _ _).mpr ((mismatch p q).mpr diff)
    let a : Auxiliary.Assignment Bool := Sum.elim (reads q) (fun i => if i then v else u)
    have on : On a q := fun _ => rfl
    exact ⟨a,on,(corner_model p q a on).mpr good⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair
