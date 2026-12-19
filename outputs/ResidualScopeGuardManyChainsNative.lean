import ResidualScopeGuardManyChains

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)

abbrev encInstance := encPair encCNF encCNF

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev J := encPair R U

theorem original_poly : ComputableInPolyTime original N N := binary_mul' (const 3) id'

private theorem first_poly : ComputableInPolyTime first U N :=
  binary_add' (original_poly.comp unary_to_binary) (const 1)

private theorem last_poly : ComputableInPolyTime last U N :=
  binary_add' (original_poly.comp unary_to_binary) (const 2)

private theorem carry_poly : ComputableInPolyTime carry L L :=
  (original_poly.comp (fst N B)).prod (snd N B)

private theorem singleton_poly : ComputableInPolyTime singleton N R :=
  cons' (original_poly.prod (const true)) (const [])

private theorem selector_poly : ComputableInPolyTime selector U R :=
  cons' (first_poly.prod (const true)) (cons' (last_poly.prod (const true)) (const []))

theorem block_poly : ComputableInPolyTime block J C := by
  let i := snd R U
  have left (b : Bool) : ComputableInPolyTime (fun p : Clause Nat × Nat => (first p.2,b)) J L :=
    (first_poly.comp i).prod (const b)
  have right (b : Bool) : ComputableInPolyTime (fun p : Clause Nat × Nat => (last p.2,b)) J L :=
    (last_poly.comp i).prod (const b)
  have access (index : Nat) := carry_poly.comp ((EUThreeSAT.computableInPolyTime_literalAt index).comp (fst R U))
  have two := cons' (left false) (cons' (right true) (const ([] : Clause Nat)))
  have front := cons' (left false) (cons' (access 0) (const ([] : Clause Nat)))
  have center := cons' (left true) (cons' (right false) (cons' (access 1) (const ([] : Clause Nat))))
  have back := cons' (right true) (cons' (access 2) (const ([] : Clause Nat)))
  exact cons' two (cons' front (cons' center (cons' back (const []))))

theorem chains_poly : ComputableInPolyTime chains C C := by
  have indices := ComputableInPolyTime.range.comp (length_list R)
  have byRow := (map selector_poly).comp indices
  have byName := (map singleton_poly).comp (CNF.computableInPolyTime_distinctVars N)
  exact listAppend' byName byRow

theorem encode_poly : ComputableInPolyTime encode C encInstance := by
  have formula : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap block) C C :=
    flatMapWithInput (f := fun (_ : CNF Nat) p => block p) (zipIdx R) (block_poly.comp (snd C J))
  exact formula.prod chains_poly

theorem reduce_poly : ComputableInPolyTime reduce C encInstance :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite encode_poly (const rejectInstance)

theorem language_npHard : NPHard encInstance Language :=
  EUThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

theorem P_eq_NP_if_decided (decide : Instance → Bool)
    (native : ComputableInPolyTime decide encInstance B)
    (correct : ∀ p, Shape p → (decide p = true ↔ p.1.Satisfiable)) {X : Type} (enc : X ↪ List Bool) :
    P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨decide ∘ reduce,native.comp reduce_poly,?_⟩
    intro f
    have sat : (reduce f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
      (and_iff_right (reduce_shape f) : (Shape (reduce f) ∧ (reduce f).1.Satisfiable) ↔ (reduce f).1.Satisfiable).symm.trans
        (reduce_exact f)
    exact ((correct (reduce f) (reduce_shape f)).trans sat).symm
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains
