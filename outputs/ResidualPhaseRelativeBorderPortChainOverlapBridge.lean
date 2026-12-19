import ResidualPhaseRelativeBorderPortChainOverlapGadget
import ResidualPhaseRelativeBorderPortChainOverlapNative

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev B := encBool
private abbrev V := encNat
private abbrev L := encPair V B
private abbrev R := encList L
private abbrev J := encPair R encUnary
private abbrev E := encodeTables

set_option maxHeartbeats 1450000

private theorem rename_poly : ComputableInPolyTime rename L L :=
  (binary_mul' (const 2) (fst V B)).prod (snd V B)

private theorem block_poly : ComputableInPolyTime block J encCNF := by
  let row := fst R encUnary
  let i := unary_to_binary.comp (snd R encUnary)
  let base := binary_mul' (const 6) i
  let bit (k : Nat) (s : Bool) :=
    (binary_add' (binary_add' base (const (2*k))) (const 1)).prod (const (encOut := B) s)
  let original (n : Nat) := rename_poly.comp (listGetDWithInput row (const (encOut := encUnary) n)
    ((0,false) : Literal Nat))
  let triple {a b c : (Clause Nat × Nat) → Literal Nat}
      (pa : ComputableInPolyTime a J L) (pb : ComputableInPolyTime b J L) (pc : ComputableInPolyTime c J L) :=
    cons' pa (cons' pb (cons' pc (const (encOut := R) [])))
  let top := triple (original 0) (original 1) (bit 0 true)
  let first := triple (bit 0 false) (original 2) (bit 1 true)
  let second := triple (bit 0 false) (original 2) (bit 2 true)
  let last := triple (original 2) (bit 1 false) (bit 2 false)
  exact cons' top (cons' first (cons' second (cons' last (const ([] : CNF Nat)))))

theorem split_poly : ComputableInPolyTime split encCNF encCNF :=
  flatMapWithInput (f := fun (_ : CNF Nat) p => block p) (zipIdx R)
    (block_poly.comp (snd encCNF J))

theorem reduce_poly : ComputableInPolyTime reduce encCNF E :=
  BlindTriples.encode_poly.comp split_poly

theorem reduce_common_fixed {f : CNF Nat} (valid : f.IsExactThreeDistinct) :
    refine (reduce f)=reduce f ∧ MixedClosure.byBinary (reduce f)=reduce f ∧
      MixedClosure.byAffine (reduce f)=reduce f :=
  ⟨separated_fixed (reduce_shape valid) (reduce_separated valid),BlindTriples.common_fixed (reduce_shape valid)⟩

theorem P_eq_NP_of_separated_solver (d : Tables → Bool)
    (native : ComputableInPolyTime d E B)
    (decides : ∀ g : Tables, (∀ c∈g, BlindTriples.IsOmission c) → Separated g → g≠[] →
      (d g=true ↔ g.Satisfiable Table.sem))
    {X : Type} (enc : X ↪ List Bool) : P enc=NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  let run (f : CNF Nat) := if f.isEmpty then true else if EUThreeSAT.syntaxCheck f then d (reduce f) else false
  have empty := listIsEmpty' R
  have core := EUThreeSAT.computableInPolyTime_syntaxCheck.ite (native.comp reduce_poly) (const false)
  have program : ComputableInPolyTime run encCNF B := empty.ite (const true) core
  refine ⟨run,program,fun f => ?_⟩
  symm
  change run f=true ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases f with
  | nil => simp [run,CNF.IsExactThreeDistinct,CNF.Satisfiable]
  | cons r rest =>
    by_cases form : EUThreeSAT.syntaxCheck (r::rest)=true
    · have valid := (EUThreeSAT.syntaxCheck_iff _).mp form
      have decision := (decides _ (reduce_shape valid) (reduce_separated valid)
        (reduce_nonempty (f := r::rest) (by simp))).trans (reduce_exact valid)
      simpa [run,form,valid] using decision
    · have bad : ¬CNF.IsExactThreeDistinct (r::rest) := fun ok =>
        form ((EUThreeSAT.syntaxCheck_iff _).mpr ok)
      simp [run,form,bad]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.Overlap
