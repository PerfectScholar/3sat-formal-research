import ResidualPhaseRelativeBorderPortChainBlindTriples

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity.CSP (encTable)

private abbrev V := encNat
private abbrev B := encBool
private abbrev W := encList B
private abbrev L := encPair V B
private abbrev R := encList L
private abbrev C := encConstraint encTable V

set_option maxHeartbeats 1000000

theorem tableOf_poly : ComputableInPolyTime tableOf R C := by
  let missing := map (bool_not.comp (snd V B))
  have test := bool_not.comp (beq (snd R W) (missing.comp (fst R W)))
  have filtered := filterWithInput (test := fun (r : Clause Nat) w =>
    w != r.map (fun l => !l.2)) (const (encIn := R) (encOut := encList W) (bitWords 3)) test
  have fields := (const (encIn := R) (encOut := V) 3).prod filtered
  have rel : ComputableInPolyTime (fun r => (tableOf r).rel) R encTable := fields.of_enc_eq (fun _ => rfl)
  exact encConstraint_mk_polyTime rel (map (fst V B))

theorem encode_poly : ComputableInPolyTime encode encCNF encodeTables := map tableOf_poly

theorem P_eq_NP_of_blind_solver (d : Tables → Bool)
    (native : ComputableInPolyTime d encodeTables encBool)
    (decides : ∀ g : Tables, (∀ c∈g, IsOmission c) → g≠[] → (d g=true ↔ g.Satisfiable Table.sem))
    {X : Type} (enc : X ↪ List Bool) : P enc=NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  let run (f : CNF Nat) := if f.isEmpty then true else if EUThreeSAT.syntaxCheck f then d (encode f) else false
  have isEmpty := listIsEmpty' R
  have core := EUThreeSAT.computableInPolyTime_syntaxCheck.ite (native.comp encode_poly) (const false)
  have program : ComputableInPolyTime run encCNF encBool := isEmpty.ite (const true) core
  refine ⟨run,program,fun f => ?_⟩
  symm
  change run f=true ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases f with
  | nil => simp [run,CNF.IsExactThreeDistinct,CNF.Satisfiable]
  | cons r rest =>
    have nonempty : encode (r::rest)≠[] := by simp [encode]
    by_cases form : EUThreeSAT.syntaxCheck (r::rest)=true
    · have valid := (EUThreeSAT.syntaxCheck_iff _).mp form
      have shape (c : Constraint Table Nat) (used : c∈encode (r::rest)) : IsOmission c := by
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
        exact table_shape (valid s hs)
      simpa [run,form,valid,CSP.Satisfiable,CNF.Satisfiable,encode_exact valid] using
        decides _ shape nonempty
    · have bad : ¬ CNF.IsExactThreeDistinct (r::rest) := fun ok =>
        form ((EUThreeSAT.syntaxCheck_iff _).mpr ok)
      simp [run,form,bad]

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.BlindTriples
