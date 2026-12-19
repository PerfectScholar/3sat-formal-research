import ResidualScopeBinaryDefinability

/-! The hardness map uses explicit binary names and a polynomial-size scope. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev C := encCNF
private abbrev K := encList N

abbrev encQuery := encPair C K

theorem padded_poly : ComputableInPolyTime padded C C := by
  have move : ComputableInPolyTime shift N N := binary_add' id' (const 3)
  exact listAppend' (const (encOut := C) switches) (CNF.computableInPolyTime_relabel move)

theorem ports_poly : ComputableInPolyTime ports C K := by
  have name : ComputableInPolyTime Layered.visible N N :=
    binary_add' (binary_mul' (const 2) (id' (encIn := N))) (const 3)
  have names := (map name).comp (CNF.computableInPolyTime_distinctVars N)
  exact cons' (const Layered.gate) names

theorem query_poly : ComputableInPolyTime query C encQuery :=
  (Layered.encode_poly.prod ports_poly).comp padded_poly

def Language : Set Query := {q | Shape q ∧ Representable q}

theorem query_shape (f : CNF Nat) : Shape (query f) := port_shape (padded f)

theorem query_sat (f : CNF Nat) : (query f).1.Satisfiable := Layered.encode_sat (padded f)

theorem reduce_unsat : PolyTimeReducible encCNF encQuery UNSAT Language := by
  refine ⟨query,query_poly,fun f => ?_⟩
  change ¬f.Satisfiable ↔ Shape (query f) ∧ Representable (query f)
  exact ⟨fun no => ⟨query_shape f,(query_representable_iff f).mpr no⟩,
    fun found => (query_representable_iff f).mp found.2⟩

theorem language_coNPHard : coNPHard encQuery Language := CookLevin.UNSAT_coNPComplete.2.trans reduce_unsat

theorem P_eq_NP_if_projection_recognizer (ask : Query → Bool)
    (native : ComputableInPolyTime ask encQuery encBool)
    (correct : ∀ q, Shape q → q.1.Satisfiable → (ask q = true ↔ Representable q))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have hw : SAT ∈ P encCNF := by
    refine mem_P.mpr ⟨fun f => !ask (query f),bool_not.comp (native.comp query_poly),?_⟩
    intro f
    have found := (correct (query f) (query_shape f) (query_sat f)).trans (query_representable_iff f)
    classical
    change f.Satisfiable ↔ (!ask (query f)) = true
    simpa [Bool.not_eq_true',← Bool.not_eq_true] using not_congr found.symm
  exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hw enc

end CanonicalResidual.PinSummary.ExteriorScope.BinaryDefinability
