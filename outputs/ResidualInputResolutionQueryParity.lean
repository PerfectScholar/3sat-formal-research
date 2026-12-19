import ResidualInputResolutionQueries
import ResidualBoundedInputResolutionDense

/-! A supplied set of target clauses can expose a split parity contradiction of any arity. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib Cslib.Logic.PL Cslib.Complexity Finset BitString SemanticSupport
open ParityCatalog (RowsInto)

theorem query_split_odd {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (edgeName : E ↪ Nat) (name : SplitRetag.SplitName ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) (odd : parityOn univ charge = true)
    {f pool : CNF Nat} (split : RowsInto (((CNF.tseitinFormula ends charge).relabel edgeName).to3CNF.relabel name) f)
    (offers : RowsInto ((CNF.tseitinFormula ends charge).relabel (name ∘ Sum.inl ∘ edgeName)) pool) :
    query f pool = some false := by
  let base := CNF.tseitinFormula ends charge
  let label : E ↪ Nat := ⟨name ∘ Sum.inl ∘ edgeName, name.injective.comp (Sum.inl_injective.comp edgeName.injective)⟩
  have fit : ∀ r ∈ base.relabel edgeName, r.length ≤ 3+Fintype.card E := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    rw [Clause.length_relabel]
    apply CNF.length_le_of_mem_tseitinFormula (fun v => (Finset.card_le_univ (Multigraph.incidence ends v)).trans ?_) hq
    omega
  have learnt := learn_split name (Fintype.card E) fit split
  have form : (base.relabel edgeName).relabel (name ∘ Sum.inl) = base.relabel label := by
    simp only [CNF.relabel,List.map_map,Function.comp_def,SplitRetag.relabel_comp,label]
    rfl
  rw [form] at learnt
  apply query_reject_of_covered offers
  · intro r hr
    obtain ⟨s,hs,perm⟩ := learnt r hr
    exact ⟨Fintype.card E,s,hs,fun _ hl => perm.mem_iff.mpr hl⟩
  · change ParityCatalog.attempt (base.relabel label) = some false
    simpa only [SplitDecode.attempt_roundtrip,odd,Bool.not_true] using
      SplitDecode.attempt_tseitin ends charge label connected

theorem autoQuery_dense_extension (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (odd : parityOn univ charge = true) :
    let g := RotationMap.expander (Fin n)
    let m := Fintype.card g.edges
    let ends := g.edgeEnds ∘ (Fintype.equivFin g.edges).symm
    let src := (CNF.tseitinFormula ends charge).to3CNF.relabel (DenseHub.finSplitLabel m)
    ∀ {raw : CNF Nat} {ρ : Nat ↪ Nat}, RowsInto ((DenseCore.complete src).relabel ρ) raw →
      (∀ r ∈ raw, r.length ≤ 3) → autoQuery 120 raw = some false := by
  intro g m ends src raw ρ placed width
  exact autoQuery_dominates width (attempt_dense_extension n two charge odd placed)

end CanonicalResidual.BoundedInputResolution
