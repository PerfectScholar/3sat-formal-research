import ResidualPhaseRelativeBorderPortChainBlindTriples
import ResidualPhaseRelativeBorderPortChainScopeConjunction

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ScopeConjunction

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity

private def zeroWord : List Bool := [false,false,false]
private def changedWord : List Bool := [false,false,true]

def opposing : Tables := (bitWords 3).map (BlindTriples.omitWord [0,1,2])
def compatible : Tables := (changedWord::(bitWords 3).tail).map (BlindTriples.omitWord [0,1,2])

private theorem from_words {ws : List (List Bool)} (len : ∀ w∈ws, w.length=3) :
    ∀ c∈ws.map (BlindTriples.omitWord [0,1,2]), BlindTriples.IsOmission c := by
  intro c hc
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact ⟨_,w,rfl,by decide,len w hw,rfl⟩

theorem closure_declines_both : MixedClosure.inspect (MixedClosure.close opposing)=none ∧
    MixedClosure.inspect (MixedClosure.close compatible)=none :=
  ⟨BlindTriples.screens_decline (from_words (by decide)) (by decide),
    BlindTriples.screens_decline (from_words (by decide)) (by decide)⟩

theorem opposing_unsatisfiable : ¬ opposing.Satisfiable Table.sem := by
  rintro ⟨a,model⟩
  let w := [a 0,a 1,a 2]
  have used : w∈bitWords 3 := (mem_bitWords ..).mpr rfl
  have marked := List.all_eq_true.mp model _ (List.mem_map_of_mem (f := BlindTriples.omitWord [0,1,2]) used)
  have present := (Table.sem_eq_true.mp marked).2
  have denied := (List.mem_filter.mp present).2
  change (w != w)=true at denied
  simp at denied

theorem compatible_satisfiable : compatible.Satisfiable Table.sem :=
  ⟨fun _ => false,by decide⟩

private def blank : Constraint Table Nat := ⟨⟨3,[]⟩,[0,1,2]⟩
private def singleton : Constraint Table Nat := ⟨⟨3,[zeroWord]⟩,[0,1,2]⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem opposing_refined : refineTables opposing=List.replicate 8 blank := by decide

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem compatible_refined : refineTables compatible=List.replicate 8 singleton := by decide

private theorem singleton_rows_survive {g f : Tables} {a : Nat → Bool}
    (sub : MixedClosure.Below g f) (model : g.eval Table.sem a=true)
    (width : ∀ c∈f, c.rel.rows.length≤1) : g=f := by
  apply MixedClosure.eq_of_same_volume sub
  induction sub with
  | nil => rfl
  | @cons c d gt ft h rest ih =>
    have row := (Table.sem_eq_true.mp (List.all_eq_true.mp model c List.mem_cons_self)).2
    have positive : 0<c.rel.rows.length := List.length_pos_iff.mpr (List.ne_nil_of_mem row)
    have grows := h.rows.length_le
    have cap := width d List.mem_cons_self
    have head : c.rel.rows.length=d.rel.rows.length := by omega
    have tail := ih (List.all_eq_true.mpr fun t ht =>
      List.all_eq_true.mp model t (List.mem_cons_of_mem _ ht))
      (fun t ht => width t (List.mem_cons_of_mem _ ht))
    change c.rel.rows.length+MixedClosure.volume gt=d.rel.rows.length+MixedClosure.volume ft
    rw [head,tail]

theorem opposing_decided : decideTables opposing=some false := by
  unfold decideTables prepared
  rw [opposing_refined]
  let f := List.replicate 8 blank
  have zero : MixedClosure.volume f=0 := by decide
  have below := MixedClosure.close_below f
  have fixed : MixedClosure.close f=f := MixedClosure.eq_of_same_volume below
    (Nat.le_antisymm (MixedClosure.volume_le below) (zero ▸ Nat.zero_le _))
  change MixedClosure.inspect (MixedClosure.close f)=some false
  rw [fixed]
  have empty : hasEmpty f=true := by decide
  simp [MixedClosure.inspect,BinaryExact.direct,empty]

theorem compatible_decided : decideTables compatible=some true := by
  unfold decideTables prepared
  rw [compatible_refined]
  let f : Tables := List.replicate 8 singleton
  have sat : f.eval Table.sem (fun _ => false)=true := by decide
  have valid : ∀ c∈f, c.rel.wellFormed=true := by decide
  have fixed : MixedClosure.close f=f := singleton_rows_survive (MixedClosure.close_below f)
    ((MixedClosure.close_exact valid _).mpr sat) (by decide)
  change MixedClosure.inspect (MixedClosure.close f)=some true
  rw [fixed]
  have ready : BinaryExact.ready f=true := by decide
  have empty : hasEmpty f=false := by decide
  have live := (TwoSAT.solve_eq_true_iff _).mpr ⟨ProjectedPins.shadow_binary f,_,ProjectedPins.shadow_sound sat⟩
  simp [MixedClosure.inspect,BinaryExact.direct,ready,empty,live]

theorem reordered_scope_checked :
    check (BlindTriples.omitWord [0,1,2] zeroWord) [false,true,true]
      (⟨⟨3,[[true,true,false]]⟩,[2,1,0]⟩ : Constraint Table Nat)=true ∧
    check (BlindTriples.omitWord [0,1,2] zeroWord) [false,true,true]
      (⟨⟨3,[[false,true,true]]⟩,[2,1,0]⟩ : Constraint Table Nat)=false := by decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ScopeConjunction
