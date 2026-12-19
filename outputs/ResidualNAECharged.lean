import ResidualScopeComponents
import ResidualChargedSplitBarrier
import ResidualNAESeparatorPhases

/-! Each singleton phase has the entire reduced incidence graph for paired clauses. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL
open BatchSeparators (childMenu residual)

def signedRow (e : Finset Nat) (b : Bool) : Row := e.image fun v => (v,b)

theorem mem_signedRow {e : Finset Nat} {v : Nat} {b s : Bool} :
    (v,s) ∈ signedRow e b ↔ v ∈ e ∧ s = b := by
  simp [signedRow,Finset.mem_image,Prod.mk.injEq,eq_comm]

theorem names_signedRow (e : Finset Nat) (b : Bool) : Obligation.names (signedRow e b) = e := by
  simp [Obligation.names,signedRow,Finset.image_image,Function.comp_def]

theorem card_signedRow (e : Finset Nat) (b : Bool) : (signedRow e b).card = e.card :=
  Finset.card_image_of_injective _ (fun _ _ same => congrArg Prod.fst same)

private theorem signedRow_eq (e : Finset Nat) (b : Bool) : (row e b).toFinset = signedRow e b := by
  ext l
  rcases l with ⟨v,s⟩
  rw [List.mem_toFinset,mem_row,mem_signedRow]

def signedKey (edges : Hypergraph) : Key := edges.biUnion fun e => {signedRow e false,signedRow e true}

theorem mem_signedKey {edges : Hypergraph} {r : Row} :
    r ∈ signedKey edges ↔ ∃ e ∈ edges, ∃ b : Bool, r = signedRow e b := by
  simp only [signedKey,Finset.mem_biUnion,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨e,he,same | same⟩
    · exact ⟨e,he,false,same⟩
    · exact ⟨e,he,true,same⟩
  · rintro ⟨e,he,b,rfl⟩
    cases b
    · exact ⟨e,he,Or.inl rfl⟩
    · exact ⟨e,he,Or.inr rfl⟩

theorem colourKey_eq_signedKey (edges : Hypergraph) : colourKey edges = signedKey edges := by
  ext r
  rw [mem_signedKey]
  constructor
  · intro present
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp present).1
    obtain ⟨e,he,b,rfl⟩ := mem_encode.mp (List.mem_toFinset.mp hc)
    exact ⟨e,he,b,signedRow_eq e b⟩
  · rintro ⟨e,he,b,rfl⟩
    exact signedRow_eq e b ▸ member_colourKey he b

theorem signedRow_erase (e : Finset Nat) (v : Nat) (b : Bool) :
    (signedRow e b).filter (fun l => l.1 ≠ v) = signedRow (e.erase v) b := by
  ext l
  rcases l with ⟨w,s⟩
  simp only [Finset.mem_filter,mem_signedRow,Finset.mem_erase]
  tauto

def fixed (edges : Hypergraph) (v : Nat) (b : Bool) : Key := restrict (signedKey edges) v b

theorem mem_fixed {edges : Hypergraph} {v : Nat} {b : Bool} {r : Row} :
    r ∈ fixed edges v b ↔ ∃ e ∈ edges, ∃ s : Bool, (v ∉ e ∨ s = !b) ∧ r = signedRow (e.erase v) s := by
  have survives (e : Finset Nat) (s : Bool) : (v,b) ∉ signedRow e s ↔ v ∉ e ∨ s = !b := by
    cases b <;> cases s <;> simp [mem_signedRow]
  rw [fixed,mem_restrict]
  constructor
  · rintro ⟨c,hc,allowed,same⟩
    obtain ⟨e,he,s,rfl⟩ := mem_signedKey.mp hc
    rw [signedRow_erase] at same
    exact ⟨e,he,s,(survives e s).mp allowed,same.symm⟩
  · rintro ⟨e,he,s,allowed,rfl⟩
    exact ⟨signedRow e s,mem_signedKey.mpr ⟨e,he,s,rfl⟩,(survives e s).mpr allowed,signedRow_erase e v s⟩

theorem fixed_scopes (edges : Hypergraph) (v : Nat) (b : Bool) :
    scopes (fixed edges v b) = edges.image (fun e => e.erase v) := by
  ext s
  constructor
  · intro listed
    obtain ⟨r,used,rfl⟩ := Finset.mem_image.mp listed
    obtain ⟨e,he,phase,_,rfl⟩ := mem_fixed.mp used
    exact Finset.mem_image.mpr ⟨e,he,(names_signedRow _ _).symm⟩
  · intro listed
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp listed
    exact Finset.mem_image.mpr ⟨_,mem_fixed.mpr ⟨e,he,!b,Or.inr rfl,rfl⟩,names_signedRow _ _⟩

theorem shadow_scopes_single (edges : Hypergraph) (v : Nat) :
    scopes (BatchSeparators.shadow (signedKey edges) {v}) = edges.image (fun e => e.erase v) := by
  ext s
  simp only [scopes,BatchSeparators.shadow,Finset.image_image,Finset.mem_image,Function.comp_apply,
    Finset.mem_singleton]
  constructor
  · rintro ⟨r,used,rfl⟩
    obtain ⟨e,he,b,rfl⟩ := mem_signedKey.mp used
    exact ⟨e,he,by rw [signedRow_erase,names_signedRow]⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨signedRow e true,mem_signedKey.mpr ⟨e,he,true,rfl⟩,by rw [signedRow_erase,names_signedRow]⟩

theorem fixed_vars (edges : Hypergraph) (v : Nat) (b : Bool) :
    vars (fixed edges v b) = (vars (signedKey edges)).erase v := by
  have same := (fixed_scopes edges v b).trans (shadow_scopes_single edges v).symm
  calc
    _ = vars (BatchSeparators.shadow (signedKey edges) {v}) := by
      rw [vars_of_scopes (fixed edges v b),vars_of_scopes (BatchSeparators.shadow (signedKey edges) {v}),same]
    _ = _ := by rw [BatchSeparators.vars_shadow,Finset.sdiff_singleton_eq_erase]

theorem fixed_blocks (edges : Hypergraph) (v : Nat) (b : Bool) :
    Components.blocks (fixed edges v b) = cutBlocks edges {v} := by
  unfold cutBlocks
  rw [colourKey_eq_signedKey]
  exact blocks_eq_of_scopes_eq ((fixed_scopes edges v b).trans (shadow_scopes_single edges v).symm)

theorem fixed_at_least_two {edges : Hypergraph} (size : ThreeUniform edges) {v : Nat} {b : Bool}
    {r : Row} (used : r ∈ fixed edges v b) : 2 ≤ r.card := by
  obtain ⟨e,he,s,_,rfl⟩ := mem_fixed.mp used
  rw [card_signedRow]
  by_cases hit : v ∈ e
  · rw [Finset.card_erase_of_mem hit,size e he]
  · rw [Finset.erase_eq_of_notMem hit,size e he]
    decide

theorem fixed_binary_sign {edges : Hypergraph} (size : ThreeUniform edges) {v : Nat} {b : Bool}
    {r : Row} (used : r ∈ fixed edges v b) (two : r.card = 2) {l : Literal Nat} (lit : l ∈ r) :
    l.2 = !b := by
  obtain ⟨e,he,s,away | chosen,rfl⟩ := mem_fixed.mp used
  · rw [card_signedRow,Finset.erase_eq_of_notMem away,size e he] at two
    contradiction
  · rcases l with ⟨w,p⟩
    exact (mem_signedRow.mp lit).2.trans chosen

theorem fixed_distinct {edges : Hypergraph} (size : ThreeUniform edges) {v : Nat}
    (active : v ∈ vars (signedKey edges)) : fixed edges v false ≠ fixed edges v true := by
  intro same
  rw [← colourKey_eq_signedKey,vars_colourKey] at active
  obtain ⟨e,he,pivot⟩ := Finset.mem_biUnion.mp active
  change v ∈ e at pivot
  let r := signedRow (e.erase v) true
  have two : r.card = 2 := by rw [card_signedRow,Finset.card_erase_of_mem pivot,size e he]
  have listed : r ∈ fixed edges v false := mem_fixed.mpr ⟨e,he,true,Or.inr rfl,rfl⟩
  have live : (e.erase v).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem pivot,size e he]; decide)
  obtain ⟨w,hw⟩ := live
  have impossible := fixed_binary_sign size (same ▸ listed) two (l := (w,true)) (mem_signedRow.mpr ⟨hw,rfl⟩)
  contradiction

theorem fixed_in_menu {edges : Hypergraph} (size : ThreeUniform edges) {v : Nat} (b : Bool)
    (connected : cutBlocks edges {v} = {(vars (signedKey edges)).erase v}) :
    fixed edges v b ∈ childMenu (signedKey edges) {v} := by
  let bits : Finset Nat := if b then {v} else ∅
  have equal : residual (signedKey edges) {v} bits = fixed edges v b :=
    BatchSeparators.residual_single _ _ _
  have legal : bits ∈ BatchSeparators.legalBoundaryPhases (signedKey edges) {v} := by
    apply BatchSeparators.mem_legalBoundaryPhases.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · cases b <;> simp [bits]
    · rw [equal]
      intro bad
      have tooSmall := fixed_at_least_two size bad
      simp at tooSmall
  have full : vars (fixed edges v b) ∈ Components.blocks (fixed edges v b) := by
    rw [fixed_vars,fixed_blocks,connected]
    exact Finset.mem_singleton_self _
  exact equal ▸ mem_menu_of_single_block legal (equal.symm ▸ full)

theorem charged_singleton_refuses {edges : Hypergraph} (size : ThreeUniform edges)
    {v degree : Nat} (active : v ∈ vars (signedKey edges))
    (connected : cutBlocks edges {v} = {(vars (signedKey edges)).erase v})
    (large : 2*degree < (vars (signedKey edges)).card-1) :
    ¬ ChargedSplits.Affordable (ChargedSplits.powerWeight degree) (fun _ => 1) (signedKey edges) {v} := by
  have part (b : Bool) : (vars (fixed edges v b)).card = (vars (signedKey edges)).card-1 := by
    rw [fixed_vars,Finset.card_erase_of_mem active]
  have root : (vars (signedKey edges)).card = ((vars (signedKey edges)).card-1)+1 := by
    have positive := Finset.card_pos.mpr ⟨v,active⟩
    omega
  exact ChargedSplits.oversized_children root (part false) (part true)
    (fixed_in_menu size false connected) (fixed_in_menu size true connected) (fixed_distinct size active) large

theorem choose_one_refuses_minimal {edges : Hypergraph} (size : ThreeUniform edges)
    (bad : ¬ ∃ a, Coloring edges a) (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    {degree : Nat} (large : 2*degree < (vars (signedKey edges)).card-1) :
    ChargedSplits.choose (ChargedSplits.powerWeight degree) (fun _ => 1) (signedKey edges) 1 = none := by
  apply List.find?_eq_none.mpr
  intro D used
  obtain ⟨sub,pos,limit⟩ := BatchSeparators.candidate_spec.mp used
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (show D.card = 1 by omega)
  have active := sub (Finset.mem_singleton_self v)
  have connected := singleton_cut_blocks size bad minimal v
  rw [colourKey_eq_signedKey,Finset.sdiff_singleton_eq_erase] at connected
  simp [charged_singleton_refuses size active connected large]

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.fixed_scopes
#print axioms CanonicalResidual.NAE.fixed_distinct
#print axioms CanonicalResidual.NAE.choose_one_refuses_minimal
