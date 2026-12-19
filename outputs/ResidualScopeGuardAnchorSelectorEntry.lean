import ResidualScopeGuardAnchorSelector
import ResidualScopeGuardAnchorChoiceNative

/-! The selector formula decides the existence of a covering chain. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector

open Cslib.Logic.PL
open GuardAnchorPolarity (Input Orientable signed orient)

def obligations (f : CNF Nat) : List (List Nat) := (GuardFactor.rest f).map (List.map Prod.fst)

def compile (f : CNF Nat) : CNF Nat :=
  query (bans (prepare (GuardFactor.frame f,f.distinctVars))) (obligations f)

theorem table_length (p : Input) : (table p).length = p.2.length ^ 2 := by
  simp [table,List.length_flatMap,pow_two]

theorem triples_length (ns : List Nat) : (triples ns).length = ns.length ^ 3 := by
  have each (u : Nat) : (ns.flatMap (fun v => ns.map fun w => (u,v,w))).length = ns.length ^ 2 := by
    simp [List.length_flatMap,pow_two]
  simp [triples,List.length_flatMap,each,pow_succ,Nat.mul_comm]

theorem bans_bound (p : Input) : (bans (prepare p)).length ≤ (free p).length ^ 2 + (free p).length ^ 3 := by
  simp only [bans,prepare,List.length_append,List.length_map]
  exact Nat.add_le_add ((List.length_filter_le ..).trans_eq (table_length _))
    ((List.length_filter_le ..).trans_eq (triples_length _))

theorem bans_width (s : Prepared) : ∀ r ∈ bans s, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with pair | triangle
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp pair
    simp [pairClause]
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp triangle
    simp [tripleClause]

private theorem frame_short (f : CNF Nat) : ∀ r ∈ GuardFactor.frame f, r.length ≤ 2 :=
  fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2

theorem compile_exact (f : CNF Nat) (choose : Nat → Bool) : (compile f).eval choose = true ↔
    Orientable (GuardFactor.frame f,selected f.distinctVars choose) ∧
      ∀ r ∈ f, 2 < r.length → ∃ l ∈ r, choose l.1 = true := by
  rw [compile,query_exact (frame_short f)]
  have rest (r : Clause Nat) : r ∈ GuardFactor.rest f ↔ r ∈ f ∧ 2 < r.length := by
    simp [GuardFactor.rest,GuardFactor.short]
  exact and_congr_right fun _ => by
    constructor
    · intro h r hr wide
      have member : r.map Prod.fst ∈ obligations f := List.mem_map_of_mem ((rest r).mpr ⟨hr,wide⟩)
      obtain ⟨v,hv,pick⟩ := h _ member
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
      exact ⟨l,hl,pick⟩
    · intro h names alive
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp alive
      obtain ⟨l,hl,pick⟩ := h r ((rest r).mp hr).1 ((rest r).mp hr).2
      exact ⟨l.1,List.mem_map_of_mem hl,pick⟩

private theorem chain_of_choice {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {choose : Nat → Bool} (pass : (compile f).eval choose = true) :
    ∃ chain, GuardAnchorChain.admits (f,chain) = true := by
  let p : Input := (GuardFactor.frame f,selected f.distinctVars choose)
  let chain := GuardAnchorOrder.order (p.1,orient p)
  have info := (compile_exact f choose).mp pass
  have order := GuardAnchorOrder.ordered_of_total (p := (p.1,orient p)) (frame_short f)
    ((GuardAnchorPolarity.orient_exact (p := p) (frame_short f)).mpr info.1)
  have names : (chain.map Prod.fst).Perm p.2 :=
    ((GuardAnchorOrder.order_perm (p.1,orient p)).map _).trans (List.Perm.of_eq (GuardAnchorPolarity.signed_names ..))
  refine ⟨chain,(GuardAnchorChain.admits_exact _).mpr ⟨?_,(GuardAnchorOrder.chain_exact _ _).mpr order⟩⟩
  intro r hr
  by_cases short : r.length ≤ 2
  · exact Or.inl short
  · obtain ⟨l,live,chosen⟩ := info.2 r hr (Nat.lt_of_not_ge short)
    have slot := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,live⟩)
    exact Or.inr ⟨width r hr,l,live,names.mem_iff.mpr (List.mem_filter.mpr ⟨slot,chosen⟩)⟩

theorem language_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    (compile f).Satisfiable ↔ f ∈ GuardAnchorChoice.Language := by
  constructor
  · rintro ⟨a,pass⟩
    exact chain_of_choice width pass
  · rintro ⟨chain,admitted⟩
    let choose (v : Nat) := (chain.map Prod.fst).contains v
    let sign (v : Nat) := chain.contains (v,true)
    have check := (GuardAnchorChain.admits_exact _).mp admitted
    have all := (GuardAnchorOrder.chain_exact _ _).mp check.2
    have hit {v : Nat} (vOn : v ∈ selected f.distinctVars choose) : (v,sign v) ∈ chain := by
      have name : v ∈ chain.map Prod.fst := List.contains_iff_mem.mp (List.mem_filter.mp vOn).2
      cases h : sign v with
      | true => exact List.contains_iff_mem.mp h
      | false =>
        obtain ⟨⟨w,b⟩,seen,eq⟩ := List.mem_map.mp name
        change w = v at eq
        subst w
        cases b
        · exact seen
        · have bad : sign v = true := List.contains_iff_mem.mpr seen
          simp [h] at bad
    refine ⟨choose,(compile_exact f choose).mpr ⟨⟨sign,?_⟩,?_⟩⟩
    · intro u hu v hv
      change u ∈ (selected f.distinctVars choose).map (fun n => (n,sign n)) at hu
      change v ∈ (selected f.distinctVars choose).map (fun n => (n,sign n)) at hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact GuardAnchorOrder.comparable_of_mem all (hit ha) (hit hb)
    · intro c hc wide
      obtain ⟨_,l,live,here⟩ := (check.1 c hc).resolve_left (Nat.not_le_of_lt wide)
      exact ⟨l,live,List.contains_iff_mem.mpr here⟩

theorem compile_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : ∀ r ∈ compile f, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with exclusions | cover
  · exact bans_width _ r exclusions
  · obtain ⟨picked,live,rfl⟩ := List.mem_map.mp cover
    obtain ⟨source,used,rfl⟩ := List.mem_map.mp live
    simpa [require] using width source (List.mem_filter.mp used).1

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector
