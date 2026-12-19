import ResidualPortedLinearOnePort

namespace CanonicalResidual.PortedLinearPadding.OnePort

open Cslib.Logic.PL Finset TwoTerminal SemanticSupport DistinctSupports

private noncomputable def privateNames (g : Block) (root : Nat) : Names :=
  (g.vertices.erase 0).toList.map (address g.stride root)

private theorem mem_private {g : Block} {root v : Nat} :
    v ∈ privateNames g root ↔ ∃ k ∈ g.rows.vars, k ≠ 0 ∧ address g.stride root k = v := by
  simp only [privateNames,List.mem_map,Finset.mem_toList,Finset.mem_erase,g.mem_vertices]
  exact exists_congr fun _ => by tauto

private theorem count (g : Block) (root : Nat) :
    (privateNames g root).length = capacity g := by
  simp [privateNames,capacity,Finset.card_erase_of_mem ((g.mem_vertices _).mpr g.shape.root)]

private theorem off_root (g : Block) (v : Nat) : address g.stride v 0 ∉ privateNames g v := by
  rintro h
  obtain ⟨k,_,off,same⟩ := mem_private.mp h
  exact off (Nat.add_left_cancel same)

private theorem owner (g : Block) {f : CNF Nat} {root : Nat} {r : Clause Nat}
    (h : r ∈ localRows (image g f) (privateNames g root)) :
    ∃ q ∈ g.rows, r = q.relabel (address g.stride root) := by
  obtain ⟨listed,⟨v,b⟩,hl,used⟩ := mem_local.mp h
  obtain ⟨k,hk,apart,rfl⟩ := mem_private.mp used
  exact private_owner g.shape hk apart listed hl

private theorem closed (g : Block) (f : CNF Nat) (root : Nat) :
    Closed (image g f) (address g.stride root 0,address g.stride root 0) (privateNames g root) := by
  intro r hr l hl
  obtain ⟨q,hq,rfl⟩ := owner g hr
  obtain ⟨⟨v,b⟩,hqLit,rfl⟩ := List.mem_map.mp hl
  by_cases zero : v = 0
  · exact Or.inr (Or.inl (by simp [zero]))
  · exact Or.inl (mem_private.mpr ⟨v,CNF.mem_vars.mpr ⟨q,hq,b,hqLit⟩,zero,rfl⟩)

private theorem neutral (g : Block) (f : CNF Nat) (root : Nat) :
    NeutralFlood.Neutral (image g f) (privateNames g root) := by
  classical
  intro a
  let w (x : Nat) := if x ∈ privateNames g root then
    g.model (a (address g.stride root 0)) (x % g.stride) else a x
  refine ⟨w,fun v hv => by simp [w,hv],(CNF.eval_eq_true_iff ..).mpr ?_⟩
  have agree (k : Nat) (hk : k ∈ g.rows.vars) :
      (w ∘ address g.stride root) k = g.model (a (address g.stride root 0)) k := by
    by_cases zero : k = 0
    · subst k
      simp [w,off_root,g.root_phase]
    · have selected : address g.stride root k ∈ privateNames g root := mem_private.mpr ⟨k,hk,zero,rfl⟩
      have rem := (decode g.shape.positive root (g.shape.range k hk)).2
      simp [w,selected,rem]
  have holds : g.rows.eval (w ∘ address g.stride root) = true :=
    (CNF.eval_congr agree).trans (g.phase_model _)
  intro r hr
  obtain ⟨q,hq,rfl⟩ := owner g hr
  rw [Clause.eval_relabel]
  exact (CNF.eval_eq_true_iff ..).mp holds q hq

theorem private_removed_at_capacity (g : Block) {f : CNF Nat} {root k : Nat}
    (hv : root ∈ f.distinctVars) (hk : k ∈ g.rows.vars) (nonzero : k ≠ 0) :
    address g.stride root k ∈ NeutralFlood.removed (capacity g) (image g f) := by
  have seed : address g.stride root k ∈ privateNames g root := mem_private.mpr ⟨k,hk,nonzero,rfl⟩
  have active : privateNames g root ⊆ (image g f).distinctVars := by
    intro v hv'
    obtain ⟨j,hj,_,rfl⟩ := mem_private.mp hv'
    exact CNF.mem_distinctVars.mpr (block_var hv hj)
  have port : address g.stride root 0 ∈ (image g f).distinctVars :=
    CNF.mem_distinctVars.mpr (block_var hv g.shape.root)
  exact NeutralFlood.removed_contains port active
    ⟨List.ne_nil_of_mem seed,off_root g root,(count g root).le,closed g f root⟩ (neutral g f root) seed

private theorem has_private (g : Block) {r : Clause Nat} (hr : r ∈ g.rows) :
    ∃ l ∈ r, l.1 ≠ 0 := by
  classical
  by_contra! only
  have sub : support r ⊆ {0} := by
    intro v hv
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hv
    exact Finset.mem_singleton.mpr (only l hl)
  have size := Finset.card_le_card sub
  rw [(g.shape.linear.1 r hr).2,Finset.card_singleton] at size
  omega

theorem restrict_source_at_capacity (g : Block) (f : CNF Nat) :
    NeutralFlood.prepare (capacity g) (image g f) =
      outsideRows (f.relabel (home g.stride)) (NeutralFlood.removed (capacity g) (image g f)) := by
  let deleted := NeutralFlood.removed (capacity g) (image g f)
  have gone : outsideRows (f.distinctVars.flatMap (block g.stride g.rows)) deleted = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨used,off⟩ := mem_outside.mp hr
    obtain ⟨v,hv,hblock⟩ := List.mem_flatMap.mp used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hblock
    obtain ⟨l,hl,nonzero⟩ := has_private g hq
    have live : l.1 ∈ g.rows.vars := CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa only [Prod.eta] using hl⟩
    exact off (address g.stride v l.1,l.2) (List.mem_map_of_mem (f := Prod.map _ id) hl)
      (private_removed_at_capacity g hv live nonzero)
  change outsideRows (f.relabel (home g.stride) ++ f.distinctVars.flatMap (block g.stride g.rows)) deleted = _
  simp only [outsideRows,List.filter_append] at gone ⊢
  rw [gone,List.append_nil]

end CanonicalResidual.PortedLinearPadding.OnePort
