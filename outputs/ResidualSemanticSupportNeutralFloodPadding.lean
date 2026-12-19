import ResidualSemanticSupportNeutralFloodNative

/-! Retraction of the signed-cycle attachments, with no assumptions about observed names or row order. -/
namespace CanonicalResidual.SemanticSupport.NeutralFlood

open Cslib.Logic.PL DistinctSupports
open ContextualBinaryPivot.Padding (address address_inj block center attach template)
open TwoTerminal (Names localRows mem_local mem_outside)

private def privateNames (name : Nat → Nat) (v : Nat) : Names :=
  ((List.finRange 7).filter (fun i => i != 0)).map (fun i => name (address v i))

private theorem mem_private {name : Nat → Nat} {v x : Nat} :
    x ∈ privateNames name v ↔ ∃ i : Fin 7, i ≠ 0 ∧ name (address v i) = x := by
  simp [privateNames]

private theorem port_off {name : Nat → Nat} (inj : Function.Injective name) (v : Nat) :
    name (center v) ∉ privateNames name v := by
  rintro h
  obtain ⟨i,ne,eq⟩ := mem_private.mp h
  exact ne (address_inj (inj eq)).2

private theorem template_names : ∀ i : Fin 7, i ∈ template.vars := by decide +kernel

private theorem template_has_private (r : Clause (Fin 7)) (seen : r ∈ template) :
    ∃ l ∈ r, l.1 ≠ 0 := by
  have yes : (template.all (fun r => r.any (fun l => l.1 != 0))) = true := by decide +kernel
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp yes r seen)
  exact ⟨l,hl,by simpa using hit⟩

private theorem block_name_active {f g : CNF Nat} {name : Nat → Nat} {v : Nat}
    (out : ParityCatalog.RowsInto ((attach f).relabel name) g) (hv : v ∈ f.distinctVars) (i : Fin 7) :
    name (address v i) ∈ g.distinctVars := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp (template_names i)
  have used : r.relabel (address v) ∈ attach f :=
    ContextualBinaryPivot.Padding.attached_block hv (List.mem_map_of_mem hr)
  obtain ⟨s,hs,perm⟩ := out _ (List.mem_map_of_mem (f := Clause.relabel name) used)
  apply CNF.mem_distinctVars.mpr
  exact CNF.mem_vars.mpr ⟨s,hs,b,perm.mem_iff.mp (List.mem_map_of_mem
    (f := fun l => (name l.1,l.2)) (List.mem_map_of_mem (f := fun l => (address v l.1,l.2)) lit))⟩

private theorem local_owner {f g : CNF Nat} {name : Nat → Nat}
    (inn : ParityCatalog.RowsInto g ((attach f).relabel name)) (inj : Function.Injective name)
    {v : Nat} {r : Clause Nat} (seen : r ∈ localRows g (privateNames name v)) :
    ∃ s ∈ (block v).relabel name, r.Perm s := by
  obtain ⟨hr,l,hl,privateHit⟩ := mem_local.mp seen
  obtain ⟨s,hs,perm⟩ := inn _ hr
  obtain ⟨orig,used,rfl⟩ := List.mem_map.mp hs
  obtain ⟨⟨w,b⟩,hw,same⟩ := List.mem_map.mp (perm.mem_iff.mp hl)
  have found : name w ∈ privateNames name v := by
    change (name w,b) = l at same
    simpa only [← same] using privateHit
  obtain ⟨i,ne,atName⟩ := mem_private.mp found
  have spot : w ∈ support orig := support_mem.mpr ⟨(w,b),hw,rfl⟩
  rcases ContextualBinaryPivot.Padding.row_cases used with source | ⟨owner,_,pad⟩
  · obtain ⟨u,_,eq⟩ := ContextualBinaryPivot.Padding.core_origin source spot
    have zero : i = 0 := (address_inj ((inj atName).trans eq)).2
    exact (ne zero).elim
  · obtain ⟨j,eq⟩ := ContextualBinaryPivot.Padding.block_origin pad spot
    have same := (address_inj ((inj atName).trans eq)).1
    subst owner
    exact ⟨_,List.mem_map_of_mem pad,perm⟩

private theorem renamed_block_lit {name : Nat → Nat} {v : Nat} {r : Clause Nat}
    (used : r ∈ (block v).relabel name) {l : Literal Nat} (hl : l ∈ r) :
    ∃ i : Fin 7, l.1 = name (address v i) := by
  obtain ⟨orig,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,eq⟩ := ContextualBinaryPivot.Padding.block_origin hr (support_mem.mpr ⟨x,hx,rfl⟩)
  exact ⟨i,congrArg name eq⟩

private theorem local_closed {f g : CNF Nat} {name : Nat → Nat}
    (inn : ParityCatalog.RowsInto g ((attach f).relabel name)) (inj : Function.Injective name) (v : Nat) :
    TwoTerminal.Closed g (name (center v),name (center v)) (privateNames name v) := by
  intro r hr l hl
  obtain ⟨s,hs,perm⟩ := local_owner inn inj hr
  obtain ⟨i,eq⟩ := renamed_block_lit hs (perm.mem_iff.mp hl)
  by_cases zero : i = 0
  · exact .inr (.inl (by simpa [zero,center] using eq))
  · exact .inl (mem_private.mpr ⟨i,zero,eq.symm⟩)

private theorem local_neutral {f g : CNF Nat} {name : Nat → Nat}
    (inn : ParityCatalog.RowsInto g ((attach f).relabel name)) (inj : Function.Injective name) (v : Nat) :
    Neutral g (privateNames name v) := by
  intro a
  let b (w : Nat) := if w ∈ privateNames name v then a (name (center v)) else a w
  refine ⟨b,fun w hw => by simp [b,hw],?_⟩
  have onBlock : (b ∘ name) ∘ address v = fun _ => a (name (center v)) := by
    funext i
    change b (name (address v i)) = a (name (center v))
    by_cases zero : i = 0
    · subst i
      exact (show b (name (center v)) = a (name (center v)) by simp [b])
    · simp [b,mem_private.mpr ⟨i,zero,rfl⟩]
  have uniform : ∀ c : Bool, template.eval (fun _ => c) = true := by decide +kernel
  have model : ((block v).relabel name).eval b = true := by
    rw [CNF.eval_relabel,block,CNF.eval_relabel,onBlock]
    exact uniform _
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨s,hs,perm⟩ := local_owner inn inj hr
  obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model s hs)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,perm.mem_iff.mpr hl,truth⟩

theorem padded_private_removed {f g : CNF Nat} {name : Nat → Nat}
    (out : ParityCatalog.RowsInto ((attach f).relabel name) g)
    (inn : ParityCatalog.RowsInto g ((attach f).relabel name))
    (inj : Function.Injective name) {v : Nat} (hv : v ∈ f.distinctVars)
    {i : Fin 7} (nonzero : i ≠ 0) : name (address v i) ∈ removed 6 g := by
  have active : privateNames name v ⊆ g.distinctVars := by
    intro w hw
    obtain ⟨j,_,rfl⟩ := mem_private.mp hw
    exact block_name_active out hv j
  have count : (privateNames name v).length = 6 := by
    rw [privateNames,List.length_map]
    decide +kernel
  have seed : name (address v i) ∈ privateNames name v := mem_private.mpr ⟨i,nonzero,rfl⟩
  exact removed_contains (block_name_active out hv 0) active
    ⟨List.ne_nil_of_mem seed,port_off inj v,count.le,local_closed inn inj v⟩ (local_neutral inn inj v) seed

theorem prepare_retains_only_source {f g : CNF Nat} {name : Nat → Nat}
    (out : ParityCatalog.RowsInto ((attach f).relabel name) g)
    (inn : ParityCatalog.RowsInto g ((attach f).relabel name)) (inj : Function.Injective name) :
    ParityCatalog.RowsInto (prepare 6 g) ((f.relabel center).relabel name) := by
  intro r hr
  obtain ⟨present,untouched⟩ := mem_outside.mp hr
  obtain ⟨s,hs,perm⟩ := inn _ present
  obtain ⟨orig,used,rfl⟩ := List.mem_map.mp hs
  rcases ContextualBinaryPivot.Padding.row_cases used with source | ⟨v,hv,inBlock⟩
  · exact ⟨_,List.mem_map_of_mem source,perm⟩
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp inBlock
    obtain ⟨l,hl,off⟩ := template_has_private t ht
    have atom : (name (address v l.1),l.2) ∈ (t.relabel (address v)).relabel name :=
      List.mem_map_of_mem (f := fun q => (name q.1,q.2))
        (List.mem_map_of_mem (f := fun q => (address v q.1,q.2)) hl)
    exact (untouched _ (perm.mem_iff.mpr atom) (padded_private_removed out inn inj hv off)).elim

theorem prepare_barrier_image (f : CNF Nat) :
    ParityCatalog.RowsInto (prepare 6 (PairComponents.Barrier.reduce f))
      ((SupportBlindReduction.reduceThreeSAT f).relabel center) := by
  let source := SupportBlindReduction.reduceThreeSAT f
  let g := PairComponents.Barrier.reduce f
  have row (r : Clause Nat) : r ∈ g ↔ r ∈ (attach source).relabel id := by
    simp [g,source,PairComponents.Barrier.reduce,ContextualBinaryPivot.Padding.reduce]
  have out : ParityCatalog.RowsInto ((attach source).relabel id) g :=
    fun r used => ⟨r,(row r).mpr used,List.Perm.refl _⟩
  have inn : ParityCatalog.RowsInto g ((attach source).relabel id) :=
    fun r used => ⟨r,(row r).mp used,List.Perm.refl _⟩
  simpa [g,source] using prepare_retains_only_source out inn (fun _ _ h => h)

end CanonicalResidual.SemanticSupport.NeutralFlood
