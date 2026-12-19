import ResidualCyclicWindowScheduleSignedNAEBarrier

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ThreeSATThree (numberCopy numberCopy_injective)
open CommonNeighbors (adjacent adjacent_iff)

private def firstCopy (f : Formula) (v : Nat) : Nat × Nat × Nat :=
  (f.occurrenceCopies v).headD (v,f.length,0)

def copyLabel (f : Formula) (v : Nat) : Nat := numberCopy (firstCopy f v)

private theorem firstCopy_name (f : Formula) (v : Nat) : (firstCopy f v).1 = v := by
  unfold firstCopy
  cases h : f.occurrenceCopies v with
  | nil => rfl
  | cons x rest =>
    have hx : x ∈ f.occurrenceCopies v := h.symm ▸ List.mem_cons_self
    exact beq_iff_eq.mp (List.mem_filter.mp hx).2

theorem copyLabel_injective (f : Formula) : Function.Injective (copyLabel f) := by
  intro x y same
  simpa only [firstCopy_name] using congrArg Prod.fst (numberCopy_injective same)

theorem copy_represents_source {f : Formula} {x : Nat × Nat × Nat}
    (used : x ∈ f.occurrenceClauses.vars) :
    wireRepresentative (copyCycleLists f) (numberCopy x) = copyLabel f x.1 := by
  have live : x.1 ∈ f.distinctVars := by
    apply CNF.mem_distinctVars.mpr
    rw [← CNF.map_fst_vars_occurrenceClauses]
    exact List.mem_map_of_mem used
  have group := List.mem_map_of_mem (f := fun v => (f.occurrenceCopies v).map numberCopy) live
  have localCopy : x ∈ f.occurrenceCopies x.1 := List.mem_filter.mpr ⟨used,beq_self_eq_true _⟩
  rw [wireRepresentative_of_mem (copy_cycles_disjoint f) group (List.mem_map_of_mem localCopy)]
  unfold copyLabel firstCopy
  cases h : f.occurrenceCopies x.1 with
  | nil => simp [h] at localCopy
  | cons a rest => rfl

private theorem relabel_compose {α β γ : Type} (f : CNF α) (a : α → β) (b : β → γ) :
    (f.relabel a).relabel b = f.relabel (b ∘ a) := by
  simp only [CNF.relabel,Clause.relabel,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r _
  rfl

private theorem relabel_on_vars {α β : Type} (f : CNF α) {a b : α → β}
    (same : ∀ x ∈ f.vars, a x = b x) : f.relabel a = f.relabel b := by
  simp only [CNF.relabel]
  apply List.map_congr_left
  intro r hr
  simp only [Clause.relabel]
  apply List.map_congr_left
  intro l hl
  have eq := same l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  simp [Prod.map,eq]

theorem copy_quotient_relabel (f : Formula) :
    wireQuotient (presentCopies f) = f.relabel (copyLabel f) := by
  change (f.occurrenceClauses.relabel numberCopy).relabel (wireRepresentative (copyCycleLists f)) = _
  rw [relabel_compose]
  calc
    _ = f.occurrenceClauses.relabel (copyLabel f ∘ Prod.fst) :=
      relabel_on_vars _ (fun _ hx => copy_represents_source hx)
    _ = (f.occurrenceClauses.relabel Prod.fst).relabel (copyLabel f) :=
      (relabel_compose ..).symm
    _ = _ := by rw [CNF.relabel_occurrenceClauses]

theorem adjacent_relabel_forward {f : Formula} {x y : Nat} {name : Nat → Nat}
    (inj : Function.Injective name) (edge : adjacent f x y = true) :
    adjacent (f.relabel name) (name x) (name y) = true := by
  obtain ⟨different,c,hc,⟨a,ha⟩,⟨b,hb⟩⟩ := adjacent_iff.mp edge
  exact adjacent_iff.mpr ⟨inj.ne different,c.relabel name,List.mem_map_of_mem hc,
    ⟨a,List.mem_map_of_mem (f := Prod.map name id) ha⟩,
    ⟨b,List.mem_map_of_mem (f := Prod.map name id) hb⟩⟩

theorem copy_quotient_no_order_of_degree {f : Formula} {u : Nat} {vs : List Nat}
    (unique : vs.Nodup) (many : 6 < vs.length) (edges : ∀ v ∈ vs, adjacent f u v = true)
    (order : List Nat) : valid (wireQuotient (presentCopies f)) order = false := by
  apply Bool.eq_false_of_not_eq_true
  intro ok
  rw [copy_quotient_relabel] at ok
  have bound := valid_neighbor_bound ok (u := copyLabel f u) (unique.map (copyLabel_injective f))
    (fun w hw => by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      exact adjacent_relabel_forward (copyLabel_injective f) (edges v hv))
  rw [List.length_map] at bound
  omega

#print axioms copyLabel_injective
#print axioms copy_represents_source
#print axioms copy_quotient_relabel
#print axioms copy_quotient_no_order_of_degree

end CanonicalResidual.SettledCutBarriers.CyclicWindow
