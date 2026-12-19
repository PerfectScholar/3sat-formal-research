
import ResidualPrivateWireCopyQuotient

namespace CanonicalResidual.PrivateWireContraction.CopyFold

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue tautology)
open PropagationRepair (opposite)
open Image (projectedHard)
open ChainMatching.Resource.PrivateTickets

private theorem nodup_no_taut (r : Clause Nat) (unique : (r.map Prod.fst).Nodup) :
    tautology r = false := by
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨l,used,other⟩ := List.any_eq_true.mp blocked
  have flipped : opposite l ∈ r := List.contains_iff_mem.mp other
  have clean : r.Pairwise (fun (x y : Literal Nat) => x.1 ≠ y.1) := List.pairwise_map.mp unique
  let : Std.Symm (fun (x y : Literal Nat) => x.1 ≠ y.1) := ⟨fun _ _ h => Ne.symm h⟩
  have unequal : l ≠ opposite l := by
    obtain ⟨n,b⟩ := l
    cases b <;> simp [opposite]
  exact clean.forall used flipped unequal rfl

theorem exact_three_only_reindexes {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    ∃ s : Nat → Nat × Bool, Set.InjOn (fun v => (s v).1) {v | v ∈ f.vars} ∧
      (fold (projectedHard f)).Perm (paint s f) := by
  have width (r : Clause Nat) (hr : r ∈ f) : r.length ≤ 3 := (shape r hr).1.le
  have nonempty : [] ∉ f := fun bad => by have h := (shape [] bad).1; simp at h
  have noShort : short f = [] := List.filter_eq_nil_iff.mpr (fun r hr => by simp [(shape r hr).1])
  have all (a : Nat → Bool) : (short f).eval a = true := by rw [noShort]; rfl
  obtain ⟨s,out,key⟩ := actual_fold_source width nonempty ⟨fun _ => false,all _⟩
  have separate : Set.InjOn (fun v => (s v).1) {v | v ∈ f.vars} := by
    intro u hu v hv agree
    by_contra apart
    obtain ⟨x,hx,atX⟩ := copy_exists hu
    obtain ⟨y,hy,atY⟩ := copy_exists hv
    have shared : (copyKey f x).1 = (copyKey f y).1 := by
      rw [key x hx,key y hy,atX,atY]
      exact agree
    obtain ⟨flip,rule⟩ := (source_alias_exact width nonempty hx hy).mp shared
    let a (n : Nat) := if n = u then !flip else false
    have forced := rule a (all a)
    rw [atX,atY] at forced
    have bitU : a u = !flip := ite_eq_left rfl
    have bitV : a v = false := ite_eq_right (fun eq => apart eq.symm)
    rw [bitU,bitV] at forced
    cases flip <;> simp [signedValue] at forced
  refine ⟨s,separate,?_⟩
  have keep : SignedPropagationSubstitution.rewrite s f = paint s f := by
    unfold SignedPropagationSubstitution.rewrite
    change (paint s f).filter (fun r => !tautology r) = _
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
    have injOnRow : Set.InjOn (fun v => (s v).1) {v | v ∈ old.map Prod.fst} := by
      intro x hx y hy eq
      have inside {v : Nat} (h : v ∈ old.map Prod.fst) : v ∈ f.vars := by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        exact CNF.mem_vars.mpr ⟨old,used,l.2,hl⟩
      exact separate (inside hx) (inside hy) eq
    have relocated : ((old.map (mark s)).map Prod.fst).Nodup := by
      rw [List.map_map,show Prod.fst ∘ mark s = (fun v => (s v).1) ∘ Prod.fst from rfl,← List.map_map]
      exact List.Nodup.map_on (fun _ hx _ hy eq => injOnRow hx hy eq) (shape old used).2
    rw [nodup_no_taut _ relocated]
    rfl
  exact keep ▸ out

private def closed : CNF Nat :=
  [[(0,false),(1,true)],[(1,false),(2,true)],[(2,false),(0,true)],[(0,true),(3,true),(4,true)]]

private def oneWay : CNF Nat :=
  [[(0,false),(1,true)],[(1,false),(2,true)],[(0,false),(2,true)],[(0,true),(3,true),(4,true)]]

theorem cycle_and_one_way :
    (closed.map List.length) = (oneWay.map List.length) ∧
      (fold closed).length = 1 ∧ (fold oneWay).length = 4 := by
  decide +kernel

private def inconsistent : CNF Nat :=
  [[(0,true)],[(0,false)],[(0,true),(1,true),(2,true)]]

theorem binary_conflict_stops : fold inconsistent = [[]] := by
  decide +kernel

private def aliasedNAE : CNF Nat :=
  [[(0,false),(1,true)],[(1,false),(0,true)],[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

theorem binary_finish_after_fold :
    MixedOrientation.finish aliasedNAE = none ∧
      MixedOrientation.tryBinary (HornPair.clean (fold aliasedNAE)) = some true := by
  decide +kernel

#print axioms exact_three_only_reindexes
#print axioms cycle_and_one_way
#print axioms binary_conflict_stops
#print axioms binary_finish_after_fold

end CanonicalResidual.PrivateWireContraction.CopyFold
