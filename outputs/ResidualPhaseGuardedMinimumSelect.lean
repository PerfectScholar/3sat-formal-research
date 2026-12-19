import ResidualPhaseGuardedMinimumCost
import ResidualPhaseBinarySubstitutionNative

namespace CanonicalResidual.ProjectionWidth.DisjointTails

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinarySubstitution (price)

def freshGuard (ls : Clause Nat) : Nat :=
  ((List.range (ls.length + 1)).find? fun v => !(ls.map Prod.fst).contains v).getD 0

theorem freshGuard_spec (ls : Clause Nat) : freshGuard ls ∉ ls.map Prod.fst ∧
    freshGuard ls ≤ ls.length ∧ ∀ n ∉ ls.map Prod.fst, freshGuard ls ≤ n := by
  let names := ls.map Prod.fst
  let available (n : Nat) := !names.contains n
  change (((List.range (ls.length + 1)).find? available).getD 0 ∉ names) ∧ _
  cases elected : (List.range (ls.length + 1)).find? available with
  | none =>
    have included : List.range (ls.length + 1) ⊆ names := by
      intro n hn
      by_contra off
      exact (List.find?_eq_none.mp elected n hn) (by simp [available,off])
    have count := List.nodup_range.length_le_of_subset included
    simp only [List.length_range,names,List.length_map] at count
    omega
  | some z =>
    have isGuard : freshGuard ls = z := by
      change ((List.range (ls.length + 1)).find? available).getD 0 = z
      rw [elected]
      rfl
    have result : (List.range' 0 (ls.length + 1)).find? available = some z := by
      simpa only [List.range_eq_range'] using elected
    obtain ⟨yes,_,previous⟩ := List.find?_range'_eq_some.mp result
    have zFits := Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some elected))
    refine ⟨by simpa [available] using yes,isGuard.symm ▸ zFits,?_⟩
    intro n off
    rw [isGuard]
    by_contra! smaller
    have no := previous n (Nat.zero_le n) smaller
    have covered : names.contains n = true := by simpa only [available,Bool.not_not] using no
    exact off (List.contains_iff_mem.mp covered)

private theorem price_mono {u v : Nat} (le : u ≤ v) : price (u,true) ≤ price (v,true) := by
  have digits := length_encNat_mono le
  simp only [price,BatchBinary.encLit,length_encPair,encBool_apply,List.length_singleton]
  omega

theorem auxiliary_required {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right) {f : CNF Nat} {aux : Finset Nat}
    (exactRep : Represents f aux left right) (wide : ∀ r ∈ f, r.length ≤ 3) : aux.Nonempty := by
  have count := auxiliary_rows_lower shape exactRep wide
  have leftPos : 0 < Fintype.card I := Fintype.card_pos
  have someRows : auxiliaryRows f aux ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at count
    omega
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ someRows
  obtain ⟨_,l,_,live⟩ := auxiliaryRows_spec.mp hr
  exact ⟨l.1,live⟩

theorem freshGuard_optimal {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right) :
    let z := freshGuard (interface left right)
    (∀ r ∈ guarded z left right, r.length ≤ 3) ∧ Represents (guarded z left right) {z} left right ∧
      ∀ f aux, Represents f aux left right → (∀ r ∈ f, r.length ≤ 3) →
        (guarded z left right).length ≤ f.length ∧
          (BinarySubstitution.encCNF (guarded z left right)).length ≤ (BinarySubstitution.encCNF f).length := by
  let ls := interface left right
  let z := freshGuard ls
  obtain ⟨fresh,_,smallest⟩ := freshGuard_spec ls
  have zMissing : z ∉ ls.map Prod.fst := fresh
  have guardFresh (l : Literal Nat) (seen : l ∈ ls) : l.1 ∉ ({z} : Finset Nat) := by
    intro equal
    have name : l.1 = z := Finset.mem_singleton.mp equal
    apply zMissing
    rw [← name]
    exact List.mem_map_of_mem (f := Prod.fst) seen
  refine ⟨guarded_width z left right (fun i => (shape.leftSize i).le) (fun j => (shape.rightSize j).le),
    guarded_represents z {z} left right (by simp) guardFresh,?_⟩
  intro f aux exactRep wide
  refine ⟨guarded_count_optimal shape z exactRep wide,?_⟩
  rw [guarded_bits]
  apply representation_bits_lower shape exactRep wide z
  intro n internal
  apply price_mono (smallest n ?_)
  intro occurs
  obtain ⟨l,hl,name⟩ := List.mem_map.mp occurs
  exact interface_no_capture shape exactRep hl (name.symm ▸ internal)

theorem guarded_strict_vs_pointwise {I J : Type} [Fintype I] [Fintype J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right) (z : Nat) (g : CNF Nat)
    (gain : Fintype.card I + Fintype.card J < Fintype.card I * Fintype.card J)
    (models : ∀ a, g.eval a = true ↔ Holds left a ∨ Holds right a) : (guarded z left right).length < g.length := by
  rw [guarded_count]
  have bound := count_and_width_lower left right g
    (fun i => Finset.card_pos.mp (by rw [shape.leftSize i]; decide))
    (fun j => Finset.card_pos.mp (by rw [shape.rightSize j]; decide))
    shape.leftApart shape.rightApart shape.apart models
  exact gain.trans_le bound.1

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

theorem freshGuard_poly : ComputableInPolyTime freshGuard R encNat := by
  let enumerate := (map unary_to_binary).comp (unary_range' (unary_succ.comp (length_list L)))
  have numbers : ComputableInPolyTime (fun ls : Clause Nat => List.range (ls.length + 1)) R (encList encNat) :=
    enumerate.of_enc_eq (fun ls => by simp)
  let context := fst R encNat
  let name := snd R encNat
  let names := (map (fst encNat encBool)).comp context
  have search := findWithInput (test := fun (ls : Clause Nat) v => !(ls.map Prod.fst).contains v)
    numbers (bool_not.comp (contains names name))
  exact optionGetDWithInput search (const 0)

example : freshGuard ([(5,false),(0,true),(2,true),(0,false)] : Clause Nat) = 1 := by decide +kernel

private def exampleLeft (i : Fin 3) : Finset Nat := {4*i.val,4*i.val+1}
private def exampleRight (i : Fin 3) : Finset Nat := {4*i.val+2,4*i.val+3}

private theorem examplePaired : Paired exampleLeft exampleRight := by
  constructor <;> decide +kernel

theorem three_by_three (g : CNF Nat)
    (models : ∀ a, g.eval a = true ↔ Holds exampleLeft a ∨ Holds exampleRight a) :
    (guarded 12 exampleLeft exampleRight).length = 6 ∧ 9 ≤ g.length ∧ ∃ r ∈ g, 4 ≤ r.length := by
  obtain ⟨count,width⟩ := count_and_width_lower exampleLeft exampleRight g
    (by decide) (by decide) examplePaired.leftApart examplePaired.rightApart examplePaired.apart models
  refine ⟨by simp [guarded_count],by simpa using count,?_⟩
  simpa only [examplePaired.leftSize,examplePaired.rightSize] using width 0 0

end CanonicalResidual.ProjectionWidth.DisjointTails

#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.freshGuard_optimal
#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.freshGuard_poly
#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.three_by_three
