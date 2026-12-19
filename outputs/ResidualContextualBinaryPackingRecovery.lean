import ResidualContextualBinaryCombinedBarrier
import ResidualUniformAutarkyNative

namespace CanonicalResidual.ContextualBinaryPivot.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM AutarkyWidth
open UniformAutarky (greatest greatest_contains greatest_sound greatest_within)

def threePrivate : List (Literal (Fin 7)) := [(1,false),(2,false),(5,false)]

theorem threePrivate_ok : Autarkic template threePrivate := autarkicCheck_exact.mp (by decide +kernel)

theorem threePrivate_untouched :
    template.filter (fun r => !(r.any fun l => (threePrivate.map Prod.fst).contains l.1)) =
      [[(3,true),(4,false),(6,false)]] := by decide +kernel

private theorem center_mod (v : Nat) : center v % 7 = 0 := by
  unfold center address
  omega

private theorem block_negative_private {v : Nat} {r : Clause Nat} (hr : r ∈ block v) :
    ∃ l ∈ r, l.1 % 7 ≠ 0 ∧ l.2 = false := by
  have check : (template.all fun row => row.any (fun l => decide (l.1 ≠ 0 ∧ l.2 = false))) = true := by
    decide +kernel
  obtain ⟨row,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp check row used)
  obtain ⟨away,sign⟩ := of_decide_eq_true yes
  refine ⟨(address v l.1,l.2),List.mem_map_of_mem hl,?_,sign⟩
  intro residue
  apply away
  apply Fin.ext
  have eq : address v l.1 % 7 = l.1.val := congrArg Fin.val (address_mod ..)
  rw [residue] at eq
  exact eq.symm

private def privateNames (f : CNF Nat) : Finset Nat :=
  (attach f).vars.toFinset.filter fun w => w % 7 ≠ 0

private def extendNames (f : CNF Nat) (A : Finset Nat) : Finset Nat := A.image center ∪ privateNames f

private theorem extended_center {f : CNF Nat} {A : Finset Nat} {v : Nat} :
    center v ∈ extendNames f A ↔ v ∈ A := by
  simp [extendNames,privateNames,center_mod,Finset.mem_image,center_inj.eq_iff]

private theorem core_occurs {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) : center v ∈ (attach f).vars := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨r.relabel center,List.mem_append_left _ (List.mem_map_of_mem hr),s,
    List.mem_map_of_mem hl⟩

private theorem extended_safety {f : CNF Nat} {A : Finset Nat} (safe : Autarky f A (fun _ => false)) :
    Autarky (attach f) (extendNames f A) (fun _ => false) := by
  intro r hr hit
  rcases row_cases hr with original | ⟨v,_,fresh⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp original
    obtain ⟨l,hl,used⟩ := hit
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hl
    obtain ⟨m,hm,marked,sign⟩ := safe s hs ⟨n,hn,extended_center.mp used⟩
    exact ⟨(center m.1,m.2),List.mem_map_of_mem hm,extended_center.mpr marked,sign⟩
  · obtain ⟨l,hl,away,sign⟩ := block_negative_private fresh
    have marked : l.1 ∈ (attach f).vars.toFinset := List.mem_toFinset.mpr (by
      have eq : (l.1,l.2) = l := Prod.eta _
      exact CNF.mem_vars.mpr ⟨r,hr,l.2,eq.symm ▸ hl⟩)
    exact ⟨l,hl,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨marked,away⟩),sign.symm⟩

private theorem extended_scope {f : CNF Nat} {A : Finset Nat} (scope : A ⊆ f.vars.toFinset) :
    extendNames f A ⊆ (attach f).vars.toFinset := by
  intro w used
  rcases Finset.mem_union.mp used with core | priv
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp core
    exact List.mem_toFinset.mpr (core_occurs (List.mem_toFinset.mp (scope hv)))
  · exact (Finset.mem_filter.mp priv).1

private theorem extended_greatest (f : CNF Nat) :
    extendNames f (greatest f false).toFinset ⊆ (greatest (attach f) false).toFinset :=
  greatest_contains (extended_safety (greatest_sound f false)) (extended_scope (greatest_within f false))

theorem greatest_preserves_center (f : CNF Nat) {v : Nat} (used : v ∈ f.vars) :
    center v ∈ (greatest (attach f) false).toFinset ↔ v ∈ (greatest f false).toFinset := by
  constructor
  · intro chosen
    let A := f.vars.toFinset.filter fun w => center w ∈ (greatest (attach f) false).toFinset
    have safe : Autarky f A (fun _ => false) := by
      intro r hr touched
      obtain ⟨l,hl,marked⟩ := touched
      have row : r.relabel center ∈ attach f := List.mem_append_left _ (List.mem_map_of_mem hr)
      obtain ⟨m,hm,choice,sign⟩ := (greatest_sound (attach f) false) _ row
        ⟨(center l.1,l.2),List.mem_map_of_mem hl,(Finset.mem_filter.mp marked).2⟩
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      have present : n.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,n.2,by simpa only [Prod.eta] using hn⟩
      exact ⟨n,hn,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr present,choice⟩,sign⟩
    exact greatest_contains safe (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr used,chosen⟩)
  · intro chosen
    exact extended_greatest f (extended_center.mpr chosen)

theorem greatest_contains_private {f : CNF Nat} {w : Nat} (seen : w ∈ (attach f).vars) (away : w % 7 ≠ 0) :
    w ∈ (greatest (attach f) false).toFinset :=
  extended_greatest f (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr seen,away⟩))

theorem uniform_false_commutes (f : CNF Nat) :
    UniformAutarky.step (attach f) false = (UniformAutarky.step f false).relabel center := by
  unfold UniformAutarky.step UniformAutarky.erase
  let picked := greatest (attach f) false
  let old := greatest f false
  let keep (r : Clause Nat) := !UniformAutarky.touches picked r
  change (attach f).filter keep = CNF.relabel center (f.filter (fun r => !UniformAutarky.touches old r))
  rw [attach,List.filter_append]
  have removeBlocks : (f.distinctVars.flatMap block).filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,hv,row⟩ := List.mem_flatMap.mp hr
    obtain ⟨l,hl,away,_⟩ := block_negative_private row
    have seen : l.1 ∈ (attach f).vars := CNF.mem_vars.mpr
      ⟨r,attached_block hv row,l.2,by simpa only [Prod.eta] using hl⟩
    have touch := (UniformAutarky.touches_iff ..).mpr ⟨l,hl,greatest_contains_private seen away⟩
    simp [keep,picked,touch]
  rw [removeBlocks,List.append_nil,CNF.relabel,List.filter_map,CNF.relabel]
  congr 1
  apply List.filter_congr
  intro r hr
  have same : UniformAutarky.touches picked (r.relabel center) = UniformAutarky.touches old r := by
    rw [Bool.eq_iff_iff,UniformAutarky.touches_iff,UniformAutarky.touches_iff]
    constructor
    · rintro ⟨l,hl,used⟩
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
      have seen : m.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,m.2,by simpa only [Prod.eta] using hm⟩
      exact ⟨m,hm,(greatest_preserves_center f seen).mp used⟩
    · rintro ⟨l,hl,used⟩
      have seen : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩
      exact ⟨(center l.1,l.2),List.mem_map_of_mem hl,(greatest_preserves_center f seen).mpr used⟩
  exact congrArg Bool.not same

theorem uniformFalse_poly : ComputableInPolyTime (fun f : CNF Nat => UniformAutarky.step f false) encCNF encCNF :=
  UniformAutarky.step_poly false

end CanonicalResidual.ContextualBinaryPivot.Padding

#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.threePrivate_ok
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.uniform_false_commutes
#print axioms CanonicalResidual.ContextualBinaryPivot.Padding.uniformFalse_poly
