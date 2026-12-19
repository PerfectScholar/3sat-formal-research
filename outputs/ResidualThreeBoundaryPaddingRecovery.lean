import ResidualThreeBoundaryNeutralPaddingNative
import CslibFrontier.Foundations.Data.List.Dedup

namespace CanonicalResidual.TwoTerminal.ThreeBoundaryPadding.Recovery

open Cslib.Logic.PL
open DistinctSupports (support support_mem)

set_option maxHeartbeats 660000
set_option maxRecDepth 3500

def bodyName (x : Nat) : Nat := x / 128

def isBody (r : Clause Nat) : Bool := r.all (fun l => l.1 % 128 == 3)

def body (f : CNF Nat) : CNF Nat := CNF.relabel bodyName (f.filter isBody)

private theorem source_eq (v : Nat) : source v = 128*v+3 := by
  simp [source,label]
  omega

theorem bodyName_source (v : Nat) : bodyName (source v) = v := by
  rw [source_eq,bodyName]
  omega

private theorem source_range {x : Nat} (residue : x % 128 = 3) : source (bodyName x) = x := by
  rw [source_eq,bodyName]
  have exactDivision := Nat.mod_add_div x 128
  omega

private theorem keeps_body (r : Clause Nat) : isBody (r.relabel source) = true := by
  apply List.all_eq_true.mpr
  intro l present
  obtain ⟨old,_,rfl⟩ := List.mem_map.mp present
  change (source old.1 % 128 == 3) = true
  rw [beq_iff_eq,source_eq]
  omega

private theorem skips_gadget {t : Tag} (legal : Legal t) {r : Clause Nat} (present : r ∈ gadget t) :
    isBody r = false := by
  apply Bool.eq_false_of_not_eq_true
  intro claimsBody
  have sub : support r ⊆ ({label t.1 3} : Finset Nat) := by
    intro v used
    obtain ⟨l,seen,same⟩ := support_mem.mp used
    have modulus := beq_iff_eq.mp (List.all_eq_true.mp claimsBody l seen)
    have eq : source (bodyName v) = v := source_range (same ▸ modulus)
    have within : source (bodyName v) ∈ scope t := eq.symm ▸ row_scope present used
    exact Finset.mem_singleton.mpr (eq.symm.trans (source_in_scope legal within))
  have bound := Finset.card_le_card sub
  rw [(gadget_linear legal).1 r present |>.2,Finset.card_singleton] at bound
  omega

theorem filter_pad (cap : Nat) (f : CNF Nat) :
    (pad cap f).filter isBody = f.relabel source := by
  rw [pad,List.filter_append]
  have base : (f.relabel source).filter isBody = f.relabel source :=
    List.filter_eq_self.mpr (fun _ hr => by obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr; exact keeps_body r)
  have extras : ((tags cap f).flatMap gadget).filter isBody = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by
      obtain ⟨t,ht,inGadget⟩ := List.mem_flatMap.mp hr
      rw [skips_gadget (tag_legal ht) inGadget]
      decide)
  rw [base,extras,List.append_nil]

private theorem row_roundtrip (r : Clause Nat) : (r.relabel source).relabel bodyName = r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    change (bodyName (source l.1),l.2) :: (Clause.relabel source ls).relabel bodyName = l :: ls
    rw [bodyName_source,ih]

private theorem relabel_roundtrip (f : CNF Nat) : (f.relabel source).relabel bodyName = f := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    change (r.relabel source).relabel bodyName :: (CNF.relabel source rs).relabel bodyName = r :: rs
    rw [row_roundtrip,ih]

theorem body_pad (cap : Nat) (f : CNF Nat) : body (pad cap f) = f := by
  rw [body,filter_pad,relabel_roundtrip]

theorem body_pad_dedup (cap : Nat) (f : CNF Nat) : body (pad cap f).dedup = f.dedup := by
  rw [body,← List.dedup_filter,filter_pad]
  have left : Function.LeftInverse (Clause.relabel bodyName) (Clause.relabel source) := row_roundtrip
  change CNF.relabel bodyName (List.map (Clause.relabel source) f).dedup = f.dedup
  rw [List.dedup_map_of_injective left.injective]
  exact relabel_roundtrip f.dedup

end CanonicalResidual.TwoTerminal.ThreeBoundaryPadding.Recovery
