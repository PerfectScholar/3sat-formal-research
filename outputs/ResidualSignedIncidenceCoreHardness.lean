import ResidualSignedIncidenceSaturation
import ResidualThreeBoundaryNeutralPaddingNative

/-! The saturation has a duplicate-free linear 3-SAT fixed-point class that remains NP-complete. -/
namespace CanonicalResidual.TwoTerminal.SignedIncidence.Components

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

set_option maxHeartbeats 1050000

def duplicateFreePad (f : CNF Nat) : CNF Nat := (ThreeBoundaryPadding.pad 0 f).dedup

private theorem cell_unique {t : ThreeBoundaryPadding.Tag} (legal : ThreeBoundaryPadding.Legal t) :
    (ThreeBoundaryPadding.gadget t).Nodup := by
  have unique : ThreeBoundaryNeutral.table.Nodup := by decide +kernel
  have literalMap : Function.Injective (Prod.map (ThreeBoundaryPadding.place t) (id : Bool → Bool)) := by
    intro ⟨v,b⟩ ⟨w,c⟩ h
    obtain ⟨name,bit⟩ := Prod.mk.inj h
    exact Prod.ext (ThreeBoundaryPadding.place_inj legal name) bit
  exact unique.map (List.map_injective_iff.mpr literalMap)

private theorem signed_cell_count {t : ThreeBoundaryPadding.Tag} (legal : ThreeBoundaryPadding.Legal t)
    {k : Nat} (hk : k < 9) (b : Bool) :
    AutarkyProfile.occurrences (ThreeBoundaryPadding.gadget t) (ThreeBoundaryPadding.place t k,b) = 2 := by
  let mark := ThreeBoundaryPadding.place t
  have lookup (r : Clause Nat) : (r.relabel mark).contains (mark k,b) = r.contains (k,b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    constructor
    · intro usingLit
      obtain ⟨⟨v,c⟩,hl,h⟩ := List.mem_map.mp usingLit
      obtain ⟨name,sign⟩ := Prod.mk.inj h
      exact (ThreeBoundaryPadding.place_inj legal name) ▸ sign ▸ hl
    · exact fun hl => List.mem_map_of_mem (f := Prod.map mark id) hl
  unfold ThreeBoundaryPadding.gadget
  change AutarkyProfile.occurrences (ThreeBoundaryNeutral.table.relabel mark) (mark k,b) = 2
  have pair := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ThreeBoundaryNeutral.balanced k (List.mem_range.mpr hk))
  have localCount : AutarkyProfile.occurrences ThreeBoundaryNeutral.table (k,b) = 2 := by
    cases b
    · exact beq_iff_eq.mp pair.1
    · exact beq_iff_eq.mp pair.2
  simpa only [AutarkyProfile.occurrences,CNF.relabel,List.filter_map,Function.comp_def,lookup,List.length_map]
    using localCount

theorem retained_count {f : CNF Nat} {v : Nat} (active : v ∈ (duplicateFreePad f).distinctVars) (b : Bool) :
    2 ≤ AutarkyProfile.occurrences (duplicateFreePad f) (v,b) := by
  obtain ⟨r,hr,c,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
  have base : v ∈ (ThreeBoundaryPadding.pad 0 f).vars :=
    CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,c,hl⟩
  obtain ⟨t,ht,whereAt⟩ := ThreeBoundaryPadding.name_owner base
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp whereAt
  let lit : Literal Nat := (ThreeBoundaryPadding.place t k,b)
  let cell := (ThreeBoundaryPadding.gadget t).filter (fun r => r.contains lit)
  let all := (duplicateFreePad f).filter (fun r => r.contains lit)
  have localTwo : cell.length = 2 := signed_cell_count (ThreeBoundaryPadding.tag_legal ht) (Finset.mem_range.mp hk) b
  have unique : cell.Nodup := (cell_unique (ThreeBoundaryPadding.tag_legal ht)).filter _
  have includes : cell ⊆ all := by
    intro row used
    obtain ⟨onCell,marked⟩ := List.mem_filter.mp used
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (ThreeBoundaryPadding.own ht onCell),marked⟩
  have size := unique.length_le_of_subset includes
  change 2 ≤ all.length
  rw [← localTwo]
  exact size

theorem duplicateFreePad_has_no_inside (f : CNF Nat) : inside (duplicateFreePad f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v used
  have bound := retained_count (List.mem_filter.mp used).1 true
  rw [inside_eligible used true] at bound
  omega

theorem duplicateFreePad_fixed (f : CNF Nat) : stabilize (duplicateFreePad f) = duplicateFreePad f :=
  idle_rounds (duplicateFreePad_has_no_inside f) _

theorem duplicateFreePad_linear {f : CNF Nat} (shape : HornPair.LinearThree f) :
    HornPair.LinearThree (duplicateFreePad f) := by
  have linear := ThreeBoundaryPadding.pad_linear 0 shape
  exact ⟨fun r hr => linear.1 r (List.mem_dedup.mp hr),
    fun r hr s hs different => linear.2 r (List.mem_dedup.mp hr) s (List.mem_dedup.mp hs) different⟩

theorem duplicateFreePad_sat (f : CNF Nat) : (duplicateFreePad f).Satisfiable ↔ f.Satisfiable := by
  have dedup (a : Nat → Bool) : (duplicateFreePad f).eval a = true ↔ (ThreeBoundaryPadding.pad 0 f).eval a = true := by
    simp [duplicateFreePad,CNF.eval_eq_true_iff]
  exact (exists_congr dedup).trans (ThreeBoundaryPadding.pad_sat 0 f)

abbrev Core := {f : CNF Nat // HornPair.LinearThree f ∧ f.Nodup ∧ inside f = []}
def encCore : Core ↪ List Bool := (Function.Embedding.subtype _).trans encCNF
def coreSAT : Set Core := {f | f.1.Satisfiable}

def toCore (f : CNF Nat) : Core :=
  ⟨duplicateFreePad (LinearEncoding.reduce f),duplicateFreePad_linear (LinearEncoding.reduce_linear f).1,
    List.nodup_dedup _,duplicateFreePad_has_no_inside _⟩

theorem toCore_poly : ComputableInPolyTime toCore encCNF encCore := by
  have pad := ThreeBoundaryPadding.pad_poly 0
  have result := (AutarkyProfile.dedup_poly BatchBinary.encRow).comp (pad.comp LinearEncoding.reduce_poly)
  exact result.of_enc_eq (fun _ => rfl)

theorem toCore_correct (f : CNF Nat) : (toCore f).1.Satisfiable ↔ f ∈ EUThreeSAT :=
  (duplicateFreePad_sat (LinearEncoding.reduce f)).trans (LinearEncoding.reduce_preserves f)

theorem core_complete : NPComplete encCore coreSAT := by
  have hard : NPHard encCore coreSAT :=
    EUThreeSAT_npHard.trans ⟨toCore,toCore_poly,fun f => (toCore_correct f).symm⟩
  have project : ComputableInPolyTime Subtype.val encCore encCNF := by
    obtain ⟨_,_,code⟩ := (id' (encIn := encCNF)).exists_degree
    exact (code.restrict _).computableInPolyTime
  have back : PolyTimeReducible encCore encCNF coreSAT ThreeSAT :=
    ⟨Subtype.val,project,fun p => by
      change p.1.Satisfiable ↔ (∀ r ∈ p.1,r.length ≤ 3) ∧ p.1.Satisfiable
      exact (and_iff_right (fun r hr => (p.2.1.1 r hr).1.le)).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,hard⟩

theorem P_eq_NP_of_core_solver (ask : Core → Bool) (native : ComputableInPolyTime ask encCore encBool)
    (correct : ∀ p,ask p = true ↔ p.1.Satisfiable) {Input : Type} (enc : Input ↪ List Bool) :
    P enc = NP enc :=
  core_complete.P_eq_NP_of_mem_P (mem_P.mpr ⟨ask,native,fun p => (correct p).symm⟩) enc

end CanonicalResidual.TwoTerminal.SignedIncidence.Components
