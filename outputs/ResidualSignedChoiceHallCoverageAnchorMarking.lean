import ResidualSignedChoiceHallCoverageAnchorModels
import ResidualSignedChoiceHallCoverageAnchorNative

/-! Route designated source variables to the live names in the compiled quotient. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

abbrev MarkedCore := CNF Nat × Nat × Nat
abbrev NameTables := List Nat × List Nat
abbrev MarkCache := CNF Nat × NameTables

def parents (f : CNF Nat) : List Nat := f.toThreeOccurrence.distinctVars.map Prod.fst

theorem parents_read (f : CNF Nat) (u : Nat) : (parents f).getD u 0 = parent f u := by
  have length : (OccurrenceBarrier.fromThreeSAT f).2.2.length = f.toThreeOccurrence.distinctVars.length := by
    simp [OccurrenceBarrier.fromThreeSAT,OccurrenceBarrier.query]
  by_cases inside : u < (OccurrenceBarrier.fromThreeSAT f).2.2.length
  · have valid := length ▸ inside
    rw [parent,dite_eq_left inside]
    simp [parents,OccurrenceBarrier.varAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem valid]
  · have invalid : ¬ u < (parents f).length := by simpa [parents,← length] using inside
    rw [parent,dite_eq_right inside,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt invalid)]
    rfl

def locate (p : NameTables × Nat) : Option Nat :=
  p.1.2.find? (fun u => p.1.1.getD u 0 == p.2)

private theorem locate_parent {f : CNF Nat} {s u : Nat}
    (seen : locate ((parents f,(rawQuotient f).distinctVars),s) = some u) :
    u ∈ (rawQuotient f).vars ∧ parent f u = s := by
  let test (w : Nat) := (parents f).getD w 0 == s
  change (rawQuotient f).distinctVars.find? test = some u at seen
  have found : test u = true := List.find?_some seen
  exact ⟨CNF.mem_distinctVars.mp (List.mem_of_find?_eq_some seen),
    (parents_read f u).symm.trans (beq_iff_eq.mp found)⟩

theorem locate_exact {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) (s u : Nat) :
    locate ((parents f,(rawQuotient f).distinctVars),s) = some u ↔
      u ∈ (rawQuotient f).vars ∧ parent f u = s := by
  constructor
  · exact locate_parent
  · rintro ⟨live,sourceName⟩
    cases hit : locate ((parents f,(rawQuotient f).distinctVars),s) with
    | none =>
      let test (w : Nat) := (parents f).getD w 0 == s
      change (rawQuotient f).distinctVars.find? test = none at hit
      have missed := List.find?_eq_none.mp hit u (CNF.mem_distinctVars.mpr live)
      exact (missed (by simp only [test,parents_read,sourceName,beq_self_eq_true])).elim
    | some w =>
      obtain ⟨used,origin⟩ := locate_parent hit
      exact congrArg some (quotient_parent_injective three used live (origin.trans sourceName.symm))

theorem visible_source {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {s : Nat}
    (used : s ∈ (sourceCore f).vars) :
    ∃ u, u ∈ (rawQuotient f).vars ∧ parent f u = s := by
  obtain ⟨r,hr,b,onR⟩ := CNF.mem_vars.mp used
  obtain ⟨q,hq,m⟩ := quotient_of_source_row three hr
  obtain ⟨u,hit,origin⟩ := (matches_literal m s b).mp onR
  exact ⟨u,CNF.mem_vars.mpr ⟨q,hq,b,hit⟩,origin⟩

private def cacheOccurrences (g : CNF (OccurrenceBarrier.Copy Nat)) : MarkCache :=
  let core := prepared (table (OccurrenceBarrier.query g))
  (core,(g.distinctVars.map Prod.fst,core.distinctVars))

def markCache (f : CNF Nat) : MarkCache := cacheOccurrences f.toThreeOccurrence

private def markOnce (p : NameTables × Nat) : Nat := (locate p).getD 0

private def finishMarks (p : MarkCache × (Nat × Nat)) : MarkedCore :=
  (p.1.1,markOnce (p.1.2,p.2.1),markOnce (p.1.2,p.2.2))

def mark (p : CNF Nat × (Nat × Nat)) : MarkedCore := finishMarks (markCache p.1,p.2)

theorem mark_formula (f : CNF Nat) (s t : Nat) : (mark (f,s,t)).1 = rawQuotient f := rfl

theorem mark_names {f : CNF Nat} (three : ∀ r ∈ f,r.length = 3) {s t : Nat}
    (first : s ∈ (sourceCore f).vars) (second : t ∈ (sourceCore f).vars) :
    let p := mark (f,s,t)
    p.2.1 ∈ p.1.vars ∧ p.2.2 ∈ p.1.vars ∧ parent f p.2.1 = s ∧ parent f p.2.2 = t := by
  obtain ⟨v,usedV,originV⟩ := visible_source three first
  obtain ⟨w,usedW,originW⟩ := visible_source three second
  have foundV := (locate_exact three s v).mpr ⟨usedV,originV⟩
  have foundW := (locate_exact three t w).mpr ⟨usedW,originW⟩
  let names := (parents f,(rawQuotient f).distinctVars)
  change markOnce (names,s) ∈ (rawQuotient f).vars ∧
    markOnce (names,t) ∈ (rawQuotient f).vars ∧
    parent f (markOnce (names,s)) = s ∧ parent f (markOnce (names,t)) = t
  simp only [markOnce,show locate (names,s) = some v from foundV,
    show locate (names,t) = some w from foundW,Option.getD_some]
  exact ⟨usedV,usedW,originV,originW⟩

abbrev encMarkedCore := encPair encCNF (encPair encNat encNat)

private abbrev N := encNat
private abbrev V := encList N
private abbrev C := encCNF
private abbrev T := encPair V V
private abbrev K := encPair C T
private abbrev P := encPair N N
private abbrev W := encPair N (encPair encUnary encUnary)
private abbrev Split := encCNFOver W
private abbrev Records := encList (encPair N BatchBinary.encRow)

theorem locate_poly : ComputableInPolyTime locate (encPair T N) (encOption N) := by
  let I := encPair T N
  let get := listGetD_binary (encA := N) 0 (fst I N).fst'.fst' (snd I N)
  have test := beq get (fst I N).snd'
  exact findWithInput ((fst T N).snd') test

theorem markCache_poly : ComputableInPolyTime markCache C K := by
  have build : ComputableInPolyTime (fun g : CNF (OccurrenceBarrier.Copy Nat) =>
        (g.distinctVars.map Prod.fst,prepared (table (OccurrenceBarrier.query g))))
      Split (encPair V C) :=
    ((map (fst N (encPair encUnary encUnary))).comp (CNF.computableInPolyTime_distinctVars W)).prod
      (prepared_poly.comp (table_poly.comp (OccurrenceBarrier.query_poly W)))
  have arrange : ComputableInPolyTime (fun p : List Nat × CNF Nat => (p.2,p.1,p.2.distinctVars))
      (encPair V C) K :=
    (snd V C).prod ((fst V C).prod ((CNF.computableInPolyTime_distinctVars N).comp (snd V C)))
  exact (arrange.comp (build.comp (CNF.computableInPolyTime_toThreeOccurrence N))).of_enc_eq (fun _ => rfl)

theorem mark_poly : ComputableInPolyTime mark (encPair C P) encMarkedCore := by
  have one := optionGetDWithInput locate_poly (const 0)
  let data := (fst K P).snd'
  let positions := snd K P
  have result : ComputableInPolyTime finishMarks (encPair K P) encMarkedCore :=
    (fst K P).fst'.prod ((one.comp (data.prod positions.fst')).prod (one.comp (data.prod positions.snd')))
  exact result.comp ((markCache_poly.comp (fst C P)).prod (snd C P))

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
