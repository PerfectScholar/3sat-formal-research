import ResidualChoiceBundleCompiledParityAnchorData
import ResidualChoiceBundleAnchorFailureWitness

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

open Interface (Cell)
open Anchor.Witness (Queries)

private def slot (a : Offer) : Option Certificate.Entry :=
  (Certificate.catalog main).find? (fun x => x.1 == a)

private theorem slot_exact {a : Offer} {p : Certificate.Entry} (seen : slot a = some p) :
    p ∈ Certificate.catalog main ∧ p.1 = a :=
  ⟨List.mem_of_find?_eq_some seen,beq_iff_eq.mp
    (List.find?_some (p := fun x : Certificate.Entry => x.1 == a) seen)⟩

private def present (a b : Offer) : Bool :=
  (slot a).any (fun x => (slot b).any (fun y =>
    (Certificate.marked survivorMask x).testBit y.2))

private def absent (a b : Offer) : Bool :=
  Ordinal.directlyUnavailable [] (a,b) ||
    (slot a).any (fun x => (slot b).any (fun y =>
      (deletedAt.getD x.2 []).any (fun p => (p.1 == y.2) &&
        (deletions[p.2]?.any fun r => IndexedAbsence.decoded lookupCatalog r == (a,b)))))

def queries : Queries := ⟨present,absent⟩

private theorem present_sound {a b : Offer} (yes : present a b = true) :
    (a,b) ∈ (close main).2 := by
  cases an : slot a with
  | none => simp [present,an] at yes
  | some x =>
    cases bn : slot b with
    | none => simp [present,an,bn] at yes
    | some y =>
      have bit : (Certificate.marked survivorMask x).testBit y.2 = true := by
        simpa only [present,an,bn,Option.any_some] using yes
      obtain ⟨hx,ax⟩ := slot_exact an
      obtain ⟨hy,by'⟩ := slot_exact bn
      have live := main_pairs_survive (Certificate.member_decode x y hx hy bit)
      simpa only [ax,by'] using live

private theorem absent_sound {a b : Offer} (yes : absent a b = true) :
    (a,b) ∉ (close main).2 := by
  rcases (Bool.or_eq_true _ _).mp yes with direct | indirectly
  · intro live
    have old : (a,b) ∈ initial main := (iterate_sublist (main,initial main) _).subset live
    obtain ⟨_,_,ne,apart⟩ := (initial_exact main a b).mp old
    have compatible := (Support.compatible_exact _ _).mpr apart
    simp [Ordinal.directlyUnavailable,ne,compatible] at direct
  · cases an : slot a with
    | none => simp [an] at indirectly
    | some x =>
      cases bn : slot b with
      | none => simp [an,bn] at indirectly
      | some y =>
        simp only [an,bn,Option.any_some] at indirectly
        obtain ⟨p,_,test⟩ := List.any_eq_true.mp indirectly
        have decoded := (Bool.and_eq_true _ _).mp test |>.2
        cases hit : deletions[p.2]? with
        | none => simp [hit] at decoded
        | some r =>
          have link : IndexedAbsence.decoded lookupCatalog r = (a,b) := by
            simpa [hit] using decoded
          rw [← link]
          exact IndexedAbsence.verify_sound deletions_checked p.2 r hit

theorem queries_sound : Anchor.Witness.Valid queries (close main).2 :=
  ⟨fun _ _ => present_sound,fun _ _ => absent_sound⟩

private def bundleAt (cell : Cell) (i : Nat) : Bundle := cell.2.getD i []

private def checkAttempt (i : Nat) : Bool :=
  let ((l,r,x,y),only) := failures.getD i ((0,0,0,0),false)
  let anchor := cellAt i
  let a := cellAt l
  let b := cellAt r
  decide (l < main.length) && decide (r < main.length) &&
    Anchor.Witness.collision queries anchor a b (bundleAt a x) (bundleAt b y) &&
    (if only then Anchor.Witness.alone queries anchor (Ordinal.widthCells main anchor.2.length)
     else (a.2.length == anchor.2.length) && (b.2.length == anchor.2.length))

private theorem checked_probe {i : Nat} (bound : i < main.length) (nd : main.Nodup)
    (hit : checkAttempt i = true) : Anchor.probe (close main) (cellAt i) = false := by
  let data := failures.getD i ((0,0,0,0),false)
  let l := data.1.1
  let r := data.1.2.1
  let x := data.1.2.2.1
  let y := data.1.2.2.2
  let only := data.2
  let anchor := cellAt i
  let a := cellAt l
  let b := cellAt r
  let scope := Ordinal.widthCells main anchor.2.length
  have facts : ((l < main.length ∧ r < main.length) ∧
      Anchor.Witness.collision queries anchor a b (bundleAt a x) (bundleAt b y) = true) ∧
      (if only then Anchor.Witness.alone queries anchor scope
       else (a.2.length == anchor.2.length) && (b.2.length == anchor.2.length)) = true := by
    simpa only [checkAttempt,decide_eq_true_eq,Bool.and_eq_true,l,r,x,y,only,a,b,anchor,scope,data] using hit
  have member {j : Nat} (found : j < main.length) : cellAt j ∈ main := by
    unfold cellAt
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem found]
    exact List.getElem_mem found
  have inScope {c : Cell} (hc : c ∈ main) (length : c.2.length == anchor.2.length) : c ∈ scope :=
    List.mem_filter.mpr ⟨hc,length⟩
  have ha : a ∈ main := member facts.1.1.1
  have hb : b ∈ main := member facts.1.1.2
  have broad : Anchor.attempt (close main).2 anchor main = false :=
    Anchor.Witness.collision_sound queries_sound ha hb facts.1.2
  have narrow : Anchor.attempt (close main).2 anchor scope = false := by
    cases use : only with
    | false =>
      have widths : (a.2.length == anchor.2.length) = true ∧ (b.2.length == anchor.2.length) = true := by
        simpa only [use,Bool.false_eq_true,ite_false,Bool.and_eq_true] using facts.2
      exact Anchor.Witness.collision_sound queries_sound (inScope ha widths.1) (inScope hb widths.2) facts.1.2
    | true =>
      have sole : Anchor.Witness.alone queries anchor scope = true := by
        simpa only [use,ite_true] using facts.2
      have keep : anchor ∈ scope := inScope (member bound) (by simp)
      exact Anchor.Witness.alone_sound queries_sound keep (List.filter_sublist.nodup nd) sole
  have same : (close main).1 = main := iterate_fst (main,initial main) _
  rw [Anchor.probe,same]
  change (Anchor.attempt (close main).2 anchor scope || Anchor.attempt (close main).2 anchor main) = false
  rw [narrow,broad]
  rfl

set_option maxHeartbeats 140000000 in
set_option maxRecDepth 62000 in
private theorem attempts_checked : (List.range main.length).all checkAttempt = true := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 15000 in
private theorem main_distinct : main.Nodup := by decide +kernel

theorem main_escapes_anchor : Anchor.reject (close main) = false := by
  have same : (close main).1 = main := iterate_fst (main,initial main) _
  simp only [Anchor.reject,same,List.any_eq_false]
  intro a owned
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp owned
  have below := (List.getElem?_eq_some_iff.mp atI).1
  have eq : cellAt i = a := by simp [cellAt,List.getD_eq_getElem?_getD,atI]
  rw [← eq]
  exact Bool.eq_false_iff.mp
    (checked_probe below main_distinct (List.all_eq_true.mp attempts_checked i (List.mem_range.mpr below)))

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity
