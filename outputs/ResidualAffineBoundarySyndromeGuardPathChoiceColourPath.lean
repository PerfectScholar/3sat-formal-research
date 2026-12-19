import ResidualAffineBoundarySyndromeGuardPathChoiceColourInterfaceNative

/-! Compose the three-colour availability masks along a path. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)

set_option maxHeartbeats 1250000

def advance (reachable available : Mask) : Mask :=
  (available.1 && (reachable.2.1 || reachable.2.2),
   available.2.1 && (reachable.1 || reachable.2.2),
   available.2.2 && (reachable.1 || reachable.2.1))

def run (start : Mask) (ms : List Mask) : Mask := ms.foldl advance start

def allColours : Mask := (true,true,true)

def accepts (ms : List Mask) : Bool := someColour (run allColours ms)

def Paint (ms : List Mask) (first last : Color) : Prop :=
  match ms with
  | [] => last = first
  | m :: tail => ∃ c : Color,has m c = true ∧ first ≠ c ∧ Paint tail c last

theorem advance_exact (r m : Mask) (c : Color) :
    has (advance r m) c = true ↔ has m c = true ∧ ∃ d : Color,has r d = true ∧ d ≠ c := by
  fin_cases c <;> constructor
  · intro h
    obtain ⟨yes,prev⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨yes,(Bool.or_eq_true_iff.mp prev).elim (fun x => ⟨1,x,by decide⟩) (fun x => ⟨2,x,by decide⟩)⟩
  · rintro ⟨yes,d,prev,ne⟩
    fin_cases d <;> simp_all [has,advance]
  · intro h
    obtain ⟨yes,prev⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨yes,(Bool.or_eq_true_iff.mp prev).elim (fun x => ⟨0,x,by decide⟩) (fun x => ⟨2,x,by decide⟩)⟩
  · rintro ⟨yes,d,prev,ne⟩
    fin_cases d <;> simp_all [has,advance]
  · intro h
    obtain ⟨yes,prev⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨yes,(Bool.or_eq_true_iff.mp prev).elim (fun x => ⟨0,x,by decide⟩) (fun x => ⟨1,x,by decide⟩)⟩
  · rintro ⟨yes,d,prev,ne⟩
    fin_cases d <;> simp_all [has,advance]

theorem run_exact (start : Mask) (ms : List Mask) (last : Color) :
    has (run start ms) last = true ↔ ∃ first : Color,has start first = true ∧ Paint ms first last := by
  induction ms generalizing start with
  | nil =>
    exact ⟨fun yes => ⟨last,yes,rfl⟩,fun ⟨_,yes,rfl⟩ => yes⟩
  | cons m tail ih =>
    change has (run (advance start m) tail) last = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨c,firstStep,finish⟩
      obtain ⟨seen,first,live,diff⟩ := (advance_exact start m c).mp firstStep
      exact ⟨first,live,c,seen,diff,finish⟩
    · rintro ⟨first,live,c,seen,diff,finish⟩
      exact ⟨c,(advance_exact start m c).mpr ⟨seen,first,live,diff⟩,finish⟩

theorem run_append (start : Mask) (left right : List Mask) :
    run start (left ++ right) = run (run start left) right := by
  simp [run,List.foldl_append]

def Fits (ms : List Mask) (colour : Nat → Color) : Prop :=
  (∀ i (h : i < ms.length),has (ms[i]'h) (colour i) = true) ∧
    ∀ i,i+1 < ms.length → colour i ≠ colour (i+1)

private theorem fits_cons (m : Mask) (ms : List Mask) (colour : Nat → Color) :
    Fits (m :: ms) colour ↔
      has m (colour 0) = true ∧ (ms ≠ [] → colour 0 ≠ colour 1) ∧
        Fits ms (fun i => colour (i+1)) := by
  constructor
  · rintro ⟨allowed,step⟩
    refine ⟨allowed 0 (by simp),fun h => step 0 (by cases ms <;> simp_all),?_,?_⟩
    · exact fun i hi => allowed (i+1) (by simp; omega)
    · exact fun i hi => step (i+1) (by simp; omega)
  · rintro ⟨first,edge,allowed,step⟩
    constructor
    · intro i hi
      cases i with
      | zero => exact first
      | succ i => exact allowed i (by simpa using hi)
    · intro i hi
      cases i with
      | zero => exact edge (by intro h; simp [h] at hi)
      | succ i => exact step i (by simpa using hi)

private theorem paint_fit (ms : List Mask) (first : Color) :
    (∃ last : Color,Paint ms first last) ↔ ∃ colour : Nat → Color,
      Fits ms colour ∧ (ms ≠ [] → first ≠ colour 0) := by
  induction ms generalizing first with
  | nil =>
    exact ⟨fun _ => ⟨fun _ => 0,by simp [Fits]⟩,fun _ => ⟨first,rfl⟩⟩
  | cons m ms ih =>
    constructor
    · rintro ⟨last,next,allowed,edge,fit⟩
      obtain ⟨tail,works,link⟩ := (ih next).mp ⟨last,fit⟩
      let colour : Nat → Color := fun
        | 0 => next
        | i+1 => tail i
      exact ⟨colour,(fits_cons m ms colour).mpr ⟨allowed,link,works⟩,fun _ => edge⟩
    · rintro ⟨colour,fit,diff⟩
      obtain ⟨firstAllowed,edge,tail⟩ := (fits_cons m ms colour).mp fit
      obtain ⟨last,works⟩ := (ih (colour 0)).mpr ⟨_,tail,edge⟩
      exact ⟨last,colour 0,firstAllowed,diff (by simp),works⟩

theorem accepts_exact (ms : List Mask) : accepts ms = true ↔ ∃ colour : Nat → Color,Fits ms colour := by
  have feasible (m : Mask) : someColour m = true ↔ ∃ c : Color,has m c = true := by
    constructor
    · intro h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact (Bool.or_eq_true_iff.mp h).elim (fun x => ⟨0,x⟩) (fun x => ⟨1,x⟩)
      · exact ⟨2,h⟩
    · rintro ⟨c,h⟩
      fin_cases c <;> simp_all [someColour,has]
  change someColour (run allColours ms) = true ↔ _
  rw [feasible]
  constructor
  · rintro ⟨last,yes⟩
    obtain ⟨first,_,work⟩ := (run_exact allColours ms last).mp yes
    obtain ⟨colour,fit,_⟩ := (paint_fit ms first).mp ⟨last,work⟩
    exact ⟨colour,fit⟩
  · rintro ⟨colour,fit⟩
    obtain ⟨first,different,_⟩ := spare (colour 0) (colour 0)
    obtain ⟨last,work⟩ := (paint_fit ms first).mpr ⟨colour,fit,fun _ => different⟩
    exact ⟨last,(run_exact allColours ms last).mpr ⟨first,by fin_cases first <;> rfl,work⟩⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path
