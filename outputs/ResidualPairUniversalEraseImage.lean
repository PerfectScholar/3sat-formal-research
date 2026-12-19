import ResidualPairUniversalErase
import ResidualCoveredPivotLinearImage

namespace CanonicalResidual.PairUniversalErase

open Cslib.Logic.PL
open CoveredPivot.Linear (image image_mem LiveInjective)
open SilentPivot (mappedRow mem_mappedRow)
open SignedPropagationSubstitution (Substitution signedValue)

set_option maxHeartbeats 720000

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

theorem image_live {s : Substitution Nat} {f : CNF Nat} {v : Nat} (live : v ∈ f.vars) : (s v).1 ∈ (image s f).vars := by
  obtain ⟨r,hr,b,hit⟩ := CNF.mem_vars.mp live
  exact CNF.mem_vars.mpr ⟨mappedRow s r,image_mem.mpr ⟨r,hr,rfl⟩,signedValue b (s v).2,
    mem_mappedRow.mpr ⟨(v,b),hit,rfl⟩⟩

theorem image_total {s : Substitution Nat} {f : CNF Nat} (injective : LiveInjective s f) {u v : Nat}
    (apart : u ≠ v) (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (ready : Total (f,(u,v))) :
    Total (image s f,((s u).1,(s v).1)) := by
  let left := (s u).1
  let right := (s v).1
  have distinct : left ≠ right := fun eq => apart (injective uLive vLive eq)
  intro a
  let pull (n : Nat) := signedValue (a (s n).1) (s n).2
  obtain ⟨x,y,sourceModel⟩ := ready pull
  let xp := signedValue x (s u).2
  let yp := signedValue y (s v).2
  have agree {n : Nat} (live : n ∈ f.vars) :
      assign (left,right) a xp yp (s n).1 = signedValue (assign (u,v) pull x y n) (s n).2 := by
    by_cases eqU : n = u
    · subst n
      rw [assign_left (left,right) a xp yp,assign_left (u,v) pull x y]
    · by_cases eqV : n = v
      · subst n
        rw [assign_right (left,right) a xp yp distinct,assign_right (u,v) pull x y apart]
      · have farU : (s n).1 ≠ left := fun eq => eqU (injective live uLive eq)
        have farV : (s n).1 ≠ right := fun eq => eqV (injective live vLive eq)
        rw [assign_away (left,right) a xp yp farU farV,assign_away (u,v) pull x y eqU eqV]
        cases bit : (s n).2 <;> simp [pull,signedValue,bit]
  refine ⟨xp,yp,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨inImage,l,hl,seen⟩ := local_mem.mp hr
  obtain ⟨old,hOld,rfl⟩ := image_mem.mp inImage
  obtain ⟨source,inOld,rfl⟩ := mem_mappedRow.mp hl
  have fromName : source.1 = u ∨ source.1 = v := seen.imp
    (injective (literal_live hOld inOld) uLive) (injective (literal_live hOld inOld) vLive)
  have localOrigin : old ∈ PairProjection.localRows (f,(u,v)) := local_mem.mpr ⟨hOld,source,inOld,fromName⟩
  obtain ⟨l,used,phase⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sourceModel _ localOrigin)
  refine (Clause.eval_eq_true_iff ..).mpr ⟨SignedPropagationSubstitution.rename s l,mem_mappedRow.mpr ⟨l,used,rfl⟩,?_⟩
  exact (agree (literal_live hOld used)).trans (congrArg (fun b => signedValue b (s l.1).2) phase)

theorem image_safe {s : Substitution Nat} {f : CNF Nat} (injective : LiveInjective s f) {u v : Nat}
    (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (ready : safe (f,(u,v)) = true) :
    safe (image s f,((s u).1,(s v).1)) = true := by
  obtain ⟨apart,total⟩ := (safe_iff _).mp ready
  exact (safe_iff _).mpr ⟨fun eq => apart (injective uLive vLive eq),image_total injective apart uLive vLive total⟩

end CanonicalResidual.PairUniversalErase
