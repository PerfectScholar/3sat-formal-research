import ResidualPairUniversalEraseImage

namespace CanonicalResidual.PairUniversalErase

open Cslib.Logic.PL
open CoveredPivot.Linear (image image_mem LiveInjective)
open SignedPropagationSubstitution (Substitution signedValue)
open SilentPivot (mappedRow mem_mappedRow)

set_option maxHeartbeats 730000

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) : l.1 ∈ f.vars :=
  CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

theorem image_live_origin {s : Substitution Nat} {f : CNF Nat} {v : Nat} (live : v ∈ (image s f).vars) :
    ∃ u ∈ f.vars,(s u).1 = v := by
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp live
  obtain ⟨q,hq,rfl⟩ := image_mem.mp hr
  obtain ⟨l,hl,eq⟩ := mem_mappedRow.mp seen
  exact ⟨l.1,literal_live hq hl,congrArg Prod.fst eq⟩

private theorem signed_twice (b flip : Bool) : signedValue (signedValue b flip) flip = b := by
  cases b <;> cases flip <;> rfl

theorem image_total_reflects {s : Substitution Nat} {f : CNF Nat} (injective : LiveInjective s f) {u v : Nat}
    (apart : u ≠ v) (uLive : u ∈ f.vars) (vLive : v ∈ f.vars)
    (ready : Total (image s f,((s u).1,(s v).1))) : Total (f,(u,v)) := by
  classical
  let owner (w : Nat) := if who : ∃ n ∈ f.vars,(s n).1 = w then Classical.choose who else 0
  have owned {n : Nat} (live : n ∈ f.vars) : owner (s n).1 = n := by
    let who : ∃ v ∈ f.vars,(s v).1 = (s n).1 := ⟨n,live,rfl⟩
    change (if h : ∃ v ∈ f.vars,(s v).1 = (s n).1 then Classical.choose h else 0) = n
    rw [dite_eq_left who]
    exact injective (Classical.choose_spec who).1 live (Classical.choose_spec who).2
  let left := (s u).1
  let right := (s v).1
  have distinct : left ≠ right := fun eq => apart (injective uLive vLive eq)
  intro a
  let push (w : Nat) := signedValue (a (owner w)) (s (owner w)).2
  obtain ⟨x,y,model⟩ := ready push
  let xp := signedValue x (s u).2
  let yp := signedValue y (s v).2
  have agrees {n : Nat} (live : n ∈ f.vars) :
      assign (u,v) a xp yp n = signedValue (assign (left,right) push x y (s n).1) (s n).2 := by
    by_cases onLeft : n = u
    · subst n
      rw [assign_left (u,v) a xp yp,assign_left (left,right) push x y]
    · by_cases onRight : n = v
      · subst n
        rw [assign_right (u,v) a xp yp apart,assign_right (left,right) push x y distinct]
      · have farX : (s n).1 ≠ left := fun eq => onLeft (injective live uLive eq)
        have farY : (s n).1 ≠ right := fun eq => onRight (injective live vLive eq)
        rw [assign_away (u,v) a xp yp onLeft onRight,assign_away (left,right) push x y farX farY]
        simp only [push,owned live,signed_twice]
  refine ⟨xp,yp,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨inSource,l,hl,atEnd⟩ := local_mem.mp hr
  have mapped : mappedRow s r ∈ PairProjection.localRows (image s f,(left,right)) := local_mem.mpr
    ⟨image_mem.mpr ⟨r,inSource,rfl⟩,SignedPropagationSubstitution.rename s l,mem_mappedRow.mpr ⟨l,hl,rfl⟩,
      atEnd.imp (fun e => congrArg (fun n => (s n).1) e) (fun e => congrArg (fun n => (s n).1) e)⟩
  obtain ⟨t,ht,phase⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model _ mapped)
  obtain ⟨l,used,rfl⟩ := mem_mappedRow.mp ht
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,used,?_⟩
  exact (agrees (literal_live inSource used)).trans ((congrArg (fun b => signedValue b (s l.1).2) phase).trans (signed_twice l.2 (s l.1).2))

theorem image_safe_reflects {s : Substitution Nat} {f : CNF Nat} (injective : LiveInjective s f) {u v : Nat}
    (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (ready : safe (image s f,((s u).1,(s v).1)) = true) :
    safe (f,(u,v)) = true := by
  obtain ⟨distinct,total⟩ := (safe_iff _).mp ready
  have apart : u ≠ v := fun h => distinct (congrArg (fun n => (s n).1) h)
  exact (safe_iff _).mpr ⟨apart,image_total_reflects injective apart uLive vLive total⟩

end CanonicalResidual.PairUniversalErase
