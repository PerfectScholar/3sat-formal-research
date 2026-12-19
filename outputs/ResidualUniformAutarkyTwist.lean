import ResidualPolarityChange
import ResidualUniformAutarkyNative
import AutarkyPadding

/-! Eight coordinate sign changes can mask both uniform values simultaneously. -/
namespace CanonicalResidual.UniformAutarky

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime
open SignedPropagationSubstitution (signedValue)

def marked (k : Nat) : List Nat :=
  [2,k+2,2*k+2,3*k+2,4*k+2,5*k+2,6*k+2,7*k+2]

def mask (k v : Nat) : Bool := (marked k).contains v

def MonochromaticOccurrences (f : CNF Nat) : Prop :=
  ∀ v ∈ f.vars, ∀ b : Bool,
    ∃ r ∈ f, (v,b) ∈ r ∧ ∀ l ∈ r, l.2 = b

private def phaseIndex (k : Nat) (phase value : Bool) : Nat :=
  (if phase then k else 0) + (if value then 0 else 1)

private theorem phaseIndex_spec {k : Nat} (large : 2 ≤ k) (phase value : Bool) :
    phaseIndex k phase value < 2*k ∧ decide (k ≤ phaseIndex k phase value) = phase := by
  cases phase <;> cases value <;> simp [phaseIndex] <;> omega

private theorem pair_flags {k offset : Nat} (large : 2 ≤ k) (bank : offset = 0 ∨ offset = 4*k)
    (phase value : Bool) :
    let i := phaseIndex k phase value
    mask k (offset+i+1) = !value ∧ mask k (offset+(2*k+i)+1) = !value := by
  rcases bank with rfl | rfl <;> cases phase <;> cases value <;> simp [mask,marked,phaseIndex] <;> omega

theorem padded_monochromatic (k : Nat) (large : 2 ≤ k) (f : CNF Nat) :
    MonochromaticOccurrences (PolarityChange.formula (mask k) (ScopePadding.autarkyPad k f)) := by
  intro v used value
  rw [PolarityChange.vars_formula] at used
  let phase := signedValue value (mask k v)
  let i := phaseIndex k phase value
  let offset := if v = 0 ∨ 4*k < v then 0 else 4*k
  have bank : offset = 0 ∨ offset = 4*k := by dsimp [offset]; split <;> simp
  obtain ⟨below,sign⟩ := phaseIndex_spec large phase value
  let p := offset+i+1
  let q := offset+(2*k+i)+1
  let original : Clause Nat := [(v,decide (k ≤ i)),(p,true),(q,true)]
  have source : original ∈ ScopePadding.autarkyPad k f := ScopePadding.autarkyPad_test_row k f used below
  obtain ⟨hp,hq⟩ := pair_flags large bank phase value
  have root : signedValue (decide (k ≤ i)) (mask k v) = value := by
    have law (selected b : Bool) : signedValue (signedValue b selected) selected = b := by
      cases selected <;> simp [signedValue]
    exact (congrArg (fun b => signedValue b (mask k v)) sign).trans (law _ _)
  have aux (w : Nat) (flag : mask k w = !value) : signedValue true (mask k w) = value := by
    rw [flag]
    cases value <;> rfl
  have painted : PolarityChange.row (mask k) original = [(v,value),(p,value),(q,value)] := by
    change [(v,signedValue (decide (k ≤ i)) (mask k v)),
      (p,signedValue true (mask k p)),(q,signedValue true (mask k q))] = _
    rw [root,aux p hp,aux q hq]
  have row : [(v,value),(p,value),(q,value)] ∈
      PolarityChange.formula (mask k) (ScopePadding.autarkyPad k f) :=
    painted ▸ List.mem_map_of_mem source
  refine ⟨_,row,List.mem_cons_self,?_⟩
  intro l hl
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

theorem fixed_of_monochromatic {f : CNF Nat} (cover : MonochromaticOccurrences f) (b : Bool) :
    step f b = f := by
  apply (step_eq_iff_empty ..).mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v selected
  obtain ⟨r,hr,used,all⟩ := cover v (List.mem_toFinset.mp (greatest_within f b selected)) (!b)
  obtain ⟨l,hl,_,hit⟩ := greatest_sound f b r hr ⟨(v,!b),used,selected⟩
  have impossible : b = !b := hit.trans (all _ hl)
  cases b <;> contradiction

theorem mixed_fence_autarky (k : Nat) (f : CNF Nat) :
    AutarkyWidth.Autarky (PolarityChange.formula (mask k) (ScopePadding.autarkyPad k f))
      (Finset.range (ScopePadding.fenceSize (ScopePadding.autarkyCap k))) (fun v => !mask k v) := by
  have h := PolarityChange.autarky_to_changed (mask := mask k) (ScopePadding.autarkyPad_fence_autarky k f)
  have eql : PolarityChange.assignment (mask k) (fun _ => true) = fun v => !mask k v := by
    funext v
    cases h : mask k v <;> simp [PolarityChange.assignment,signedValue,h]
  rwa [eql] at h

theorem mask_poly :
    ComputableInPolyTime (fun p : Nat × Nat => mask p.1 p.2) (encPair encNat encNat) encBool := by
  have choices : ComputableInPolyTime marked encNat (encList encNat) := by
    have program : ComputableInPolyTime
        (fun k : Nat => ([0,1,2,3,4,5,6,7] : List Nat).map (fun j => j*k+2))
        encNat (encList encNat) := by
      apply mapConst
      intro j _
      exact binary_add' (binary_mul' (const j) id') (const 2)
    exact program.of_enc_eq fun k => congrArg (encList encNat) (by simp [marked])
  let input := encPair encNat encNat
  have eq : ComputableInPolyTime (fun p : (Nat × Nat) × Nat => p.1.2 == p.2)
      (encPair input encNat) encBool := beq (fst input encNat).snd' (snd input encNat)
  have search := anyWithInput (test := fun (p : Nat × Nat) a => p.2 == a)
    (choices.comp (fst encNat encNat)) eq
  exact search.of_enc_eq fun p => congrArg encBool (List.contains_eq_any_beq (l := marked p.1) (a := p.2))

end CanonicalResidual.UniformAutarky

#print axioms CanonicalResidual.UniformAutarky.padded_monochromatic
#print axioms CanonicalResidual.UniformAutarky.mask_poly
