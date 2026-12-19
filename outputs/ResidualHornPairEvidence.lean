import ResidualProbeTrace
import ResidualParityOrientation
import SignedPropagationSubstitution
import CslibFrontier.Computability.Complexity.Problems.HornSAT

/-! Certify relative values by refuting the two disagreeing assignments. -/
namespace CanonicalResidual.HornPair

open Cslib.Logic.PL
open ParityReach (Edge)
open SignedPropagationSubstitution (signedValue)

private theorem restrict_horn {f : CNF Nat} (shape : f.IsHorn) (v : Nat) (b : Bool) :
    (f.restrict v b).IsHorn := by
  intro r hr
  obtain ⟨q,hq,_,same⟩ := CNF.mem_restrict.mp hr
  have subset : r.Sublist q := by
    subst r
    exact List.filter_sublist
  exact (subset.filter Prod.snd).length_le.trans (shape q hq)

private theorem restrictList_horn {f : CNF Nat} (shape : f.IsHorn) (ls : List (Literal Nat)) :
    (f.restrictList ls).IsHorn := by
  induction ls generalizing f with
  | nil => exact shape
  | cons l rest ih =>
    rw [CNF.restrictList_cons]
    exact ih (restrict_horn shape l.1 l.2)

theorem horn_scan_iff {f : CNF Nat} (shape : f.IsHorn) :
    Probe.scan 0 f = true ↔ ¬ f.Satisfiable := by
  constructor
  · exact Probe.scan_sound
  · intro impossible
    cases checked : Probe.scan 0 f
    · exfalso
      let g := f.unitPropagate
      have noEmpty : [] ∉ g := fun found => by
        have e : Probe.scan 0 f = true := (Probe.emptyRow_iff _).mpr found
        rw [checked] at e
        contradiction
      have horns : g.IsHorn := by
        dsimp only [g]
        rw [CNF.unitPropagate_eq_restrictList]
        exact restrictList_horn shape _
      apply impossible
      apply (CNF.satisfiable_unitPropagate_iff f).mp
      refine ⟨fun _ => false,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      apply (Clause.eval_eq_true_iff ..).mpr
      by_contra no
      have every : r.filter Prod.snd = r := List.filter_eq_self.mpr fun l used => by
        cases bit : l.2
        · exfalso
          exact no ⟨l,used,by simp [bit]⟩
        · rfl
      have small := horns r hr
      change (r.filter Prod.snd).length ≤ 1 at small
      rw [every] at small
      rcases r with _ | ⟨l,_ | ⟨q,tail⟩⟩
      · exact noEmpty hr
      · exact (CNF.findUnit?_eq_none_iff.mp (CNF.findUnit?_unitPropagate f)) [l] hr (by simp)
      · simp at small
    · rfl

theorem horn_subproof {f h : CNF Nat} (sub : h ⊆ f) (shape : h.IsHorn)
    (no : ¬ h.Satisfiable) : Probe.scan 0 f = true :=
  (Probe.scan_iff ..).mpr (((Probe.scan_iff ..).mp ((horn_scan_iff shape).mpr no)).mono sub)

def badPhase (f : CNF Nat) (e : Edge) (s : Bool) : CNF Nat :=
  (f.restrict e.1 s).restrict e.2.1 (!(signedValue s e.2.2))

def detects (f : CNF Nat) (e : Edge) : Bool :=
  Probe.scan 0 (badPhase f e false) && Probe.scan 0 (badPhase f e true)

private theorem opposite_of_ne (a b : Bool) (diff : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem sound_of_refuted_phases {f : CNF Nat} {e : Edge}
    (refutes : ∀ s, ¬ (badPhase f e s).Satisfiable)
    {a : Nat → Bool} (model : f.eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  have same : a e.2.1 = signedValue (a e.1) e.2.2 := by
    by_contra differs
    have away := opposite_of_ne _ _ differs
    have counter : (badPhase f e (a e.1)).eval a = true := by
      unfold badPhase
      rw [CNF.eval_restrict_of_eq away,CNF.eval_restrict_of_eq rfl]
      exact model
    exact refutes _ ⟨a,counter⟩
  rw [same]
  generalize a e.1 = b
  generalize e.2.2 = k
  cases b <;> cases k <;> rfl

theorem detects_sound {f : CNF Nat} {e : Edge} (hit : detects f e = true)
    {a : Nat → Bool} (model : f.eval a = true) : (a e.1 ^^ a e.2.1) = e.2.2 := by
  apply sound_of_refuted_phases _ model
  intro s
  apply Probe.scan_sound (k := 0)
  cases s
  · exact (Bool.and_eq_true_iff.mp hit).1
  · exact (Bool.and_eq_true_iff.mp hit).2

theorem detects_horn_complete {f : CNF Nat} {e : Edge} (different : e.1 ≠ e.2.1)
    (horns : ∀ b, (badPhase f e b).IsHorn) :
    detects f e = true ↔ ∀ a, f.eval a = true → (a e.1 ^^ a e.2.1) = e.2.2 := by
  refine ⟨fun yes _ model => detects_sound yes model,?_⟩
  intro agrees
  have no (b : Bool) : ¬ (badPhase f e b).Satisfiable := by
    rintro ⟨a,model⟩
    unfold badPhase at model
    rw [CNF.eval_restrict,CNF.eval_restrict] at model
    let m := Function.update (Function.update a e.2.1 (!(signedValue b e.2.2))) e.1 b
    have left : m e.1 = b := Function.update_self .. 
    have right : m e.2.1 = !(signedValue b e.2.2) := by
      simp [m,Function.update_of_ne (Ne.symm different)]
    have bad := agrees m model
    rw [left,right] at bad
    have absurdBit (s k : Bool) : (s ^^ !(signedValue s k)) ≠ k := by cases s <;> cases k <;> decide
    exact absurdBit _ _ bad
  exact Bool.and_eq_true_iff.mpr
    ⟨(horn_scan_iff (horns false)).mpr (no false),(horn_scan_iff (horns true)).mpr (no true)⟩

def directedPair (u v : Nat) : List Edge :=
  if u < v then [(u,v,false),(u,v,true)] else []

def pairs (ns : List Nat) : List Edge :=
  ns.flatMap fun u => ns.flatMap (directedPair u)

def evidence (f : CNF Nat) : List Edge := (pairs f.distinctVars).filter (detects f)

theorem pair_iff (ns : List Nat) (u v : Nat) (b : Bool) :
    (u,v,b) ∈ pairs ns ↔ u ∈ ns ∧ v ∈ ns ∧ u < v := by
  constructor
  · intro h
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,hit⟩ := List.mem_flatMap.mp rest
    unfold directedPair at hit
    split at hit
    · rename_i lt
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ <;> exact ⟨hx,hy,lt⟩
    · contradiction
  · rintro ⟨hu,hv,lt⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,by cases b <;> simp [directedPair,lt]⟩⟩

theorem evidence_models {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    (e : Edge) (found : e ∈ evidence f) : (a e.1 ^^ a e.2.1) = e.2.2 :=
  detects_sound (List.mem_filter.mp found).2 model

theorem evidence_live {f : CNF Nat} {e : Edge} (found : e ∈ evidence f) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 < e.2.1 := by
  have h := (pair_iff ..).mp (List.mem_filter.mp found).1
  exact ⟨CNF.mem_distinctVars.mp h.1,CNF.mem_distinctVars.mp h.2.1,h.2.2⟩

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.horn_scan_iff
#print axioms CanonicalResidual.HornPair.detects_horn_complete
#print axioms CanonicalResidual.HornPair.evidence_models
