import ResidualConditionalPartitionParityNative

/-! Two chart phases with a common guard form an affine set precisely when
their homogeneous block partitions agree. A change of block membership
gives an explicit three-model witness against any affine-only replacement. -/
namespace CanonicalResidual.ConditionalPartitionParity

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram

abbrev Board := AffineSystem Nat

def tagAt (s : Switch) (b : Bool) (v : Nat) : Tag := classAt (atPhase s b) v

def InPhase (s : Switch) (b : Bool) (a : Assignment) : Prop :=
  ∃ bits : Tag → Bool,a = point (atPhase s b) bits

def Admits (s : Switch) (a : Assignment) : Prop := ∃ b,InPhase s b a

def SamePartition (s : Switch) : Prop :=
  ∀ u v, u ≠ s.1 → v ≠ s.1 → (tagAt s false u = tagAt s false v ↔ tagAt s true u = tagAt s true v)

theorem phase_guard {s : Switch} {b : Bool} {a : Assignment} (model : InPhase s b a) :
    a s.1 = b := by
  obtain ⟨bits,rfl⟩ := model
  simp [point,shift,moving,base,atPhase]

theorem baseline_member (s : Switch) (b : Bool) : InPhase s b (base (atPhase s b)) := by
  refine ⟨fun _ => false,?_⟩
  funext v
  simp [point,shift]

private theorem combine_bits (x y z : Bool) :
    ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem compare_bits (x y d e : Bool) :
    ((x ^^ y) = (d ^^ e)) ↔ ((x ^^ d) = (y ^^ e)) := by
  cases x <;> cases y <;> cases d <;> cases e <;> decide

def Links (s : Switch) (b : Bool) (a : Assignment) : Prop :=
  ∀ u v,u ≠ s.1 → v ≠ s.1 → tagAt s b u = tagAt s b v →
    (a u ^^ a v) = (base (atPhase s b) u ^^ base (atPhase s b) v)

theorem phase_exact (s : Switch) (b : Bool) (a : Assignment) :
    InPhase s b a ↔ a s.1 = b ∧ Links s b a := by
  constructor
  · intro model
    have pin := phase_guard model
    obtain ⟨bits,rfl⟩ := model
    refine ⟨pin,fun u v ug vg tied => ?_⟩
    have mu : moving (atPhase s b) u = true := by simp [moving,atPhase,ug]
    have mv : moving (atPhase s b) v = true := by simp [moving,atPhase,vg]
    change classAt (atPhase s b) u = classAt (atPhase s b) v at tied
    unfold point shift
    rw [mu,mv,Bool.true_and,Bool.true_and,tied]
    exact combine_bits (base (atPhase s b) u) (base (atPhase s b) v)
      (bits (classAt (atPhase s b) v))
  · rintro ⟨pin,links⟩
    classical
    let setBit (t : Tag) : Bool :=
      if found : ∃ v : Nat,v ≠ s.1 ∧ tagAt s b v = t then
        a found.choose ^^ base (atPhase s b) found.choose
      else false
    refine ⟨setBit,?_⟩
    funext v
    by_cases vg : v = s.1
    · subst v
      exact pin.trans (phase_guard (s := s) (b := b) ⟨setBit,rfl⟩).symm
    · let t := tagAt s b v
      have present : ∃ u : Nat,u ≠ s.1 ∧ tagAt s b u = t := ⟨v,vg,rfl⟩
      have agrees := links v present.choose vg present.choose_spec.1 present.choose_spec.2.symm
      have bitsEqual := (compare_bits ..).mp agrees
      have selected : setBit t = (a v ^^ base (atPhase s b) v) := by
        unfold setBit
        rw [dite_eq_left present]
        exact bitsEqual.symm
      change a v = (base (atPhase s b) v ^^ (moving (atPhase s b) v && setBit t))
      have free : moving (atPhase s b) v = true := by simp [moving,atPhase,vg]
      rw [free,Bool.true_and,selected]
      cases a v <;> cases base (atPhase s b) v <;> decide

theorem admitted_phase {s : Switch} {a : Assignment} :
    Admits s a ↔ InPhase s (a s.1) a := by
  refine ⟨?_,fun model => ⟨_,model⟩⟩
  rintro ⟨b,model⟩
  rw [phase_guard model]
  exact model

def escape (s : Switch) (b : Bool) (u : Nat) : Assignment :=
  fun v => base (atPhase s (!b)) v ^^ move (atPhase s b) (tagAt s b u) v

theorem escape_in_every_affine_superset (s : Switch) (b : Bool) (u : Nat) {F : Board}
    (contains : ∀ a,Admits s a → F.Holds a) : F.Holds (escape s b u) := by
  have live1 := contains _ ⟨b,baseline_member s b⟩
  have live2 := contains _ ⟨b,fun k => k == tagAt s b u,rfl⟩
  have live3 := contains _ ⟨!b,baseline_member s (!b)⟩
  have twisted := Support.twist_holds live1 live2 live3
  have same : Support.twist (base (atPhase s b))
      (point (atPhase s b) (fun k => k == tagAt s b u)) (base (atPhase s (!b))) = escape s b u := by
    funext v
    change base (atPhase s b) v +
      (base (atPhase s b) v ^^ move (atPhase s b) (tagAt s b u) v) +
      base (atPhase s (!b)) v = _
    unfold escape
    simp only [Bool.add_eq_xor]
    cases base (atPhase s b) v <;> cases base (atPhase s (!b)) v <;>
      cases move (atPhase s b) (tagAt s b u) v <;> decide
  exact same ▸ twisted

theorem escape_guard (s : Switch) (b : Bool) (u : Nat) :
    escape s b u s.1 = !b := by
  simp [escape,base,move,moving,atPhase]

theorem escape_breaks_link {s : Switch} {b : Bool} {u v : Nat}
    (ug : u ≠ s.1)
    (separate : tagAt s b u ≠ tagAt s b v) :
    (escape s b u u ^^ escape s b u v) ≠
      (base (atPhase s (!b)) u ^^ base (atPhase s (!b)) v) := by
  have flipU : move (atPhase s b) (tagAt s b u) u = true := by
    simp [move,moving,atPhase,tagAt,ug]
  have flipV : move (atPhase s b) (tagAt s b u) v = false := by
    have diff := beq_false_of_ne separate.symm
    change (classAt (atPhase s b) v == classAt (atPhase s b) u) = false at diff
    simp [move,tagAt,diff]
  simp only [escape,flipU,flipV]
  cases x : base (atPhase s (!b)) u <;> cases y : base (atPhase s (!b)) v <;>
    simp

theorem escape_not_admitted {s : Switch} {b : Bool} {u v : Nat}
    (ug : u ≠ s.1) (vg : v ≠ s.1)
    (separate : tagAt s b u ≠ tagAt s b v) (tied : tagAt s (!b) u = tagAt s (!b) v) :
    ¬ Admits s (escape s b u) := by
  intro model
  have phase := admitted_phase.mp model
  rw [escape_guard] at phase
  have link := ((phase_exact ..).mp phase).2 u v ug vg tied
  exact escape_breaks_link ug separate link

theorem differing_partitions_escape {s : Switch} (different : ¬ SamePartition s) :
    ∃ a : Assignment, ¬ Admits s a ∧
      ∀ F : Board,(∀ w, Admits s w → F.Holds w) → F.Holds a := by
  classical
  by_contra absent
  apply different
  intro u v ug vg
  constructor
  · intro left
    by_contra right
    exact absent ⟨escape s true u,escape_not_admitted ug vg right left,
      fun _ superset => escape_in_every_affine_superset s true u superset⟩
  · intro right
    by_contra left
    exact absent ⟨escape s false u,escape_not_admitted ug vg left right,
      fun _ superset => escape_in_every_affine_superset s false u superset⟩

end CanonicalResidual.ConditionalPartitionParity
