import ResidualColourNeighbourhoodBoundaryNAETwoBoundaryNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components
  (discover discover_mem catalogue_ready catalogue_closed)

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

abbrev Pins := Nat × Nat × Nat
abbrev Bits := Bool × Bool
abbrev Mask := Bits × Bits

def pin (p : Pins) (i : Nat) : Nat :=
  if i == 0 then p.1 else if i == 1 then p.2.1 else p.2.2

def phase (p : Pins) (a : Nat → Bool) : Bits :=
  (a p.1 ^^ a p.2.1, a p.1 ^^ a p.2.2)

def lookup (m : Mask) (b : Bits) : Bool :=
  if b.1 then (if b.2 then m.2.2 else m.2.1) else if b.2 then m.1.2 else m.1.1

private def wire (i j : Nat) (different : Bool) : Row :=
  [(i,true),(j,different)]

private def fixedPhase (y z : Bool) : Formula :=
  [wire 0 1 y, wire 0 2 z]

private def exceptPhase (y z : Bool) : Formula :=
  [[(0,true),(1,!y),(2,!z)]]

def template : Mask → Formula
  | ((false,false),(false,false)) => [[]]
  | ((true,false),(false,false)) => fixedPhase false false
  | ((false,true),(false,false)) => fixedPhase false true
  | ((false,false),(true,false)) => fixedPhase true false
  | ((false,false),(false,true)) => fixedPhase true true
  | ((true,true),(false,false)) => [wire 0 1 false]
  | ((true,false),(true,false)) => [wire 0 2 false]
  | ((true,false),(false,true)) => [wire 1 2 false]
  | ((false,true),(true,false)) => [wire 1 2 true]
  | ((false,true),(false,true)) => [wire 0 2 true]
  | ((false,false),(true,true)) => [wire 0 1 true]
  | ((false,true),(true,true)) => exceptPhase false false
  | ((true,false),(true,true)) => exceptPhase false true
  | ((true,true),(false,true)) => exceptPhase true false
  | ((true,true),(true,false)) => exceptPhase true true
  | ((true,true),(true,true)) => []

def boundaryRows (p : Pins) (m : Mask) : Formula :=
  (template m).relabel (pin p)

theorem boundary_exact (p : Pins) (m : Mask) (a : Nat → Bool) :
    (boundaryRows p m).evalNAE a = lookup m (phase p a) := by
  rw [boundaryRows,CNF.evalNAE_relabel]
  rcases m with ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases hx : a p.1 <;> cases hy : a p.2.1 <;> cases hz : a p.2.2 <;>
    simp [Function.comp_def,phase,lookup,template,pin,
      fixedPhase,exceptPhase,wire,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

theorem boundary_size (p : Pins) (m : Mask) :
    (boundaryRows p m).length ≤ 2 ∧ (boundaryRows p m).vars.length ≤ 4 := by
  rcases m with ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [boundaryRows,template,wire,fixedPhase,exceptPhase,CNF.relabel,Clause.relabel,vars_cons,vars_nil]

theorem boundary_names (p : Pins) (m : Mask) :
    (boundaryRows p m).vars ⊆ [p.1,p.2.1,p.2.2] := by
  intro v h
  rcases m with ⟨⟨b0,b1⟩,⟨b2,b3⟩⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp_all [boundaryRows,template,pin,wire,fixedPhase,exceptPhase,CNF.relabel,Clause.relabel,
      vars_cons,vars_nil] <;> tauto

theorem phase_exact (f : Formula) (p : Pins) (a : Nat → Bool) :
    (∃ b : Nat → Bool, f.evalNAE b = true ∧ phase p b = phase p a) ↔
      ∃ b : Nat → Bool, f.evalNAE b = true ∧ b p.1 = a p.1 ∧ b p.2.1 = a p.2.1 ∧ b p.2.2 = a p.2.2 := by
  constructor
  · rintro ⟨b,model,same⟩
    have align (u : Nat → Bool) (left : u p.1 = a p.1) (same : phase p u = phase p a) :
        u p.2.1 = a p.2.1 ∧ u p.2.2 = a p.2.2 := by
      have first := congrArg Prod.fst same
      have second := congrArg Prod.snd same
      simp only [phase,left] at first second
      cases a p.1 <;> simp_all
    by_cases equal : b p.1 = a p.1
    · exact ⟨b,model,equal,align b equal same⟩
    · let c (x : Nat) := !(b x)
      have left : c p.1 = a p.1 := by cases hb : b p.1 <;> cases ha : a p.1 <;> simp_all [c]
      have flipped : phase p c = phase p b := by
        cases hx : b p.1 <;> cases hy : b p.2.1 <;> cases hz : b p.2.2 <;>
          simp [phase,c,hx,hy,hz]
      exact ⟨c,by simpa [c] using model,left,align c left (flipped.trans same)⟩
  · rintro ⟨b,model,hx,hy,hz⟩
    exact ⟨b,model,by simp [phase,hx,hy,hz]⟩

abbrev Query := Formula × Pins

def names (p : Pins) : Names := [p.1,p.2.1,p.2.2]

def hidden (q : Query) : Trim.Query :=
  (q.1,q.1.distinctVars.filter fun x => !(names q.2).contains x)

def regions (q : Query) : List Names := discover (hidden q)

theorem hidden_exact (q : Query) (v : Nat) :
    v ∈ (hidden q).2 ↔ v ∈ q.1.distinctVars ∧ v ∉ names q.2 := by
  simp [hidden]

theorem region_excludes {q : Query} {s : Names} (used : s ∈ regions q) {v : Nat} (inS : v ∈ s) :
    v ∉ names q.2 :=
  ((hidden_exact q v).mp (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp used) inS)).2).2

theorem arm_names {q : Query} {s : Names} (listed : s ∈ regions q) {v : Nat}
    (live : v ∈ (localRows q.1 s).vars) : v ∈ names q.2 ∨ v ∈ s := by
  by_cases pinned : v ∈ names q.2
  · exact .inl pinned
  · obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp live
    have permit : v ∈ (hidden q).2 := (hidden_exact q v).mpr
      ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp used).1,b,hit⟩),pinned⟩
    exact .inr (catalogue_closed (discover_mem.mp listed) r used (v,b) hit permit)

theorem regions_agree {q : Query} {s t : Names} (hs : s ∈ regions q) (ht : t ∈ regions q)
    {v : Nat} (inS : v ∈ s) (inT : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (hidden q)) (discover_mem.mp hs) (discover_mem.mp ht) inS inT

def atPhase (f : Formula) (p : Pins) (b : Bits) : Prop :=
  ∃ a : Nat → Bool, f.evalNAE a = true ∧ phase p a = b

theorem arms_exact (q : Query) (chosen : List Names) (listed : chosen ⊆ regions q) (a : Nat → Bool) :
    (outsideRows q.1 chosen.flatten).evalNAE a = true ∧
      (∀ s ∈ chosen, atPhase (localRows q.1 s) q.2 (phase q.2 a)) ↔
        ∃ b : Nat → Bool, (∀ x ∉ chosen.flatten, b x = a x) ∧ q.1.evalNAE b = true := by
  classical
  let located (v : Nat) := ∃ s ∈ chosen, v ∈ s
  have location (v : Nat) : located v ↔ v ∈ chosen.flatten := List.mem_flatten.symm
  have pinsOff {x : Nat} (pin : x ∈ names q.2) : x ∉ chosen.flatten := by
    intro u
    obtain ⟨s,hs,inS⟩ := (location _).mpr u
    exact region_excludes (listed hs) inS pin
  constructor
  · rintro ⟨kept,expected⟩
    have witness (s : Names) (hs : s ∈ chosen) :
        ∃ b : Nat → Bool, (localRows q.1 s).evalNAE b = true ∧ ∀ x ∈ names q.2, b x = a x := by
      obtain ⟨b,good,hx,hy,hz⟩ := (phase_exact ..).mp (expected s hs)
      refine ⟨b,good,fun x used => ?_⟩
      rcases (by simpa [names] using used : x = q.2.1 ∨ x = q.2.2.1 ∨ x = q.2.2.2) with rfl | rfl | rfl
      exacts [hx,hy,hz]
    let localModel (s : Names) (hs : s ∈ chosen) := (witness s hs).choose
    let result (v : Nat) := if h : located v then localModel h.choose h.choose_spec.1 v else a v
    have off (v : Nat) (away : v ∉ chosen.flatten) : result v = a v :=
      dite_eq_right (fun h => away ((location _).mp h))
    have agrees (s : Names) (hs : s ∈ chosen) {v : Nat} (live : v ∈ (localRows q.1 s).vars) :
        result v = localModel s hs v := by
      rcases arm_names (listed hs) live with root | inside
      · rw [off _ (pinsOff root)]
        exact ((witness s hs).choose_spec.2 v root).symm
      · have found : located v := ⟨s,hs,inside⟩
        have equal := regions_agree (listed found.choose_spec.1) (listed hs) found.choose_spec.2 inside
        change (if h : located v then localModel h.choose h.choose_spec.1 v else a v) = _
        rw [dite_eq_left found]
        simp only [equal]
    have outsideGood : (outsideRows q.1 chosen.flatten).evalNAE result = true := by
      refine (CNF.evalNAE_congr (fun v live => ?_)).trans kept
      obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp live
      exact off v ((mem_outside.mp used).2 (v,b) hit)
    refine ⟨result,off,(models_iff ..).mpr ?_⟩
    intro r used
    by_cases removed : ∃ l ∈ r,l.1 ∈ chosen.flatten
    · obtain ⟨l,hl,inside⟩ := removed
      obtain ⟨s,hs,near⟩ := (location _).mpr inside
      have localGood : (localRows q.1 s).evalNAE result = true :=
        (CNF.evalNAE_congr (fun _ live => agrees s hs live)).trans (witness s hs).choose_spec.1
      exact (models_iff ..).mp localGood r (mem_local.mpr ⟨used,l,hl,near⟩)
    · exact (models_iff ..).mp outsideGood r
        (mem_outside.mpr ⟨used,fun l hl inside => removed ⟨l,hl,inside⟩⟩)
  · rintro ⟨b,agrees,model⟩
    have outsideAgree : (outsideRows q.1 chosen.flatten).evalNAE b = (outsideRows q.1 chosen.flatten).evalNAE a := by
      apply CNF.evalNAE_congr
      intro x live
      obtain ⟨r,kept,c,used⟩ := CNF.mem_vars.mp live
      exact agrees x ((mem_outside.mp kept).2 (x,c) used)
    have outsideGood : (outsideRows q.1 chosen.flatten).evalNAE b = true := (models_iff ..).mpr
      (fun r used => (models_iff ..).mp model r (mem_outside.mp used).1)
    refine ⟨outsideAgree.symm.trans outsideGood,fun s _ => ⟨b,?_,?_⟩⟩
    · exact (models_iff ..).mpr (fun r used => (models_iff ..).mp model r (mem_local.mp used).1)
    · have hx := agrees q.2.1 (pinsOff (by simp [names]))
      have hy := agrees q.2.2.1 (pinsOff (by simp [names]))
      have hz := agrees q.2.2.2 (pinsOff (by simp [names]))
      simp [phase,hx,hy,hz]

#print axioms boundary_exact
#print axioms boundary_size
#print axioms boundary_names
#print axioms phase_exact
#print axioms arm_names
#print axioms arms_exact

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary
