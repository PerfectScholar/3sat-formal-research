import ResidualColourNeighbourhoodBoundaryNAEOneBoundaryNative
import ResidualBinaryTorsoTwoCutNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PhaseJoin.Cofactor
open CanonicalResidual.TwoTerminal.SignedIncidence.Components (discover_mem catalogue_ready)
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins Query hidden hidden_exact regions region_closed)

set_option maxRecDepth 19800
set_option maxHeartbeats 5500000

def atParity (f : Formula) (p : Pins) (bit : Bool) : Prop :=
  ∃ a : Nat → Bool, f.evalNAE a = true ∧ (a p.1 ^^ a p.2) = bit

def parity (p : Pins) (a : Nat → Bool) : Bool := a p.1 ^^ a p.2

theorem parity_pins_exact (f : Formula) (p : Pins) (a : Nat → Bool) :
    atParity f p (parity p a) ↔
      ∃ v : Nat → Bool, f.evalNAE v = true ∧ v p.1 = a p.1 ∧ v p.2 = a p.2 := by
  constructor
  · rintro ⟨b,model,same⟩
    have align (w : Nat → Bool) (left : w p.1 = a p.1) (value : parity p w = parity p a) :
        w p.2 = a p.2 := by
      change (w p.1 ^^ w p.2) = (a p.1 ^^ a p.2) at value
      rw [left] at value
      cases a p.1 <;> simpa using value
    by_cases left : b p.1 = a p.1
    · exact ⟨b,model,left,align b left same⟩
    · let w : Nat → Bool := fun x => !(b x)
      have atLeft : w p.1 = a p.1 := by
        cases x : b p.1 <;> cases y : a p.1 <;> simp_all [w]
      have same' : parity p w = parity p a := by
        have comp : parity p w = parity p b := by
          change (!(b p.1) ^^ !(b p.2)) = (b p.1 ^^ b p.2)
          cases b p.1 <;> cases b p.2 <;> rfl
        exact comp.trans same
      exact ⟨w,by simpa [w] using model,atLeft,align w atLeft same'⟩
  · rintro ⟨b,model,left,right⟩
    exact ⟨b,model,by simp [parity,left,right]⟩

theorem region_excludes {q : Query} {s : Names} (used : s ∈ regions q) :
    q.2.1 ∉ s ∧ q.2.2 ∉ s := by
  have off {v : Nat} (inS : v ∈ s) : v ≠ q.2.1 ∧ v ≠ q.2.2 :=
    ((hidden_exact q v).mp (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp used) inS)).2).2
  exact ⟨fun h => (off h).1 rfl,fun h => (off h).2 rfl⟩

theorem regions_agree {q : Query} {s t : Names} (hs : s ∈ regions q) (ht : t ∈ regions q)
    {v : Nat} (inS : v ∈ s) (inT : v ∈ t) : s = t :=
  Blocks.overlap_equal (catalogue_ready (hidden q)) (discover_mem.mp hs) (discover_mem.mp ht) inS inT

theorem arm_names {q : Query} {s : Names} (listed : s ∈ regions q) {v : Nat}
    (live : v ∈ (localRows q.1 s).vars) : v = q.2.1 ∨ v = q.2.2 ∨ v ∈ s := by
  by_cases left : v = q.2.1
  · exact .inl left
  · by_cases right : v = q.2.2
    · exact .inr (.inl right)
    · obtain ⟨r,used,b,hit⟩ := CNF.mem_vars.mp live
      exact .inr (.inr (region_closed listed used hit ⟨left,right⟩))

/-- Gluing all chosen components that share the same two boundary names. -/
theorem arms_exact (q : Query) (chosen : List Names) (regionsUsed : chosen ⊆ regions q) (a : Nat → Bool) :
    (outsideRows q.1 chosen.flatten).evalNAE a = true ∧
      (∀ s ∈ chosen, atParity (localRows q.1 s) q.2 (parity q.2 a)) ↔
        ∃ b : Nat → Bool, (∀ x ∉ chosen.flatten, b x = a x) ∧ q.1.evalNAE b = true := by
  classical
  let located (v : Nat) := ∃ s ∈ chosen, v ∈ s
  have location (v : Nat) : located v ↔ v ∈ chosen.flatten := List.mem_flatten.symm
  have offPins : q.2.1 ∉ chosen.flatten ∧ q.2.2 ∉ chosen.flatten := by
    constructor
    · intro u
      obtain ⟨s,hs,inS⟩ := (location _).mpr u
      exact (region_excludes (regionsUsed hs)).1 inS
    · intro u
      obtain ⟨s,hs,inS⟩ := (location _).mpr u
      exact (region_excludes (regionsUsed hs)).2 inS
  constructor
  · rintro ⟨kept,expected⟩
    have witness (s : Names) (hs : s ∈ chosen) :
        ∃ b : Nat → Bool, (localRows q.1 s).evalNAE b = true ∧ b q.2.1 = a q.2.1 ∧ b q.2.2 = a q.2.2 :=
      (parity_pins_exact ..).mp (expected s hs)
    let localModel (s : Names) (hs : s ∈ chosen) := (witness s hs).choose
    let result (v : Nat) := if h : located v then localModel h.choose h.choose_spec.1 v else a v
    have off (v : Nat) (away : v ∉ chosen.flatten) : result v = a v :=
      dite_eq_right (fun h => away ((location _).mp h))
    have agrees (s : Names) (hs : s ∈ chosen) {v : Nat} (live : v ∈ (localRows q.1 s).vars) :
        result v = localModel s hs v := by
      rcases arm_names (regionsUsed hs) live with root | root | inside
      · rw [root,off _ offPins.1]
        exact (witness s hs).choose_spec.2.1.symm
      · rw [root,off _ offPins.2]
        exact (witness s hs).choose_spec.2.2.symm
      · have found : located v := ⟨s,hs,inside⟩
        have equal := regions_agree (regionsUsed found.choose_spec.1) (regionsUsed hs) found.choose_spec.2 inside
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
    have outsideGood := (models_iff b (outsideRows q.1 chosen.flatten)).mpr
      (fun r used => (models_iff ..).mp model r (mem_outside.mp used).1)
    refine ⟨outsideAgree.symm.trans outsideGood,fun s _ => ⟨b,?_,?_⟩⟩
    · exact (models_iff ..).mpr (fun r used => (models_iff ..).mp model r (mem_local.mp used).1)
    · simp [parity,agrees _ offPins.1,agrees _ offPins.2]

def boundaryRows (p : Pins) (even odd : Bool) : Formula :=
  if even then (if odd then [] else [[(p.1,true),(p.2,false)]])
  else if odd then [[(p.1,true),(p.2,true)]] else [[]]

theorem boundary_exact (p : Pins) (even odd : Bool) (a : Nat → Bool) :
    (boundaryRows p even odd).evalNAE a = (if parity p a then odd else even) := by
  cases even <;> cases odd <;> cases h : a p.1 <;> cases k : a p.2 <;>
    simp [boundaryRows,parity,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,h,k]

private theorem append_nae (f g : Formula) (a : Nat → Bool) :
    (f ++ g).evalNAE a = (f.evalNAE a && g.evalNAE a) := by
  simp only [CNF.evalNAE,CNF.eval_append]
  ac_rfl

def replace (q : Query) (chosen : List Names) (even odd : Bool) : Formula :=
  boundaryRows q.2 even odd ++ outsideRows q.1 chosen.flatten

theorem replace_projects (q : Query) (chosen : List Names) (regionsUsed : chosen ⊆ regions q)
    {even odd : Bool} (profile : ∀ b : Bool,
      (if b then odd else even) = true ↔ ∀ s ∈ chosen, atParity (localRows q.1 s) q.2 b) (a : Nat → Bool) :
    (replace q chosen even odd).evalNAE a = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ chosen.flatten, b x = a x) ∧ q.1.evalNAE b = true := by
  simp only [replace,append_nae,Bool.and_eq_true,boundary_exact,profile]
  exact and_comm.trans (arms_exact q chosen regionsUsed a)

#print axioms parity_pins_exact
#print axioms arm_names
#print axioms arms_exact
#print axioms boundary_exact
#print axioms replace_projects

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.TwoBoundary
