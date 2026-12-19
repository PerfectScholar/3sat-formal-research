import ModThreeResidueLocalGlueNative

/-! Compare Boolean witnesses on pairs of boundary settings that can
coexist. Each comparison inspects at most eight by eight settings. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity

set_option maxHeartbeats 4800000
set_option maxRecDepth 20100

abbrev Site := Nat × Nat
abbrev Proposal := Site × Site

def cube : List Boundary :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem cube_complete : ∀ b : Boundary,b ∈ cube := by decide +kernel

def readBoundary (c : Cell) (a : Nat → Bool) : Boundary := (a c.x,a c.y,a c.z)

def pins (c : Cell) (b : Boundary) : List (Nat × Bool) := [(c.x,b.1),(c.y,b.2.1),(c.z,b.2.2)]

def compatible (c d : Cell) (b e : Boundary) : Bool :=
  (pins c b).all fun l => (pins d e).all fun r => l.1 != r.1 || l.2 == r.2

theorem pins_correct (c : Cell) (a : Nat → Bool) {p : Nat × Bool}
    (used : p ∈ pins c (readBoundary c a)) : p.2 = a p.1 := by
  simp only [pins,readBoundary,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

theorem common_compatible (c d : Cell) (a : Nat → Bool) :
    compatible c d (readBoundary c a) (readBoundary d a) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  apply List.all_eq_true.mpr
  intro r hr
  by_cases h : l.1 = r.1
  · simp [pins_correct c a hl,pins_correct d a hr,h]
  · simp [h]

def witnessWord (p : F) (b : Boundary) : List Bool := (List.range 128).map (packetWitness p b)

def observed (p : F) (b : Boundary) (i : Nat) : Bool := packetWitness p b i

private theorem witness_length : ∀ p : F,
    (PositiveExactOneCompile.rawFormula (source p)).vars.length ≤ 128 := by
  decide +kernel

theorem observed_table (p : F) (b : Boundary) (i : Nat) :
    (witnessWord p b).getD i false = observed p b i := by
  by_cases fit : i < 128
  · exact List.getD_map_range _ _ fit
  · have off := (witness_length p).trans (Nat.le_of_not_gt fit)
    have miss : (PositiveExactOneCompile.rawFormula (source p)).vars[i]? = none :=
      List.getElem?_eq_none off
    have none : (witnessWord p b)[i]? = none :=
      List.getElem?_eq_none (by simpa [witnessWord] using Nat.le_of_not_gt fit)
    simp [observed,packetWitness,List.getD_eq_getElem?_getD,none,miss]

def permits (c : Cell) (b : Boundary) : Bool := Decidable.decide (Allowed c.pole b.1 b.2.1 b.2.2)

def agreeAt (c d : Cell) (i j : Nat) (b e : Boundary) : Bool :=
  !(permits c b && permits d e && compatible c d b e) ||
    observed c.pole b i == observed d.pole e j

def compare (c d : Cell) (i j : Nat) : Bool :=
  cube.all fun b => cube.all fun e => agreeAt c d i j b e

theorem compare_exact (c d : Cell) (i j : Nat) :
    compare c d i j = true ↔
      ∀ b e : Boundary,permits c b = true → permits d e = true → compatible c d b e = true →
        observed c.pole b i = observed d.pole e j := by
  constructor
  · intro ok b e cb de fits
    have cell := List.all_eq_true.mp (List.all_eq_true.mp ok b (cube_complete b)) e (cube_complete e)
    simpa [agreeAt,cb,de,fits] using cell
  · intro agree
    apply List.all_eq_true.mpr
    intro b _
    apply List.all_eq_true.mpr
    intro e _
    cases h₁ : permits c b <;> cases h₂ : permits d e <;> cases ht : compatible c d b e <;>
      simp [agreeAt,h₁,h₂,ht]
    exact agree b e h₁ h₂ ht

def privateName (p : F) (i : Nat) : Bool :=
  (positivePacket p).vars.contains i &&
    i != boundaryName p 0 && i != boundaryName p 1 && i != boundaryName p 2

def liveSite (cs : List Cell) (s : Site) : Bool :=
  Decidable.decide (s.1 < cs.length) && privateName (readCell cs s.1).pole s.2

def certified (cs : List Cell) (p : Proposal) : Bool :=
  liveSite cs p.1 && liveSite cs p.2 &&
    compare (readCell cs p.1.1) (readCell cs p.2.1) p.1.2 p.2.2

def place (n : Nat) (s : Site) : Nat := n + 128*s.1 + s.2

theorem private_exact {p : F} {i : Nat} (ready : privateName p i = true) :
    i ∈ (positivePacket p).vars ∧ i ≠ boundaryName p 0 ∧ i ≠ boundaryName p 1 ∧
      i ≠ boundaryName p 2 := by
  simpa [privateName,Bool.and_eq_true,and_assoc,List.contains_iff_mem] using ready

theorem live_site_exact {cs : List Cell} {s : Site} (ok : liveSite cs s = true) :
    s.1 < cs.length ∧ privateName (readCell cs s.1).pole s.2 = true := by
  simpa only [liveSite,Bool.and_eq_true,decide_eq_true_eq] using ok

theorem place_rename {cs : List Cell} {s : Site} (live : liveSite cs s = true) (n : Nat) :
    rename n s.1 (readCell cs s.1) s.2 = place n s := by
  obtain ⟨_,x,y,z⟩ := private_exact (live_site_exact live).2
  simp [rename,place,x,y,z]

theorem packet_observed {n k : Nat} {c : Cell} {a : Nat → Bool}
    (model : (packet n k c).evalOne a = true) {i : Nat}
    (used : i ∈ (positivePacket c.pole).vars) :
    a (rename n k c i) = observed c.pole (readBoundary c a) i := by
  let b := readBoundary c a
  have exactWitness := packet_witness_exact (b := b) (packet_restrict model)
  have source : (positivePacket c.pole).evalOne (a ∘ rename n k c) = true := by
    rwa [packet,CNF.evalOne_relabel] at model
  unfold observed
  refine positive_packet_boolean_unique c.pole _ _ source exactWitness.2.2.2 (fun j => ?_) i used
  fin_cases j
  · change a (rename n k c (boundaryName c.pole 0)) = packetWitness c.pole b (boundaryName c.pole 0)
    rw [rename_x,exactWitness.1]
    rfl
  · change a (rename n k c (boundaryName c.pole 1)) = packetWitness c.pole b (boundaryName c.pole 1)
    rw [rename_y,exactWitness.2.1]
    rfl
  · change a (rename n k c (boundaryName c.pole 2)) = packetWitness c.pole b (boundaryName c.pole 2)
    rw [rename_z,exactWitness.2.2.1]
    rfl

theorem certified_equal {n : Nat} {cs : List Cell} {p : Proposal}
    (ok : certified cs p = true) {a : Nat → Bool} (model : (assemble n cs).evalOne a = true) :
    a (place n p.1) = a (place n p.2) := by
  simp only [certified,Bool.and_eq_true] at ok
  obtain ⟨⟨first,second⟩,agrees⟩ := ok
  let c := readCell cs p.1.1
  let d := readCell cs p.2.1
  have readLocal := (CNF.evalOne_flatMap_eq_true_iff _ _ _).mp model
  have ma := readLocal p.1.1 (List.mem_range.mpr (live_site_exact first).1)
  have mb := readLocal p.2.1 (List.mem_range.mpr (live_site_exact second).1)
  have ca := packet_observed ma (private_exact (live_site_exact first).2).1
  have cb := packet_observed mb (private_exact (live_site_exact second).2).1
  rw [← place_rename first n,← place_rename second n,ca,cb]
  exact (compare_exact c d _ _).mp agrees _ _ (decide_eq_true (packet_restrict ma))
    (decide_eq_true (packet_restrict mb)) (common_compatible c d a)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share
