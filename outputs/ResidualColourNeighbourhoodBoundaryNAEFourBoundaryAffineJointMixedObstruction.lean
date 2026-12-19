import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixed

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 20000
set_option maxHeartbeats 5700000

def flipAt (a : Nat → Bool) (v x : Nat) : Bool := if x = v then !a x else a x

theorem pin_flip_reverses {p : Pins} (sorted : ordered p = true) (a : Nat → Bool)
    {v : Nat} (atPin : v ∈ pinNames p) :
    evenPhase (phase p (flipAt a v)) = !evenPhase (phase p a) := by
  obtain ⟨ab,bc,cd⟩ := (ordered_iff p).mp sorted
  rcases (by simpa [pinNames] using atPin :
      v = p.1 ∨ v = p.2.1 ∨ v = p.2.2.1 ∨ v = p.2.2.2) with rfl | rfl | rfl | rfl <;>
    cases h0 : a p.1 <;> cases h1 : a p.2.1 <;> cases h2 : a p.2.2.1 <;> cases h3 : a p.2.2.2 <;>
    simp [flipAt,phase,evenPhase,h0,h1,h2,h3,Nat.ne_of_lt ab,Nat.ne_of_lt bc,Nat.ne_of_lt cd,
      Nat.ne_of_gt ab,Nat.ne_of_gt bc,Nat.ne_of_gt cd,Nat.ne_of_lt (ab.trans bc),Nat.ne_of_gt (ab.trans bc),
      Nat.ne_of_lt (bc.trans cd),Nat.ne_of_gt (bc.trans cd),Nat.ne_of_lt (ab.trans (bc.trans cd)),
      Nat.ne_of_gt (ab.trans (bc.trans cd))]

theorem missing_pin {p : Pins} (sorted : ordered p = true) {r : Row} (small : r.length ≤ 3) :
    ∃ v ∈ pinNames p, v ∉ r.map Prod.fst := by
  by_contra! all
  obtain ⟨ab,bc,cd⟩ := (ordered_iff p).mp sorted
  have unique : (pinNames p).Nodup := by
    simp [pinNames,Nat.ne_of_lt ab,Nat.ne_of_lt bc,Nat.ne_of_lt cd,
      Nat.ne_of_lt (ab.trans bc),Nat.ne_of_lt (bc.trans cd),Nat.ne_of_lt (ab.trans (bc.trans cd))]
  have impossible := List.Nodup.length_le_of_subset unique all
  simp [pinNames] at impossible
  omega

theorem allowed_pin_flip {p : Pins} (sorted : ordered p = true) {relation : List Phase}
    (oneParity : evenMissing relation = [] ∨ oddMissing relation = [])
    {a : Nat → Bool} (rejected : phase p a ∉ relation) {v : Nat} (atPin : v ∈ pinNames p) :
    phase p (flipAt a v) ∈ relation := by
  have switch := pin_flip_reverses sorted a atPin
  by_contra stillRejected
  have bothEven : ∃ b,b ∈ evenMissing relation := by
    cases h : evenPhase (phase p a)
    · exact ⟨_,List.mem_filter.mpr ⟨mem_missing.mpr stillRejected,by simp [switch,h]⟩⟩
    · exact ⟨_,List.mem_filter.mpr ⟨mem_missing.mpr rejected,h⟩⟩
  have bothOdd : ∃ b,b ∈ oddMissing relation := by
    cases h : evenPhase (phase p a)
    · exact ⟨_,List.mem_filter.mpr ⟨mem_missing.mpr rejected,by simp [h]⟩⟩
    · exact ⟨_,List.mem_filter.mpr ⟨mem_missing.mpr stillRejected,by simp [switch,h]⟩⟩
  rcases oneParity with empty | empty
  · obtain ⟨b,hb⟩ := bothEven
    simp only [empty,List.not_mem_nil] at hb
  · obtain ⟨b,hb⟩ := bothOdd
    simp only [empty,List.not_mem_nil] at hb

theorem phase_reference {p : Pins} (sorted : ordered p = true) (b : Phase) :
    phase p (reference p false b) = b := by
  obtain ⟨ab,bc,cd⟩ := (ordered_iff p).mp sorted
  simp [phase,reference,Nat.ne_of_gt ab,Nat.ne_of_gt bc,Nat.ne_of_gt cd,
    Nat.ne_of_gt (ab.trans bc),Nat.ne_of_gt (bc.trans cd),Nat.ne_of_gt (ab.trans (bc.trans cd))]

theorem representation_requires_affine {p : Pins} (sorted : ordered p = true)
    {relation : List Phase} (oneParity : evenMissing relation = [] ∨ oddMissing relation = [])
    {specs : List Spec} {f : Formula} (small : ∀ r ∈ f, r.length ≤ 3)
    (represents : ∀ a : Nat → Bool, Holds (render p specs,f) a ↔ phase p a ∈ relation) :
    ∃ rows, decode relation = some rows := by
  have everywhere (a : Nat → Bool) : f.evalNAE a = true := by
    by_cases keep : phase p a ∈ relation
    · exact ((represents a).mpr keep).2
    · apply (models_iff ..).mpr
      intro r listed
      obtain ⟨v,atPin,off⟩ := missing_pin sorted (small r listed)
      have allowed := allowed_pin_flip sorted oneParity keep atPin
      have mixed : Mix (flipAt a v) r := (models_iff ..).mp ((represents _).mpr allowed).2 r listed
      apply (PrefixAutarky.mix_congr (a := flipAt a v) (b := a) (r := r) ?_).mp mixed
      intro l used
      have ne : l.1 ≠ v := fun eq => off (eq ▸ List.mem_map_of_mem (f := Prod.fst) used)
      simp [flipAt,ne]
  have affine (b : Phase) : permitsAll specs b = true ↔ b ∈ relation := by
    let a := reference p false b
    have actual : phase p a = b := phase_reference sorted b
    have same : (render p specs).Holds a ↔ phase p a ∈ relation := by
      simpa [Holds,everywhere a] using represents a
    rw [← actual,← render_exact]
    exact same
  exact decode_complete relation specs affine

theorem encode_iff_representable {p : Pins} (sorted : ordered p = true) (relation : List Phase) :
    (∃ s, encode p relation = some s) ↔
      ∃ (specs : List Spec) (f : Formula), (∀ r ∈ f, r.length ≤ 3) ∧
        (∀ a : Nat → Bool, Holds (render p specs,f) a ↔ phase p a ∈ relation) := by
  cases decoded : decode relation with
  | some specs =>
    have found : encode p relation = some (render p specs,[]) := by simp [encode,decoded]
    exact ⟨fun _ => ⟨specs,[],by simp,encode_exact found⟩,fun _ => ⟨_,found⟩⟩
  | none =>
    by_cases evenOut : evenMissing relation ≠ []
    · by_cases oddOut : oddMissing relation ≠ []
      · obtain ⟨edges,built⟩ := stars_exists evenOut oddOut
        have found : encode p relation = some ([],renderEdges p edges) := by simp [encode,decoded,built]
        exact ⟨fun _ => ⟨[],renderEdges p edges,fun _ listed => (render_edges_support listed).1.le,
          encode_exact found⟩,fun _ => ⟨_,found⟩⟩
      · have empty : oddMissing relation = [] := by simpa using oddOut
        constructor
        · simp [encode,decoded,stars,empty]
        · rintro ⟨specs,f,small,represents⟩
          obtain ⟨rows,out⟩ := representation_requires_affine sorted (.inr empty) small represents
          simp [decoded] at out
    · have empty : evenMissing relation = [] := by simpa using evenOut
      constructor
      · simp [encode,decoded,stars,empty]
      · rintro ⟨specs,f,small,represents⟩
        obtain ⟨rows,out⟩ := representation_requires_affine sorted (.inl empty) small represents
        simp [decoded] at out

#print axioms pin_flip_reverses
#print axioms representation_requires_affine
#print axioms encode_iff_representable

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed
