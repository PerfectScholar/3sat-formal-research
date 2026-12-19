import ResidualColourDegreeAttachment

namespace CanonicalResidual.ColourApexFold.DegreeAttachment

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DegreePaddingTemplate (span)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev P := encPair H N

set_option maxHeartbeats 470000

private theorem privateName_poly (d : Nat) : ComputableInPolyTime
    (fun p : (Graph × Nat) × Nat => privateName p.1.1 d p.1.2 p.2) (encPair P N) N := by
  let g := (fst P N).fst'
  let v := (fst P N).snd'
  let j := snd P N
  let offset := binary_mul' (const (encOut := N) (width d)) v
  let shifted := binary_sub' j (const (encOut := N) 1)
  exact binary_add' (ApexLift.bound_poly.comp g) (binary_add' offset shifted)

private theorem image_poly (d : Nat) : ComputableInPolyTime
    (fun p : (Graph × Nat) × Nat => image p.1.1 d p.1.2 p.2) (encPair P N) N := by
  let j := snd P N
  let root := (fst P N).snd'
  exact ((beq j (const (encOut := N) 0)).ite root (privateName_poly d)).of_enc_eq
    (fun p => by simp only [image,beq_iff_eq])

private theorem localNames_poly (d : Nat) : ComputableInPolyTime
    (fun p : Graph × Nat => localNames p.1 d p.2) P V := by
  let next : ComputableInPolyTime (fun p : (Graph × Nat) × Nat => (p.1,p.2+1)) (encPair P N) (encPair P N) :=
    (fst P N).prod (binary_add' (snd P N) (const (encOut := N) 1))
  exact mapWithInput (f := fun (p : Graph × Nat) j => privateName p.1 d p.2 (j+1))
    (const (encOut := V) (List.range (width d-1))) ((privateName_poly d).comp next)

attribute [local irreducible] image DegreePaddingTemplate.graph in
private theorem localEdges_poly (d : Nat) : ComputableInPolyTime
    (fun p : Graph × Nat => localEdges p.1 d p.2) P Es := by
  let p := fst P E
  let e := snd P E
  let first := (image_poly d).comp (p.prod e.fst')
  let last := (image_poly d).comp (p.prod e.snd')
  exact mapWithInput (f := fun (p : Graph × Nat) (e : Edge) => (image p.1 d p.2 e.1,image p.1 d p.2 e.2))
    (const (encOut := Es) (DegreePaddingTemplate.graph d).2) (first.prod last)

attribute [local irreducible] localNames localEdges in
theorem attach_poly (d : Nat) : ComputableInPolyTime (attach d) H H := by
  let vs := fst V Es
  let es := snd V Es
  let fresh := flatMapWithInput (f := fun (g : Graph) v => localNames g d v) vs (localNames_poly d)
  let added := flatMapWithInput (f := fun (g : Graph) v => localEdges g d v) vs (localEdges_poly d)
  exact (listAppend' vs fresh).prod (listAppend' es added)

theorem attach_dimensions (d : Nat) (g : Graph) :
    (attach d g).1.length = g.1.length + g.1.length*(width d-1) ∧
    (attach d g).2.length = g.2.length + g.1.length*(span d*d) := by
  have flat_count {α β : Type} (f : α → List β) (xs : List α) (n : Nat)
      (size : ∀ x,(f x).length = n) : (xs.flatMap f).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [size,ih,Nat.succ_mul,Nat.add_comm]
  have nodes := flat_count (localNames g d) g.1 (width d-1) (fun _ => by simp [localNames])
  have links := flat_count (localEdges g d) g.1 (span d*d) (fun _ => by
    simp only [localEdges,List.length_map,(DegreePaddingTemplate.dimensions d).2])
  simp only [attach,List.length_append,nodes,links,and_self]

end CanonicalResidual.ColourApexFold.DegreeAttachment
