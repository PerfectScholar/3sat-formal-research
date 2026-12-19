import ResidualSignedPacket
import ResidualAnchoredChainCompression

namespace CanonicalResidual.SignedPacket

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ComplementaryTriple (sameRow sameRow_poly getLit getLit_poly)

set_option maxHeartbeats 1000000

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev T := encPair L (encPair L L)
private abbrev P := encPair R C
private abbrev X := encPair C R

private theorem cons3 {A : Type} {enc : A ↪ List Bool} {p q r : A → Lit}
    (pTime : ComputableInPolyTime p enc L) (qTime : ComputableInPolyTime q enc L)
    (rTime : ComputableInPolyTime r enc L) :
    ComputableInPolyTime (fun a => [p a,q a,r a]) enc R :=
  cons' pTime (cons' qTime (cons' rTime (const [])))

private theorem four_poly : ComputableInPolyTime (fun t : Triple => four t.1 t.2.1 t.2.2) T C := by
  let p := fst L (encPair L L)
  let pair := snd L (encPair L L)
  let x := pair.fst'
  let y := pair.snd'
  let negX := Learn.flip_poly.comp x
  let negY := Learn.flip_poly.comp y
  exact cons' (cons3 p x y) (cons' (cons3 p x negY)
    (cons' (cons3 p negX y) (cons' (cons3 p negX negY) (const []))))

private theorem two_poly : ComputableInPolyTime (fun t : Triple => two t.1 t.2.1 t.2.2) T C := by
  let p := fst L (encPair L L)
  let pair := snd L (encPair L L)
  let x := pair.fst'
  let y := pair.snd'
  exact cons' (cons3 p x y) (cons' (cons3 p x (Learn.flip_poly.comp y)) (const []))

private theorem onePacket_poly : ComputableInPolyTime onePacket T P :=
  (cons' (fst L (encPair L L)) (const [])).prod four_poly

private theorem twoPacket_poly : ComputableInPolyTime twoPacket T P :=
  (cons' (fst L (encPair L L)) (cons' (snd L (encPair L L)).fst' (const []))).prod two_poly

private theorem packets_poly : ComputableInPolyTime packets T (encList P) := by
  let l := fst L (encPair L L)
  let m := (snd L (encPair L L)).fst'
  let r := (snd L (encPair L L)).snd'
  exact cons' onePacket_poly
    (cons' (onePacket_poly.comp (m.prod (l.prod r)))
      (cons' (onePacket_poly.comp (r.prod (l.prod m)))
        (cons' twoPacket_poly
          (cons' (twoPacket_poly.comp (l.prod (r.prod m)))
            (cons' (twoPacket_poly.comp (m.prod (r.prod l))) (const []))))))

theorem catalog_poly : ComputableInPolyTime catalog R (encList P) := by
  let width := beq (length_list L) (const (encOut := encUnary) 3)
  let bits := (getLit_poly 0).prod ((getLit_poly 1).prod (getLit_poly 2))
  refine (width.ite (packets_poly.comp bits) (const [])).of_enc_eq ?_
  rintro (_ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩) <;> rfl

theorem containsRow_poly : ComputableInPolyTime containsRow X B := by
  let outer := fst X R
  exact anyWithInput (test := fun (p : CNF Nat × Row) r => sameRow p.2 r) (fst C R)
    (sameRow_poly.comp (outer.snd'.prod (snd X R)))

theorem covers_poly : ComputableInPolyTime covers (encPair C C) B := by
  let outer := fst (encPair C C) R
  exact allWithInput (test := fun (p : CNF Nat × CNF Nat) r => containsRow (p.1,r)) (snd C C)
    (containsRow_poly.comp (outer.fst'.prod (snd (encPair C C) R)))

attribute [local irreducible] covers catalog ComputableInPolyTime in
theorem shorten_poly : ComputableInPolyTime shorten X R := by
  let source := (fst X P).fst'
  let expected := (snd X P).snd'
  have chosen : ComputableInPolyTime (fun p : CNF Nat × Row =>
      (catalog p.2).find? (fun q => covers (p.1,q.2))) X (encOption P) :=
    findWithInput (test := fun (p : CNF Nat × Row) q => covers (p.1,q.2))
      (catalog_poly.comp (snd C R)) (covers_poly.comp (source.prod expected))
  exact optionElimWithInput (body := fun (_ : CNF Nat × Row) q => q.1)
    chosen (snd C R) (snd X P).fst'

theorem sweep_poly : ComputableInPolyTime sweep C C :=
  mapWithInput (f := fun f r => shorten (f,r)) id' shorten_poly

def decideNarrow (f : CNF Nat) : Option Bool :=
  if ClauseMinimum.narrow f then some (TwoSAT.solve f) else none

theorem decideNarrow_width {f : CNF Nat} {b : Bool} (hit : decideNarrow f = some b) :
    ∀ r ∈ f,r.length ≤ 2 := by
  unfold decideNarrow at hit
  split at hit
  · rename_i width
    exact (ClauseMinimum.narrow_exact _).mp width
  · contradiction

theorem decideNarrow_exact {f : CNF Nat} {b : Bool} (hit : decideNarrow f = some b) :
    b = true ↔ f.Satisfiable := by
  have small := decideNarrow_width hit
  unfold decideNarrow at hit
  split at hit
  · rw [← Option.some.inj hit,TwoSAT.solve_eq_true_iff,and_iff_right small]
  · contradiction

theorem decideNarrow_poly : ComputableInPolyTime decideNarrow C (encOption B) := by
  have check : ComputableInPolyTime ClauseMinimum.narrow C B := computableInPolyTime_all_length_le 2
  exact check.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

def solve (f : CNF Nat) : Option Bool := decideNarrow (sweep f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  simpa only [CNF.Satisfiable,sweep_model] using decideNarrow_exact hit

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := decideNarrow_poly.comp sweep_poly

end CanonicalResidual.SignedPacket
