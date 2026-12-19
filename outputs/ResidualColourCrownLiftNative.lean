import ResidualColourCrownFrame
import ResidualColourCrownLift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

namespace CanonicalResidual.ColourApexFold.CrownLift

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es

set_option maxHeartbeats 800000

private theorem range_poly : ComputableInPolyTime List.range U V :=
  ((map unary_to_binary).comp (unary_range' (id' (encIn := U)))).of_enc_eq (fun _ => by simp)

theorem layer_poly : ComputableInPolyTime (fun p : Nat × Nat => layer p.1 p.2) (encPair U N) V := by
  let P := encPair U N
  let indices := range_poly.comp (fst U N)
  exact mapWithInput (f := fun (p : Nat × Nat) i => code p.2 i) indices
    (binary_pair' (fst P N).snd' (snd P N))

theorem crossing_poly : ComputableInPolyTime (fun p : Nat × Edge => crossing p.1 p.2) (encPair U E) Es := by
  let P := encPair U E
  let Q := encPair P N
  let indices := range_poly.comp (fst U E)
  let others := filterWithInput (test := fun (q : (Nat × Edge) × Nat) j => j != q.2)
    (indices.comp (fst P N)) (bne (snd Q N) (fst Q N).snd')
  let first := binary_pair' (fst Q N).fst'.snd'.fst' (fst Q N).snd'
  let second := binary_pair' (fst Q N).fst'.snd'.snd' (snd Q N)
  let matched := mapWithInput (f := fun (q : (Nat × Edge) × Nat) j => (code q.1.2.1 q.2,code q.1.2.2 j))
    others (first.prod second)
  exact flatMapWithInput (f := fun (p : Nat × Edge) i =>
    ((List.range p.1).filter (· != i)).map (fun j => (code p.2.1 i,code p.2.2 j))) indices matched

theorem lift_poly : ComputableInPolyTime (fun p : Nat × Graph => lift p.1 p.2) (encPair U G) G := by
  let P := encPair U G
  let vs := flatMapWithInput (f := fun (p : Nat × Graph) v => layer p.1 v) (snd U G).fst'
    (layer_poly.comp ((fst P N).fst'.prod (snd P N)))
  let es := flatMapWithInput (f := fun (p : Nat × Graph) e => crossing p.1 e) (snd U G).snd'
    (crossing_poly.comp ((fst P E).fst'.prod (snd P E)))
  exact ((AutarkyProfile.dedup_poly N).comp vs).prod ((AutarkyProfile.dedup_poly E).comp es)

end CanonicalResidual.ColourApexFold.CrownLift

namespace CanonicalResidual.ColourApexFold.CrownFrame

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es

set_option maxHeartbeats 700000

private theorem stem_poly : ComputableInPolyTime stem N N :=
  binary_add' (binary_mul' (const 2) id') (const 1)

private theorem tip_poly : ComputableInPolyTime tip N N :=
  binary_add' (binary_mul' (const 2) id') (const 2)

private theorem roots_poly : ComputableInPolyTime roots G V :=
  cons' (const 0) (cons' (const 1) ((map (binary_add' (id' (encIn := N)) (const 2))).comp (fst V Es)))

private theorem original_poly : ComputableInPolyTime original E E := by
  let shifted := tip_poly.comp (binary_add' (id' (encIn := N)) (const 2))
  exact (shifted.comp (fst N N)).prod (shifted.comp (snd N N))

theorem frame_poly : ComputableInPolyTime frame G G := by
  let rs := (AutarkyProfile.dedup_poly N).comp roots_poly
  let names := cons' stem_poly (cons' tip_poly (const ([] : List Nat)))
  let links' := cons' ((const (encOut := N) 0).prod stem_poly)
    (cons' (stem_poly.prod tip_poly) (const ([] : List Edge)))
  have vs := flatMapWithInput (f := fun (_ : Graph) r => [stem r,tip r]) rs (names.comp (snd G N))
  have es := flatMapWithInput (f := fun (_ : Graph) r => links r) rs (links'.comp (snd G N))
  exact (cons' (const 0) vs).prod (listAppend' es ((map original_poly).comp (snd V Es)))

end CanonicalResidual.ColourApexFold.CrownFrame
