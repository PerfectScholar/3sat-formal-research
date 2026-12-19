import ResidualAffineFrameFeedback

namespace CanonicalResidual.AffineFrameFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineBinaryAbsorption (binary frame)

private abbrev G := XORSAT.encoding
private abbrev S := encPair G encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encList encNat
private abbrev O := encOption encBool

theorem enrich_poly : ComputableInPolyTime enrich S S := by
  have short : ComputableInPolyTime binary R encBool := unary_le' (length_list BatchBinary.encLit) (const 2)
  have frameRows : ComputableInPolyTime (fun s : State => (frame s).2) S encCNF :=
    (filter short).comp (snd G encCNF)
  have load := AffineFrameConsequences.hull_poly.comp frameRows
  exact (listAppend' (fst G encCNF) load).prod (snd G encCNF)

theorem decideCNF_poly : ComputableInPolyTime decideCNF encCNF O := by
  let begin := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := N) []))
  exact AffineBinaryAbsorption.solveBinary_poly.comp
    (AffineBinaryAbsorption.prune_poly.comp (enrich_poly.comp begin))

end CanonicalResidual.AffineFrameFeedback
