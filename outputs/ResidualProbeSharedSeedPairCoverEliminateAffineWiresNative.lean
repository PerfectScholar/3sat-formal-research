import ResidualProbeSharedSeedPairCoverEliminateAffineWires

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineWires

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ks := encList Ns
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding

set_option maxRecDepth 23000
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime

theorem visible_poly : ComputableInPolyTime visible N N :=
  binary_mul' (const 2) (id' (encIn := N))

private theorem wire_poly :
    ComputableInPolyTime (fun p : Keys × Names => wire p.1 p.2) (encPair Ks Ns) N := by
  let index := unary_to_binary.comp (idxOfWithInput (fst Ks Ns) (snd Ks Ns))
  refine (binary_add' (binary_mul' (const 2) index) (const 1)).of_enc_eq ?_
  intro p
  change N (2 * p.1.findIdx (fun x : Names => x == p.2) + 1) =
    N (2 * p.1.findIdx (fun x : Names => decide (x = p.2)) + 1)
  have same : (fun x : Names => x == p.2) = (fun x => decide (x = p.2)) :=
    funext fun x => Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,decide_eq_true_eq])
  rw [same]

private theorem suffixes_poly : ComputableInPolyTime suffixes Ns Ks := by
  let item := encPair N U
  let suffix := (dropUnary (encA := N) (encL := Ns)).comp ((fst Ns item).prod (snd Ns item).snd')
  let list := mapWithInput (f := fun (p : Names) (x : Nat × Nat) => p.drop x.2) (zipIdx N) suffix
  unfold suffixes
  exact (filter (unary_le' (const 2) (length_list N))).comp list

theorem keys_poly : ComputableInPolyTime keys G Ks := by
  let eq := snd G E
  let rows := flatMapWithInput (f := fun (_ : XORSAT.System) (e : AffineEquation Nat) => suffixes e.vars) (id' (encIn := G))
    (suffixes_poly.comp (encAffineEquation_vars_polyTime N eq))
  exact (AutarkyProfile.dedup_poly Ns).comp rows

private theorem term_poly :
    ComputableInPolyTime (fun p : Keys × Names => term p.1 p.2) (encPair Ks Ns) Ns := by
  let item := snd Ks Ns
  let empty := (listIsEmpty' N).comp item
  let tail := (ComputableInPolyTime.tail (encA := N) (encL := Ns)).comp item
  let last := (listIsEmpty' N).comp tail
  let source := visible_poly.comp ((headD (encA := N) 0).comp item)
  let simple := cons' source (const (encOut := Ns) [])
  let long := cons' wire_poly (const (encOut := Ns) [])
  refine (empty.ite (const []) (last.ite simple long)).of_enc_eq ?_
  rintro ⟨ks,_ | ⟨x,_ | ⟨y,p⟩⟩⟩ <;> rfl

private theorem gate_poly :
    ComputableInPolyTime (fun p : Keys × Names => gate p.1 p.2) (encPair Ks Ns) E := by
  let item := snd Ks Ns
  let blank := (listIsEmpty' N).comp item
  let old := visible_poly.comp ((headD (encA := N) 0).comp item)
  let prev := (ComputableInPolyTime.tail (encA := N) (encL := Ns)).comp item
  let rest := term_poly.comp ((fst Ks Ns).prod prev)
  let row := encAffineEquation_mk_polyTime N (cons' wire_poly (cons' old rest)) (const false)
  refine (blank.ite (const ⟨[],false⟩) row).of_enc_eq ?_
  rintro ⟨ks,_ | ⟨x,p⟩⟩ <;> rfl

private theorem finish_poly :
    ComputableInPolyTime (fun p : Keys × AffineEquation Nat => finish p.1 p.2) (encPair Ks E) E := by
  let old := snd Ks E
  let xs := encAffineEquation_vars_polyTime N old
  let rhs := encAffineEquation_rhs_polyTime N old
  exact encAffineEquation_mk_polyTime N (term_poly.comp ((fst Ks E).prod xs)) rhs

theorem encode_poly : ComputableInPolyTime encode G G := by
  let stored := encPair Ks G
  let board := (keys_poly.prod (id' (encIn := G)))
  let scope := fst stored Ns
  let term := snd stored Ns
  let definitions := mapWithInput (f := fun (p : Keys × XORSAT.System) xs => gate p.1 xs)
    (fst Ks G) (gate_poly.comp (scope.fst'.prod term))
  let orig := fst stored E
  let item := snd stored E
  let final := mapWithInput (f := fun (p : Keys × XORSAT.System) e => finish p.1 e)
    (snd Ks G) (finish_poly.comp (orig.fst'.prod item))
  exact (listAppend' definitions final).comp board

#print axioms keys_poly
#print axioms encode_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.AffineWires
