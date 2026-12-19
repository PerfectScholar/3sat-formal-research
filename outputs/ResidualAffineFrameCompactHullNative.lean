import ResidualAffineFrameCompactHull

namespace CanonicalResidual.AffineFrameConsequences.Compact

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev T := GuardImplicationTable.encOracle
private abbrev E := encAffineEquation N
private abbrev Es := XORSAT.encoding
private abbrev U := encPair T L
private abbrev Link := encPair T (encPair N L)
private abbrev Pair := encPair T (encPair N N)
private abbrev Root := encPair T (encPair Ns N)

private theorem forced_poly : ComputableInPolyTime (fun p : O × Nat × Bool => forced p.1 p.2.1 p.2.2) U B := by
  let anchor := snd T L
  let oppose := anchor.fst'.prod (bool_not.comp anchor.snd')
  exact GuardImplicationTable.precedes_poly.comp ((fst T L).prod (oppose.prod anchor))

private theorem linked_poly :
    ComputableInPolyTime (fun p : O × Nat × Nat × Bool => linked p.1 p.2.1 p.2.2.1 p.2.2.2) Link B := by
  let oracle := fst T (encPair N L)
  let data := snd T (encPair N L)
  let u := data.fst'.prod (const (encOut := B) true)
  let v := data.snd'.fst'.prod (bool_not.comp data.snd'.snd')
  let fw := GuardImplicationTable.precedes_poly.comp (oracle.prod (u.prod v))
  let bw := GuardImplicationTable.precedes_poly.comp (oracle.prod (v.prod u))
  exact bool_and' fw bw

attribute [local irreducible] linked in
private theorem related_poly : ComputableInPolyTime (fun p : O × Nat × Nat => related p.1 p.2.1 p.2.2) Pair B := by
  let o := fst T (encPair N N)
  let uv := snd T (encPair N N)
  let test (b : Bool) := linked_poly.comp (o.prod (uv.fst'.prod (uv.snd'.prod (const (encOut := B) b))))
  exact bool_or' (test false) (test true)

attribute [local irreducible] forced in
private theorem fixed_poly :
    ComputableInPolyTime (fun p : O × Nat => fixed p.1 p.2) (encPair T N) (encOption B) := by
  let test (b : Bool) := forced_poly.comp ((fst T N).prod ((snd T N).prod (const (encOut := B) b)))
  exact (test true).ite (const (some true)) ((test false).ite (const (some false)) (const none))

attribute [local irreducible] related in
private theorem root_poly :
    ComputableInPolyTime (fun p : O × List Nat × Nat => root p.1 p.2.1 p.2.2) Root N := by
  let data := fst Root N
  let item := snd Root N
  let enabled := related_poly.comp (data.fst'.prod (data.snd'.snd'.prod item))
  let pick := findWithInput (test := fun (p : O × List Nat × Nat) v => related p.1 p.2.2 v)
    (snd T (encPair Ns N)).fst' enabled
  exact optionGetDWithInput pick (snd T (encPair Ns N)).snd'

attribute [local irreducible] fixed root linked in
private theorem emit_poly :
    ComputableInPolyTime (fun p : O × List Nat × Nat => emit p.1 p.2.1 p.2.2) Root Es := by
  let u := (snd T (encPair Ns N)).snd'
  let fixedCode := fixed_poly.comp ((fst T (encPair Ns N)).prod u)
  let src := fst Root N
  let v := snd Root N
  let first := src.snd'.snd'
  let rhs := bool_not.comp (linked_poly.comp (src.fst'.prod (first.prod (v.prod (const (encOut := B) false)))))
  let pair := encAffineEquation_mk_polyTime N (cons' first (cons' v (const []))) rhs
  let alternative := (beq first v).ite (const []) (cons' pair (const []))
  let whenFree := alternative.comp (id'.prod root_poly)
  let unary := encAffineEquation_mk_polyTime N
    (cons' (u.comp (fst Root B)) (const [])) (snd Root B)
  exact (optionElimWithInput (body := fun (p : O × List Nat × Nat) b =>
    [⟨[p.2.2],b⟩]) fixedCode whenFree (cons' unary (const []))).of_enc_eq (fun p => by
      apply congrArg Es
      simp only [emit,Function.comp_apply,sign]
      cases fixed p.1 p.2.2 <;> rfl)

attribute [local irreducible] emit in
theorem build_poly : ComputableInPolyTime build C Es := by
  let ctx := encPair T Ns
  let p := fst ctx N
  let u := snd ctx N
  let source := (GuardImplicationTable.build_poly.prod (CNF.computableInPolyTime_distinctVars N))
  let gather := flatMapWithInput (f := fun (p : O × List Nat) u => emit p.1 p.2 u)
    (snd T Ns) (emit_poly.comp (p.fst'.prod (p.snd'.prod u)))
  exact ((fst T Ns).fst'.ite (const ([⟨[],true⟩] : XORSAT.System)) gather).comp source

#print axioms build_poly

end CanonicalResidual.AffineFrameConsequences.Compact
