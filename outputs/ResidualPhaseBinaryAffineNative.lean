import ResidualPhaseBinaryAffine

namespace CanonicalResidual.ProjectionWidth.BinaryAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConsequenceClosure (shortWords shortWords_poly signedNames length_shortWords_succ)
open Unate (flip)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C R
private abbrev S := encPair C C

theorem summary_count (base : CNF Nat) (names : List Lit) :
    (summary base names).length ≤ 1 + names.length + names.length ^ 2 := by
  apply (List.length_filter_le ..).trans
  rw [length_shortWords_succ, length_shortWords_succ]
  simp only [shortWords,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one]
  exact le_of_eq (by ring)

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem boundary_poly : ComputableInPolyTime boundary C R := by
  let N := encList encNat
  have appendSigns : ComputableInPolyTime signedNames N R := by
    let name := snd N encNat
    exact flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
      (cons' (name.prod (const false)) (cons' (name.prod (const true)) (const [])))
  exact appendSigns.comp (CNF.computableInPolyTime_distinctVars encNat)

theorem binaryCore_poly : ComputableInPolyTime binaryCore C C :=
  filter (unary_le' (length_list L) (const 2))

theorem summary_poly : ComputableInPolyTime (fun p : CNF Nat × List Lit => summary p.1 p.2) P C := by
  have test := JointPivot.implies_poly.comp ((fst P R).fst'.prod (cons' (snd P R) (const [])))
  exact filterWithInput (test := fun (p : CNF Nat × List Lit) r => JointPivot.implies (p.1,[r]))
    ((shortWords_poly L 2).comp (snd C R)) test

theorem setup_poly : ComputableInPolyTime setup C S :=
  id'.prod (summary_poly.comp (binaryCore_poly.prod boundary_poly))

theorem blocked_poly : ComputableInPolyTime (fun p : CNF Nat × List Lit => blocked p.1 p.2) P encBool := by
  let rowCtx := encPair P R
  let pins := (fst rowCtx L).fst'.snd'
  let changed := flip_poly.comp (snd rowCtx L)
  have row := allWithInput (test := fun (p : (CNF Nat × List Lit) × Clause Nat) l => p.1.2.contains (flip l))
    (snd P R) (contains pins changed)
  exact anyWithInput (test := fun (p : CNF Nat × List Lit) r => r.all fun l => p.2.contains (flip l))
    (fst C R) row

private theorem localTest_poly :
    ComputableInPolyTime (fun q : (CNF Nat × Clause Nat) × Clause Nat => localTest q.1.1 q.1.2 q.2)
      (encPair P R) encBool := by
  let input := encPair P R
  let q := fst input L
  let pins := cons' (snd input L) ((map flip_poly).comp q.snd')
  exact allWithInput (test := fun (p : (CNF Nat × Clause Nat) × Clause Nat) l => blocked p.1.1 (l :: p.2.map flip))
    (fst P R).snd' (blocked_poly.comp (q.fst'.fst'.prod pins))

theorem accepted_poly : ComputableInPolyTime (fun p : Context × Clause Nat => accepted p.1 p.2)
    (encPair S R) encBool := by
  let ctx := fst (encPair S R) R
  let row := snd (encPair S R) R
  have address := (ctx.fst'.snd'.prod row).prod ctx.snd'
  have test := localTest_poly.comp address
  exact anyWithInput (test := fun (p : Context × Clause Nat) q => localTest p.1.2 q p.2)
    (fst S R).fst' test

/-- The context is computed once, then passed to every candidate test. -/
theorem facts_shared_poly : ComputableInPolyTime facts C C := by
  have direct := (shortWords_poly L 3).comp boundary_poly
  let input := encPair S C
  have extract := filterWithInput (test := fun (q : Context × CNF Nat) r => accepted q.1 r)
    (snd S C) (accepted_poly.comp ((fst input R).fst'.prod (snd input R)))
  exact extract.comp (setup_poly.prod direct)

theorem reject_poly : ComputableInPolyTime reject C encBool :=
  AffineCertificate.reject_poly.comp (listAppend' id' facts_shared_poly)

theorem refute_poly : ComputableInPolyTime refute C (encOption encBool) :=
  reject_poly.ite (const (some true)) NarrowAffine.partial_poly

end CanonicalResidual.ProjectionWidth.BinaryAffine

#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.summary_count
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.facts_shared_poly
#print axioms CanonicalResidual.ProjectionWidth.BinaryAffine.refute_poly
