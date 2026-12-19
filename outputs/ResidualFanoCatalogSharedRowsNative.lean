import ResidualFanoCatalogSharedRows

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.SharedRows

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
attribute [local irreducible] ComputableInPolyTime

abbrev Prepared := Index × List Index
abbrev PrepInput := List Nat × List Rows

def selectShared (p : List Nat × Rows) : Rows :=
  p.2.filter fun r => r.all p.1.contains

def prepare (q : PrepInput) : Prepared :=
  (index (selectShared (q.1,q.2.flatten)),q.2.map index)

def acceptsBoth (q : (Index × Index) × Site) : Bool :=
  (requirements q.2).all fun t => q.1.1.contains t || q.1.2.contains t

def accepts (q : Prepared × Site) : Bool :=
  increasingSeed q.2.1 && decide (q.2.1.2.2 < q.2.2.1) &&
    q.1.2.any (fun i => acceptsBoth ((q.1.1,i),q.2))

def check (q : PrepInput × Site) : Bool := accepts (prepare q.1,q.2)

theorem selectShared_exact (names : List Nat) (data : Rows) :
    selectShared (names,data) = shared names.toFinset data := by
  have test (x : Nat) : names.contains x = decide (x ∈ names.toFinset) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [selectShared,shared,← test]

theorem acceptsBoth_exact (I J : Index) (s : Site) :
    acceptsBoth ((I,J),s) = true ↔ valid (I ++ J,s) = true := by
  simp [acceptsBoth,valid,List.all_eq_true,Bool.or_eq_true]

theorem check_exact {names : List Nat} {blocks : List Rows}
    (separated : PrivateOff names.toFinset blocks) (wide : ∀ r ∈ blocks.flatten,r.length = 3)
    {base : CNF Nat} (binary : LocalBinary.Binary base) {s : Site}
    (privateInterior : ∃ x ∈ Projection.inside s, x ∉ names.toFinset) :
    check ((names,blocks),s) = true ↔ s ∈ catalog (base ++ encodeRows blocks.flatten) := by
  rw [raw_catalog_with_shared_rows separated wide binary privateInterior]
  simp only [check,prepare,accepts,Bool.and_eq_true,List.any_eq_true,List.mem_map,
    selectShared_exact,acceptsBoth_exact,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨seed,last⟩,localIndex,⟨B,hB,rfl⟩,fits⟩
    exact ⟨seed,last,B,hB,fits⟩
  · rintro ⟨seed,last,B,hB,fits⟩
    exact ⟨⟨seed,last⟩,index B,⟨B,hB,rfl⟩,fits⟩

private abbrev N := encNat
private abbrev B := encBool
private abbrev NN := encList N
private abbrev RR := encList NN
private abbrev RRR := encList RR
private abbrev E := encPair (encPair N N) N
private abbrev I := encList E
private abbrev II := encPair I I
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev U := encPair NN RRR
private abbrev P := encPair I (encList I)
private abbrev Q := encPair P S
private abbrev V := encPair NN RR

theorem selectShared_poly : ComputableInPolyTime selectShared V RR := by
  let F := encPair V NN
  have each : ComputableInPolyTime (fun p : (List Nat × Rows) × List Nat =>
      p.2.all p.1.1.contains) F B :=
    allWithInput (test := fun p : (List Nat × Rows) × List Nat => fun x : Nat => p.1.1.contains x)
      (snd V NN) (contains (fst F N).fst'.fst' (snd F N))
  exact filterWithInput (test := fun (p : List Nat × Rows) r => r.all p.1.contains) (snd NN RR) each

theorem prepare_poly : ComputableInPolyTime prepare U P := by
  have flatten : ComputableInPolyTime (fun rows : List Rows => rows.flatten) RRR RR := by
    exact (flatMapWithInput (f := fun (_ : List Rows) (r : Rows) => r)
      (id' (encIn := RRR)) (snd RRR RR)).of_enc_eq (fun _ => by simp only [List.flatMap_id'])
  let sharedTable := index_poly.comp (selectShared_poly.comp ((fst NN RRR).prod (flatten.comp (snd NN RRR))))
  exact sharedTable.prod ((map index_poly).comp (snd NN RRR))

theorem acceptsBoth_poly : ComputableInPolyTime acceptsBoth (encPair II S) B := by
  let X := encPair II S
  let c := (fst X E).fst'
  let e := snd X E
  exact allWithInput (test := fun (q : (Index × Index) × Site) t => q.1.1.contains t || q.1.2.contains t)
    (requirements_poly.comp (snd II S)) (bool_or' (contains c.fst' e) (contains c.snd' e))

theorem accepts_poly : ComputableInPolyTime accepts Q B := by
  let obj := snd P S
  let seed := obj.fst'
  let a := seed.fst'
  let b := seed.snd'.fst'
  let c := seed.snd'.snd'
  let d := obj.snd'.fst'
  have ordered : ComputableInPolyTime (fun q : Prepared × Site => increasingSeed q.2.1) Q B :=
    bool_and' (binary_lt' a b) (binary_lt' b c)
  let last := binary_lt' c d
  let stored := fst Q I
  let owner := (stored.fst'.fst'.prod (snd Q I)).prod stored.snd'
  have tested := anyWithInput (test := fun (q : Prepared × Site) i => acceptsBoth ((q.1.1,i),q.2))
    (fst P S).snd' (acceptsBoth_poly.comp owner)
  exact bool_and' (bool_and' ordered last) tested

theorem check_poly : ComputableInPolyTime check (encPair U S) B :=
  accepts_poly.comp ((prepare_poly.comp (fst U S)).prod (snd U S))

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Separator.SharedRows
