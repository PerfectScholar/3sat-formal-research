import ResidualTernarySharedControls
import ResidualUnatePhaseWidthNative
import ResidualPhaseRelativeBorderPortChainTables

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.Unate (flip consistent consistent_poly)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev P := encPair B (encPair B B)
private abbrev T := encPair L (encPair L L)
private abbrev R := encPair T (encPair N B)
abbrev encInput := encList R

private theorem demands_poly : ComputableInPolyTime (fun p : Triple × Point => demands p.1 p.2)
    (encPair T P) C := by
  let t := fst T P
  let p := snd T P
  let x := t.fst'.fst'.prod (beq t.fst'.snd' p.fst')
  let y := t.snd'.fst'.fst'.prod (beq t.snd'.fst'.snd' p.snd'.fst')
  let z := t.snd'.snd'.fst'.prod (beq t.snd'.snd'.snd' p.snd'.snd')
  exact cons' x (cons' y (cons' z (const ([] : Clause Nat))))

private theorem allowed_poly : ComputableInPolyTime (fun p : Point × Bool => allowed p.1 p.2)
    (encPair P B) B := by
  let p := fst P B
  let x := p.fst'
  let y := p.snd'.fst'
  let z := p.snd'.snd'
  exact (snd P B).ite (bool_or' z x) (bool_and' y (bool_or' z (bool_not.comp x)))

private theorem force_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Point × Bool => force p.1 p.2 bit) (encPair P B) B := by
  let twist := snd P B
  let phase (q : Bool) := bool_xor.comp ((const (encOut := B) q).prod twist)
  let test (q : Bool) := allowed_poly.comp ((fst P B).prod (phase q))
  exact bool_and' (test bit) (bool_not.comp (test (!bit)))

theorem pairRisk_poly : ComputableInPolyTime (fun p : Row × Row => pairRisk p.1 p.2) (encPair R R) B := by
  let rows := encPair R R
  let outer := encPair rows P
  let both := fst outer P
  let left := both.fst'.fst'
  let right := both.fst'.snd'
  let p := both.snd'
  let q := snd outer P
  have testLeft := force_poly false |>.comp (p.prod left.snd'.snd')
  have testRight := force_poly true |>.comp (q.prod right.snd'.snd')
  have pinsLeft := demands_poly.comp (left.fst'.prod p)
  have pinsRight := demands_poly.comp (right.fst'.prod q)
  have test := bool_and' (bool_and' testLeft testRight) (consistent_poly.comp (listAppend' pinsLeft pinsRight))
  have inner := anyWithInput (test := fun (v : (Row × Row) × Point) (q : Point) =>
    force v.2 v.1.1.2.2 false && force q v.1.2.2.2 true &&
      consistent (demands v.1.1.1 v.2 ++ demands v.1.2.1 q)) (const (encIn := outer) points) test
  exact anyWithInput (test := fun (v : Row × Row) p => points.any fun q =>
    force p v.1.2.2 false && force q v.2.2.2 true &&
      consistent (demands v.1.1 p ++ demands v.2.1 q)) (const (encIn := rows) points) inner

theorem safe_poly : ComputableInPolyTime safe encInput B := by
  let input := encPair encInput R
  let l := (fst input R).snd'
  let r := snd input R
  have gate := bool_or' (bne l.snd'.fst' r.snd'.fst') (bool_not.comp (pairRisk_poly.comp (l.prod r)))
  have row := allWithInput (test := fun (p : Input × Row) s => (p.2.2.1 != s.2.1) || !(pairRisk p.2 s))
    (fst encInput R) gate
  exact allWithInput (test := fun (f : Input) r => f.all fun s => (r.2.1 != s.2.1) || !(pairRisk r s)) id' row

def lookup (w : List Bool) (i : Nat) : Bool :=
  w.zipIdx.any fun p => (i == p.2) && p.1

theorem lookup_generated (control : Nat → Bool) {i k : Nat} (inside : i < k) :
    lookup ((List.range k).map control) i = control i := by
  apply Bool.eq_iff_iff.mpr
  simp only [lookup,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨b,j⟩,hb,eq,on⟩
    dsimp at eq on
    subst j
    obtain ⟨hi,read⟩ := List.mem_zipIdx' hb
    have value' : b = control i := by simpa using read
    exact value' ▸ on
  · intro on
    have hi : i < (((List.range k).map control).zipIdx).length := by simpa using inside
    refine ⟨(control i,i),?_,rfl,on⟩
    simpa using List.getElem_mem hi

def within (k : Nat) (f : Input) : Bool := f.all fun r => decide (r.2.1 < k)

theorem within_iff (k : Nat) (f : Input) : within k f = true ↔ ∀ r ∈ f, r.2.1 < k := by
  simp [within,List.all_eq_true]

def decideWords (k : Nat) (f : Input) : Bool :=
  (bitWords k).any fun w => TwoSAT.solve (specialize f (lookup w))

theorem words_exact (k : Nat) (f : Input) (fits : within k f = true) :
    decideWords k f = true ↔ ∃ a control, (specialize f control).eval a = true := by
  simp only [decideWords,List.any_eq_true,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  constructor
  · rintro ⟨w,_,_,a,ha⟩
    exact ⟨a,lookup w,ha⟩
  · rintro ⟨a,control,ha⟩
    let w := (List.range k).map control
    refine ⟨w,(mem_bitWords _ _).mpr (by simp [w]),specialize_width _ _,a,(specialize_exact ..).mpr ?_⟩
    intro r hr
    have eq := lookup_generated control ((within_iff ..).mp fits r hr)
    change allowed (value a r.1) (lookup w r.2.1 ^^ r.2.2) = true
    rw [eq]
    exact (specialize_exact ..).mp ha r hr

def decideGrouped (k : Nat) (f : Input) : Option Bool :=
  if safe f && within k f then some (decideWords k f) else none

theorem decideGrouped_exact (k : Nat) (f : Input) {b : Bool} (answer : decideGrouped k f = some b) :
    b = true ↔ (source f).Satisfiable := by
  have guard : (safe f && within k f) = true := by
    by_contra no
    rw [decideGrouped,ite_eq_right no] at answer
    cases answer
  obtain ⟨clear,fits⟩ := Bool.and_eq_true_iff.mp guard
  have result : decideWords k f = b := by
    rw [decideGrouped,ite_eq_left guard] at answer
    exact Option.some.inj answer
  rw [← result,words_exact k f fits]
  exact exists_congr fun a => safe_projection f clear a

private abbrev W := encList B
private abbrev I := encPair W N

private theorem lookup_poly : ComputableInPolyTime (fun p : List Bool × Nat => lookup p.1 p.2) I B := by
  let entry := encPair B encUnary
  let base := fst I entry
  let row := snd I entry
  let hit := beq base.snd' (unary_to_binary.comp row.snd')
  exact anyWithInput (test := fun (p : List Bool × Nat) v => (p.2 == v.2) && v.1)
    ((zipIdx B).comp (fst W N)) (bool_and' hit row.fst')

private theorem specializeRow_poly :
    ComputableInPolyTime (fun p : Row × Bool => specializeRow p.1 p.2) (encPair R B) F := by
  let r := fst R B
  let bit := bool_xor.comp ((snd R B).prod r.snd'.snd')
  let t := r.fst'
  let x := t.fst'
  let y := t.snd'.fst'
  let z := t.snd'.snd'
  let notX := x.fst'.prod (bool_not.comp x.snd')
  let empty := const (encIn := encPair R B) (encOut := C) ([] : Clause Nat)
  let stop := const (encIn := encPair R B) (encOut := F) ([] : CNF Nat)
  exact bit.ite (cons' (cons' z (cons' x empty)) stop)
    (cons' (cons' y empty) (cons' (cons' z (cons' notX empty)) stop))

theorem specialize_poly : ComputableInPolyTime (fun p : Input × List Bool => specialize p.1 (lookup p.2))
    (encPair encInput W) F := by
  let data := encPair encInput W
  let base := fst data R
  let row := snd data R
  have bit := lookup_poly.comp (base.snd'.prod row.snd'.fst')
  exact flatMapWithInput (f := fun (p : Input × List Bool) r => specializeRow r (lookup p.2 r.2.1))
    (fst encInput W) (specializeRow_poly.comp (row.prod bit))

theorem decideWords_poly (k : Nat) : ComputableInPolyTime (decideWords k) encInput B :=
  anyWithInput (test := fun (f : Input) w => TwoSAT.solve (specialize f (lookup w))) (const (encIn := encInput) (bitWords k))
    (TwoSAT.computableInPolyTime_solve.comp specialize_poly)

theorem decideGrouped_poly (k : Nat) : ComputableInPolyTime (decideGrouped k) encInput (encOption B) := by
  have test := binary_lt' (snd T (encPair N B)).fst' (const k)
  have bound : ComputableInPolyTime (within k) encInput B := by
    exact (allWithInput (test := fun (_ : Input) r => decide (r.2.1 < k)) id'
      (test.comp (snd encInput R))).of_enc_eq (fun _ => rfl)
  exact (bool_and' safe_poly bound).ite ((optionSome B).comp (decideWords_poly k)) (const none)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared
