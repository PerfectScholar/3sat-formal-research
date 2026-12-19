import ResidualNAEQuadraticTwoSumSparseOrderStorage
import ResidualNAEQuadraticTwoSumSparseLayoutNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev Ss := Match.sidesCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev Cfg := List Coupling × Layout
private abbrev D := encPair W L
private abbrev T := encPair D scanCode
private abbrev Z := encOption K
private abbrev Turn := (Cfg × Scan) × Key
private abbrev TurnCode := encPair T K

private abbrev Query := (Cfg × List Key) × Option Key
private abbrev QueryCode := encPair (encPair D Ks) Z

private theorem pick_poly : ComputableInPolyTime (fun p : Query =>
    pick (adjacency p.1.1.1 p.1.1.2) p.1.2 p.2) QueryCode Z := by
  let A := encPair QueryCode K
  let testEnv := fst A K
  let testArgs := testEnv.fst'.fst'.fst'.prod (testEnv.snd'.prod (snd A K))
  have test : ComputableInPolyTime (fun p : (Query × Key) × Key =>
    adjacency p.1.1.1.1.1 p.1.1.1.1.2 p.1.2 p.2) (encPair A K) encBool :=
    (edge_read_poly.comp testArgs).of_enc_eq (fun _ => rfl)
  have scan := findWithInput (test := fun (p : Query × Key) (q : Key) =>
    adjacency p.1.1.1.1 p.1.1.1.2 p.2 q) (fst QueryCode K).fst'.snd' test
  exact (optionElimWithInput (body := fun (p : Query) (k : Key) =>
    p.1.2.find? (adjacency p.1.1.1 p.1.1.2 k)) (snd (encPair D Ks) Z) (const none) scan).of_enc_eq
    (fun p => by cases p.2 <;> rfl)

private def fromRoot (p : Cfg × Scan) (root : Key) : Scan :=
  let s := p.2
  let g := adjacency p.1.1 p.1.2
  (pick g s.2.1 s.1.head?).elim
    ((pick g s.2.1 s.1.getLast?).elim ([root],s.2.1.tail,s.1::s.2.2)
      (fun q => (s.1++[q],s.2.1.erase q,s.2.2)))
    (fun q => (q::s.1,s.2.1.erase q,s.2.2))

private theorem advance_poly : ComputableInPolyTime (fun p : Turn => fromRoot p.1 p.2)
    TurnCode scanCode := by
  let base := fst T K
  let src := base.snd'
  let env := base.fst'.prod src.snd'.fst'
  let first := listHead?WithInput src.fst'
  have last : ComputableInPolyTime (fun p : Turn => p.1.2.1.getLast?) TurnCode Z :=
    (listHead?WithInput (listReverseWithInput src.fst')).of_enc_eq
      (fun p => congrArg Z (List.head?_reverse (l := p.1.2.1)).symm)
  let left := pick_poly.comp (env.prod first)
  let right := pick_poly.comp (env.prod last)
  let root := snd T K
  let single := cons' root (const (encOut := Ks) [])
  let reset := single.prod (((listTail K).comp src.snd'.fst').prod (cons' src.fst' src.snd'.snd'))
  let old := (fst TurnCode K).fst'.snd'
  let key := snd TurnCode K
  let remaining := RootDebit.erase_poly.comp (old.snd'.fst'.prod key)
  let rest := remaining.prod old.snd'.snd'
  let prepend := (cons' key old.fst').prod rest
  let append := (listAppend' old.fst' (cons' key (const (encOut := Ks) []))).prod rest
  have rear := optionElimWithInput (body := fun (p : Turn) (q : Key) =>
    (p.1.2.1++[q],p.1.2.2.1.erase q,p.1.2.2.2)) right reset append
  exact optionElimWithInput (body := fun (p : Turn) (q : Key) =>
    (q::p.1.2.1,p.1.2.2.1.erase q,p.1.2.2.2)) left rear prepend

theorem step_poly : ComputableInPolyTime (fun p : Cfg × Scan =>
    step (adjacency p.1.1 p.1.2) p.2) T scanCode := by
  let s := snd D scanCode
  let root := listHead?WithInput s.snd'.fst'
  refine (optionElimWithInput (body := fromRoot) root s advance_poly).of_enc_eq ?_
  intro p
  apply congrArg scanCode
  cases h : p.2.2.1 with
  | nil => simp [step,h]
  | cons a as =>
    simp only [step,fromRoot,h,List.head?_cons,List.tail_cons,Option.elim_some]
    cases pick (adjacency p.1.1 p.1.2) (a::as) p.2.1.head? <;>
      cases pick (adjacency p.1.1 p.1.2) (a::as) p.2.1.getLast? <;> rfl

private theorem start_poly : ComputableInPolyTime start Ks scanCode := by
  let first := listTakeWithInput (id' (encIn := Ks)) (const (encOut := encUnary) 1)
  refine (first.prod ((listTail K).prod (const (encOut := Ss) []))).of_enc_eq ?_
  intro p
  cases p <;> rfl

theorem run_poly : ComputableInPolyTime (fun p : Match.Candidate =>
    run (adjacency p.1.1 p.2) p.1.2) Match.candidateCode scanCode := by
  let R := Match.candidateCode
  let n : PolyBounded (fun p : Match.Candidate => (R p).length) (fun p => (R p).length) := PolyBounded.self
  let width := n.mul (((PolyBounded.const 2).mul n).add (.const 1))
  let blocks := n.mul (((PolyBounded.const 2).mul width).add (.const 1))
  have storage : PolyBounded (fun p : Match.Candidate => (R p).length) (fun p => storageCap (R p).length) :=
    (((PolyBounded.const 4).mul width).add (.const 2)).add blocks
  let cfg := (fst Match.sourceCode L).fst'.prod (snd Match.sourceCode L)
  let ps := (fst Match.sourceCode L).snd'
  let count := (length_list K).comp ps
  refine iterateWith (par := fun p : Match.Candidate => (p.1.1,p.2))
    (step := fun p s => step (adjacency p.1 p.2) s) cfg count (start_poly.comp ps) step_poly storage ?_
  intro p i hi
  have src : (Ks p.1.2).length ≤ (R p).length :=
    (length_le_encPair_right W Ks p.1).trans (length_le_encPair_left Match.sourceCode L p)
  have len : p.1.2.length ≤ (R p).length :=
    (SizedListEncoding.length_le (encA := K) p.1.2).trans src
  exact scan_storage (adjacency p.1.1 p.2) p.1.2 i _ (hi.trans len) src

theorem order_poly : ComputableInPolyTime (fun p : Match.Candidate =>
    order (adjacency p.1.1 p.2) p.1.2) Match.candidateCode Ss :=
  cons' run_poly.fst' run_poly.snd'.snd'

#print axioms step_poly
#print axioms run_poly
#print axioms order_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
