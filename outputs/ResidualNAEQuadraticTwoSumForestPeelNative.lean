import ResidualNAEQuadraticTwoSumForestPeelOrder
import ResidualNAEQuadraticTwoSumSparseLayoutNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Sparse (adjacency)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev E := encPair K K
private abbrev Q := encPair Ks Ks
private abbrev Base := List Coupling × Layout
private abbrev B := encPair W L
private abbrev Read := (Base × List Key) × Key
private abbrev D := encPair B Ks
private abbrev R := encPair D K
private abbrev T := encPair B Q

private theorem neighbours_poly : ComputableInPolyTime (fun p : Read =>
    neighbours (adjacency p.1.1.1 p.1.1.2) p.1.2 p.2) R Ks := by
  let env := fst R K
  let key := snd R K
  let data := env.fst'.fst'.prod (env.snd'.prod key)
  let active := Sparse.edge_read_poly.comp data
  let nonself := bool_not.comp (beq key env.snd')
  exact filterWithInput (test := fun (p : Read) (q : Key) => (q != p.2) && adjacency p.1.1.1 p.1.1.2 p.2 q)
    (fst D K).snd' (bool_and' nonself active)

private theorem next_tip_poly : ComputableInPolyTime (fun p : Base × List Key =>
    nextTip (adjacency p.1.1 p.1.2) p.2) D (encOption K) := by
  let size := (length_list K).comp neighbours_poly
  exact findWithInput (test := fun (p : Base × List Key) (q : Key) =>
    decide ((neighbours (adjacency p.1.1 p.1.2) p.2 q).length ≤ 1)) (snd B Ks) (unary_le' size (const 1))

private theorem peel_step_poly : ComputableInPolyTime (fun p : Base × Cursor => peelStep (adjacency p.1.1 p.1.2) p.2) T Q := by
  let cfg := fst B Q
  let st := snd B Q
  let choice := next_tip_poly.comp (cfg.prod st.fst')
  let source := (fst T K).snd'
  let winner := snd T K
  let erase := RootDebit.erase_poly.comp (source.fst'.prod winner)
  let record := cons' winner source.snd'
  exact optionElimWithInput (body := fun (p : Base × Cursor) q => (p.2.1.erase q,q::p.2.2)) choice st (erase.prod record)

private theorem cursor_storage (g : Sparse.Adjacency) (ps : List Key) (i n : Nat) (cap : (Ks ps).length ≤ n) :
    (Q ((peelStep g)^[i] (ps,[]))).length ≤ 3*(n*(2*n+1))+1 := by
  let s := (peelStep g)^[i] (ps,[])
  have perm : (s.2.reverse++s.1).Perm ps := (peel_trace g ps i).perm
  have size : (s.2.reverse++s.1).length ≤ n := perm.length_eq.le.trans
    ((SizedListEncoding.length_le (encA := K) ps).trans cap)
  have width (xs : List Key) (len : xs.length ≤ n) (sub : xs ⊆ ps) : (Ks xs).length ≤ n*(2*n+1) :=
    (length_encList_le K xs (fun p hp => (length_le_encList_of_mem K (sub hp)).trans cap)).trans
      (Nat.mul_le_mul_right _ len)
  have live : s.1.length ≤ n := by simp only [List.length_append,List.length_reverse] at size; omega
  have old : s.2.length ≤ n := by simp only [List.length_append,List.length_reverse] at size; omega
  have first := width s.1 live (fun _ h => perm.subset (List.mem_append_right _ h))
  have second := width s.2 old (fun _ h => perm.subset (List.mem_append_left _ (List.mem_reverse.mpr h)))
  change (Q s).length ≤ _
  rw [length_encPair]
  omega

private theorem peel_poly : ComputableInPolyTime (fun p : Match.Candidate =>
    peel (adjacency p.1.1 p.2) p.1.2) Match.candidateCode Q := by
  let C := Match.candidateCode
  let n : PolyBounded (fun p : Match.Candidate => (C p).length) (fun p => (C p).length) := PolyBounded.self
  have storage : PolyBounded (fun p : Match.Candidate => (C p).length)
      (fun p => 3*((C p).length*(2*(C p).length+1))+1) :=
    ((PolyBounded.const 3).mul (n.mul (((PolyBounded.const 2).mul n).add (.const 1)))).add (.const 1)
  let data := (fst Match.sourceCode L).fst'.prod (snd Match.sourceCode L)
  let ps := (fst Match.sourceCode L).snd'
  let rounds := (length_list K).comp ps
  refine iterateWith (par := fun p : Match.Candidate => (p.1.1,p.2))
    (step := fun (p : Base) s => peelStep (adjacency p.1 p.2) s)
    data rounds (ps.prod (const (encOut := Ks) [])) peel_step_poly storage ?_
  intro p i _
  exact cursor_storage (adjacency p.1.1 p.2) p.1.2 i _
    ((length_le_encPair_right W Ks p.1).trans (length_le_encPair_left Match.sourceCode L p))

private theorem finish_poly : ComputableInPolyTime (fun s : Cursor =>
    if s.1.isEmpty then some s.2.reverse else none) Q (encOption Ks) := by
  let zero := beq ((length_list K).comp (fst Ks Ks)) (const (encOut := encUnary) 0)
  let answer := (optionSome Ks).comp (listReverseWithInput (snd Ks Ks))
  refine (zero.ite answer (const none)).of_enc_eq ?_
  rintro ⟨ps,done⟩
  cases ps <;> rfl

theorem peel_order_poly : ComputableInPolyTime (fun p : Match.Candidate =>
    peelOrder (adjacency p.1.1 p.2) p.1.2) Match.candidateCode (encOption Ks) :=
  finish_poly.comp peel_poly

#print axioms peel_order_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
