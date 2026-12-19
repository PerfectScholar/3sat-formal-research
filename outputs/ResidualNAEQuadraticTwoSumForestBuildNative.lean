import ResidualNAEQuadraticTwoSumForestAutoEntry
import ResidualNAEQuadraticTwoSumForestStorage
import ResidualNAEQuadraticTwoSumSparseLayoutNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Sparse (adjacency)

set_option maxHeartbeats 1020000
set_option maxRecDepth 15300
attribute [local irreducible] ComputableInPolyTime

private abbrev K := Match.keyCode
private abbrev Ks := Match.rosterCode
private abbrev W := Match.rowsCode
private abbrev L := Match.layoutCode
private abbrev U := encUnary
private abbrev P := programCode
private abbrev C := commandCode
private abbrev Base := List Coupling × Layout
private abbrev B := encPair W L
private abbrev StateCode := encPair Ks P

private def atIndex (p : Key) (xs : Program) (i : Nat) : Program :=
  if i < xs.length then xs.take (i+1) ++ [some p,none] ++ xs.drop (i+1) else xs

private theorem insert_at (p target : Key) (xs : Program) :
    atIndex p xs (xs.findIdx (· == some target)) = insertTokens p target xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (x == some target) with
    | true => simp [atIndex,List.findIdx_cons,insertTokens,h]
    | false =>
      simp only [List.findIdx_cons,insertTokens,h,Bool.false_eq_true,ite_false]
      rw [← ih]
      simp only [atIndex,List.length_cons,Nat.succ_lt_succ_iff]
      split <;> rfl

private abbrev Insert := (Key × Key) × Program
private abbrev InsertCode := encPair (encPair K K) P

private theorem splice_poly : ComputableInPolyTime (fun p : (Key × Program) × Nat => atIndex p.1.1 p.1.2 p.2)
    (encPair (encPair K P) U) P := by
  let env := fst (encPair K P) U
  let xs := env.snd'
  let i := snd (encPair K P) U
  let start := unary_add' i (const 1)
  let before := listTakeWithInput xs start
  let after := listDropWithInput xs start
  let inserted := listAppend' (listAppend' before (cons' ((optionSome K).comp env.fst') (const [none]))) after
  exact ((unary_lt' i ((length_list C).comp xs)).ite inserted xs).of_enc_eq (fun p => by simp [atIndex])

private theorem insert_poly : ComputableInPolyTime (fun p : Insert => insertTokens p.1.1 p.1.2 p.2) InsertCode P := by
  let xs := snd (encPair K K) P
  let env := fst InsertCode C
  let cmd := snd InsertCode C
  let expected := (optionSome K).comp env.fst'.snd'
  let index := findIdxWithInput (pred := fun (p : Insert) v => v == some p.1.2) xs (beq cmd expected)
  have job : ComputableInPolyTime (fun p : Insert => ((p.1.1,p.2),p.2.findIdx (· == some p.1.2)))
      InsertCode (encPair (encPair K P) U) := (((fst (encPair K K) P).fst').prod xs).prod index
  exact (ComputableInPolyTime.comp (encMid := encPair (encPair K P) U) splice_poly job).of_enc_eq
    (fun p => congrArg P (insert_at p.1.1 p.1.2 p.2).symm)

private abbrev StepInput := (Base × BuildState) × Key
private abbrev StepCode := encPair (encPair B StateCode) K

private theorem parent_poly : ComputableInPolyTime (fun p : StepInput =>
    ((p.1.2.1.find? (adjacency p.1.1.1 p.1.1.2 p.2)).getD (p.1.2.1.headD (0,0)))) StepCode K := by
  let src := (fst (encPair B StateCode) K).snd'.fst'
  let ctx := fst StepCode K
  let a := ctx.snd'
  let p := snd StepCode K
  let args := ctx.fst'.fst'.prod (a.prod p)
  let opt := findWithInput (test := fun (p : StepInput) q => adjacency p.1.1.1 p.1.1.2 p.2 q)
    src (Sparse.edge_read_poly.comp args)
  let backup := listHeadDWithInput src (const (0,0))
  refine (optionElimWithInput (body := fun (_ : StepInput) x => x) opt backup (snd StepCode K)).of_enc_eq ?_
  intro p
  cases p.1.2.1.find? (adjacency p.1.1.1 p.1.1.2 p.2) <;> rfl

private theorem extend_poly : ComputableInPolyTime (fun p : StepInput => extendCode (adjacency p.1.1.1 p.1.1.2) p.1.2 p.2)
    StepCode StateCode := by
  let env := fst (encPair B StateCode) K
  let p := snd (encPair B StateCode) K
  let old := env.snd'.fst'
  let new := cons' p old
  let hasRoot := unary_lt' (const 0) ((length_list K).comp old)
  let newOnly := cons' ((optionSome K).comp p) (const [])
  have job : ComputableInPolyTime (fun s : StepInput =>
    ((s.2,((s.1.2.1.find? (adjacency s.1.1.1 s.1.1.2 s.2)).getD (s.1.2.1.headD (0,0)))),s.1.2.2))
    StepCode InsertCode := (p.prod parent_poly).prod env.snd'.snd'
  let changed := ComputableInPolyTime.comp (encMid := InsertCode) insert_poly job
  refine (new.prod (hasRoot.ite changed newOnly)).of_enc_eq ?_
  intro p
  apply congrArg StateCode
  cases h : p.1.2.1 <;> simp [extendCode,parent,h]

private theorem insert_token {p target q : Key} {code : Program} (h : some q ∈ insertTokens p target code) :
    q = p ∨ some q ∈ code := by
  induction code with
  | nil => cases h
  | cons cmd code ih =>
    rw [insertTokens] at h
    split at h
    · simp only [List.mem_cons,Option.some.injEq,reduceCtorEq,false_or] at h
      exact h.elim (fun eq => .inr (List.mem_cons.mpr (.inl eq)))
        (fun more => more.elim Or.inl (fun mem => .inr (List.mem_cons_of_mem _ mem)))
    · exact (List.mem_cons.mp h).elim (fun eq => .inr (List.mem_cons.mpr (.inl eq)))
        (fun used => (ih used).elim Or.inl (fun mem => .inr (List.mem_cons_of_mem _ mem)))

private theorem build_token {g : Sparse.Adjacency} {ps : List Key} {q : Key}
    (h : some q ∈ (build g ps).2) : q ∈ ps := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    simp only [build_cons,extendCode,build_keys] at h
    cases ps with
    | nil => exact List.mem_singleton.mpr (Option.some.inj (List.mem_singleton.mp h))
    | cons r rs =>
      exact (insert_token h).elim (fun eq => List.mem_cons.mpr (.inl eq))
        (fun used => List.mem_cons_of_mem _ (ih used))

private def storage (n : Nat) : Nat := 2*(n*(2*n+1))+1+(2*n)*(2*(n+1)+1)

private theorem build_storage (g : Sparse.Adjacency) (all ps : List Key) (n : Nat) (sub : ps ⊆ all)
    (len : ps.length ≤ all.length) (size : (Ks all).length ≤ n) :
    (StateCode (build g ps)).length ≤ storage n := by
  have count := len.trans ((SizedListEncoding.length_le (encA := K) all).trans size)
  have key (q : Key) (h : q ∈ ps) : (K q).length ≤ n :=
    (length_le_encList_of_mem K (sub h)).trans size
  have roster : (Ks (build g ps).1).length ≤ n*(2*n+1) := by
    rw [build_keys]
    exact (length_encList_le K ps key).trans (Nat.mul_le_mul_right _ count)
  have tok (o : Option Key) (h : o ∈ (build g ps).2) : (C o).length ≤ n+1 := by
    cases o with
    | none => simp [encOption_none]
    | some q =>
      change ((encOption K) (some q)).length ≤ _
      rw [encOption_some,List.length_cons]
      exact Nat.add_le_add_right (key q (build_token h)) _
  have bytes : (P (build g ps).2).length ≤ (2*n)*(2*(n+1)+1) := (length_encList_le C (build g ps).2 tok).trans
    (Nat.mul_le_mul_right _ ((build_length g ps).trans (Nat.mul_le_mul_left _ count)))
  rw [length_encPair,storage]
  omega

private theorem size_poly : PolyBounded (fun p : Match.Candidate => (Match.candidateCode p).length)
    (fun p => storage (Match.candidateCode p).length) := by
  let n : PolyBounded (fun p : Match.Candidate => (Match.candidateCode p).length)
      (fun p => (Match.candidateCode p).length) := PolyBounded.self
  let twice := (PolyBounded.const 2).mul n
  let roster := n.mul (twice.add (.const 1))
  let code := twice.mul (((PolyBounded.const 2).mul (n.add (.const 1))).add (.const 1))
  exact (((PolyBounded.const 2).mul roster).add (.const 1)).add code

private def config (p : Match.Candidate) : Base := (p.1.1,p.2)

private theorem prefix_storage (p : Match.Candidate) (i : Nat) (_ : i ≤ p.1.2.reverse.length) :
    (StateCode ((p.1.2.reverse.take i).foldl (extendCode (adjacency (config p).1 (config p).2)) ([],[]))).length ≤
      storage (Match.candidateCode p).length := by
  let rest := p.1.2.reverse.take i
  have segment := List.take_prefix i p.1.2.reverse
  have sub : rest.reverse ⊆ p.1.2 := fun _ hp => List.mem_reverse.mp (segment.subset (List.mem_reverse.mp hp))
  have len : rest.reverse.length ≤ p.1.2.length := by
    simpa only [List.length_reverse] using segment.length_le
  have size := (length_le_encPair_right W Ks p.1).trans (length_le_encPair_left Match.sourceCode L p)
  have bound := build_storage (adjacency p.1.1 p.2) p.1.2 rest.reverse _ sub len size
  simpa only [build,List.reverse_reverse,rest,config] using bound

theorem synthesize_poly : ComputableInPolyTime (fun p : Match.Candidate => synthesize (adjacency p.1.1 p.2) p.1.2)
    Match.candidateCode P := by
  have cfg : ComputableInPolyTime config Match.candidateCode B :=
    (fst Match.sourceCode L).fst'.prod (snd Match.sourceCode L)
  have xs : ComputableInPolyTime (fun p : Match.Candidate => p.1.2.reverse) Match.candidateCode Ks :=
    listReverseWithInput (fst Match.sourceCode L).snd'
  have machine := foldlWith (encIn := Match.candidateCode) (encA := K) (encL := Ks) (encP := B) (encB := StateCode)
    (par := config) (list := fun p : Match.Candidate => p.1.2.reverse) (init := fun _ => ([],[]))
    (step := fun p => extendCode (adjacency p.1 p.2)) cfg xs (const ([],[])) extend_poly size_poly prefix_storage
  exact (machine.snd').of_enc_eq (fun _ => rfl)

#print axioms synthesize_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
