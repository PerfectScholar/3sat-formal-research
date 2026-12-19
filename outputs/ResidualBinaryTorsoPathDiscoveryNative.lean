import ResidualBinaryTorsoPathDiscovery

namespace CanonicalResidual.BinaryTorsoPath.Discovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encList encNat
private abbrev KS := encList K
private abbrev E := encPair encNat encNat
private abbrev TS := encList encTriple
private abbrev W := encPair encNat (encPair KS TS)
private abbrev Z := encPair KS E
private abbrev F := encPair encCNF KS

set_option maxHeartbeats 1150000

private theorem fullKey_poly : ComputableInPolyTime fullKey K encBool :=
  bool_and' (beq (length_list encNat) (const 3)) (decide_nodup (id' (encIn := K)))

theorem rawKeys_poly : ComputableInPolyTime rawKeys encCNF KS :=
  filterWithInput (test := fun (_ : CNF Nat) k => fullKey k)
    (map (map (fst encNat encBool))) (fullKey_poly.comp (snd encCNF K))

private theorem rowFits_poly :
    ComputableInPolyTime (fun q : Triple × Clause Nat => rowFits q.1 q.2)
      (encPair encTriple R) encBool := by
  let t := (fst (encPair encTriple R) L).fst'
  let v := (snd (encPair encTriple R) L).fst'
  apply (allWithInput (test := fun (q : Triple × Clause Nat) (l : Literal Nat) =>
    (l.1 == q.1.1) || (l.1 == q.1.2.1) || (l.1 == q.1.2.2)) (snd encTriple R)
    (bool_or' (bool_or' (beq v t.fst') (beq v t.snd'.fst')) (beq v t.snd'.snd'))).of_enc_eq
  intro q
  simp only [rowFits,fits,rows,List.all_cons,List.all_nil,Bool.and_true,left,mid,right]

theorem attach_poly :
    ComputableInPolyTime (fun q : CNF Nat × Triple => attach q.1 q.2)
      (encPair encCNF encTriple) encCell := by
  let enc := encPair encCNF encTriple
  let keep := rowFits_poly.comp ((fst enc R).snd'.prod (snd enc R))
  exact (snd encCNF encTriple).prod
    (filterWithInput (test := fun (q : CNF Nat × Triple) r => rowFits q.2 r) (fst encCNF encTriple) keep)

private theorem pending_poly :
    ComputableInPolyTime (fun q : Nat × Keys => pending q.1 q.2) (encPair encNat KS) KS :=
  filterWithInput (test := fun (q : Nat × Keys) (k : Key) => !(k.contains q.1)) (snd encNat KS)
    (bool_not.comp (contains (snd (encPair encNat KS) K) (fst (encPair encNat KS) K).fst'))

private theorem nextPort_poly :
    ComputableInPolyTime (fun q : Nat × Keys × Key => nextPort q.1 q.2.1 q.2.2)
      (encPair encNat (encPair KS K)) encNat := by
  let enc := encPair encNat (encPair KS K)
  have visited : ComputableInPolyTime (fun q : (Nat × Keys × Key) × Nat =>
      q.1.2.1.any (fun k => k.contains q.2)) (encPair enc encNat) encBool := by
    let arg := fst (encPair enc encNat) K
    exact anyWithInput (test := fun q k => k.contains q.2) (fst enc encNat).snd'.fst'
      (contains (snd (encPair enc encNat) K) arg.snd')
  have find := findWithInput (test := fun q v => q.2.1.any (fun s => s.contains v))
    (snd encNat (encPair KS K)).snd' visited
  exact optionGetDWithInput find (fst encNat (encPair KS K))

private theorem privatePort_poly :
    ComputableInPolyTime (fun q : Ports × Key => privatePort q.1.1 q.1.2 q.2)
      (encPair E K) encNat := by
  let p := (fst (encPair E K) encNat).fst'
  let v := snd (encPair E K) encNat
  have test := bool_and' (bool_not.comp (beq v p.fst')) (bool_not.comp (beq v p.snd'))
  have find := findWithInput (test := fun (q : Ports × Key) v => v != q.1.1 && v != q.1.2)
    (snd E K) test
  exact optionGetDWithInput find (fst E K).fst'

private theorem consume_poly :
    ComputableInPolyTime (fun q : (Nat × Walk) × Key => consume q.1.1 q.1.2 q.2)
      (encPair (encPair encNat W) K) W := by
  let args := fst (encPair encNat W) K
  let k := snd (encPair encNat W) K
  let incoming := args.snd'.fst'
  let acc := args.snd'.snd'.snd'
  have remaining := pending_poly.comp (incoming.prod args.snd'.snd'.fst')
  have next := nextPort_poly.comp (args.fst'.prod (remaining.prod k))
  have privateName := privatePort_poly.comp ((incoming.prod next).prod k)
  have bag := incoming.prod (privateName.prod next)
  exact next.prod (remaining.prod (cons' bag acc))

section
attribute [local irreducible] ComputableInPolyTime encPair encList

theorem step_poly :
    ComputableInPolyTime (fun q : Nat × Walk => step q.1 q.2) (encPair encNat W) W := by
  let arg := fst (encPair encNat W) K
  let k := snd (encPair encNat W) K
  have candidate := findWithInput (test := fun (q : Nat × Walk) (k : Key) => k.contains q.2.1)
    (snd encNat W).snd'.fst'
    (contains k arg.snd'.fst')
  exact optionElimWithInput (body := fun (q : Nat × Walk) k => consume q.1 q.2 k)
    candidate (snd encNat W) consume_poly

end

private def bounded (x : Keys × Ports) (i : Nat) (s : Walk) : Prop :=
  let n := (Z x).length
  s.2.1.Sublist x.1 ∧ (encNat s.1).length ≤ n ∧ s.2.2.length ≤ i ∧
    ∀ t ∈ s.2.2,(encTriple t).length ≤ 5*n+2

private theorem found_size {k : Key} {p : Nat → Bool} (n : Nat) {fallback : Nat}
    (hk : (K k).length ≤ n) (hf : (encNat fallback).length ≤ n) :
    (encNat ((k.find? p).getD fallback)).length ≤ n := by
  cases h : k.find? p with
  | none => exact hf
  | some x => exact (length_le_encList_of_mem encNat (List.mem_of_find?_eq_some h)).trans hk

private theorem bounded_step (x : Keys × Ports) (i : Nat) (s : Walk) (h : bounded x i s) :
    bounded x (i+1) (step x.2.2 s) := by
  rcases h with ⟨pendingSub,currentSize,count,recordSize⟩
  let n := (Z x).length
  change (encNat s.1).length ≤ n at currentSize
  have lastSize : (encNat x.2.2).length ≤ n :=
    (length_le_encPair_right encNat encNat x.2).trans (length_le_encPair_right KS E x)
  unfold step
  cases pick : List.find? (fun k : Key => k.contains s.1) s.2.1 with
  | none =>
    change bounded x (i+1) s
    exact ⟨pendingSub,currentSize,count.trans (Nat.le_succ i),recordSize⟩
  | some k =>
    have avail := pendingSub.subset (List.mem_of_find?_eq_some pick)
    have kSize : (K k).length ≤ n :=
      (length_le_encList_of_mem K avail).trans (length_le_encPair_left KS E x)
    let rest := pending s.1 s.2.1
    let next := nextPort x.2.2 rest k
    have nextSize : (encNat next).length ≤ n := found_size n kSize lastSize
    have privateSize : (encNat (privatePort s.1 next k)).length ≤ n := found_size n kSize currentSize
    change bounded x (i+1) (next,rest,(s.1,privatePort s.1 next k,next) :: s.2.2)
    refine ⟨List.filter_sublist.trans pendingSub,nextSize,by simpa using Nat.succ_le_succ count,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · change (encTriple (s.1,privatePort s.1 next k,next)).length ≤ 5*n+2
      simp only [encTriple,length_encPair]
      omega
    · exact recordSize t ht

private theorem state_size (x : Keys × Ports) (i : Nat) (s : Walk) (h : bounded x i s)
    (hi : i ≤ x.1.length) :
    (W s).length ≤ 4*(Z x).length+2 + (Z x).length*(10*(Z x).length+5) := by
  let n := (Z x).length
  rcases h with ⟨remaining,current,count,stored⟩
  change (encNat s.1).length ≤ n at current
  have raw : (KS x.1).length ≤ n := length_le_encPair_left KS E x
  have kept : (KS s.2.1).length ≤ n := (length_encList_sublist K remaining).trans raw
  have maxSteps : x.1.length ≤ n := (SizedListEncoding.length_le (encA := K) (encL := KS) x.1).trans raw
  have size := length_encList_le encTriple s.2.2 stored
  have ran : s.2.2.length ≤ n := count.trans (hi.trans maxSteps)
  have records : (TS s.2.2).length ≤ n*(10*n+5) := size.trans (by
    rw [show 2*(5*n+2)+1 = 10*n+5 by omega]
    exact Nat.mul_le_mul_right _ ran)
  change (W s).length ≤ 4*n+2 + n*(10*n+5)
  simp only [W,length_encPair]
  omega

theorem trace_poly :
    ComputableInPolyTime (fun q : Keys × Ports => trace q.1 q.2) Z TS := by
  let par := (snd KS E).snd'
  let total := (length_list K).comp (fst KS E)
  have init := (snd KS E).fst'.prod ((fst KS E).prod (const [] (encOut := TS)))
  have found := iterateWith_spec par total init step_poly bounded
    (fun x => ⟨List.Sublist.refl _,(length_le_encPair_left encNat encNat x.2).trans
      (length_le_encPair_right KS E x),Nat.le_refl 0,by simp⟩)
    (fun x i s _ h => bounded_step x i s h)
    ((((PolyBounded.const 4).mul PolyBounded.self).add (.const 2)).add
      (PolyBounded.self.mul (((PolyBounded.const 10).mul PolyBounded.self).add (.const 5))))
    (fun x i s hi h => state_size x i s h hi)
  exact (listReverse encTriple).comp found.1.snd'.snd'

theorem ends_poly : ComputableInPolyTime ends KS (encList E) := by
  let ns := (AutarkyProfile.dedup_poly encNat).comp
    (cons' (const 0) (flatten encNat))
  have second : ComputableInPolyTime (fun q : Keys × Nat => (endpointNames q.1).map fun b => (q.2,b))
      (encPair KS encNat) (encList E) := by
    let arg := fst (encPair KS encNat) encNat
    exact mapWithInput (f := fun q b => (q.2,b)) (ns.comp (fst KS encNat))
      (arg.snd'.prod (snd (encPair KS encNat) encNat))
  exact flatMapWithInput (f := fun x a => (endpointNames x).map fun b => (a,b)) ns second

theorem propose_poly :
    ComputableInPolyTime (fun q : (CNF Nat × Keys) × Ports => propose q.1.1 q.1.2 q.2)
      (encPair F E) (encOption encBool) := by
  let x := fst F E
  let e := snd F E
  let t := trace_poly.comp (x.snd'.prod e)
  let bagInput := fst (encPair F E) encTriple
  have bags := mapWithInput (f := fun (q : (CNF Nat × Keys) × Ports) t => attach q.1.1 t)
    t (attach_poly.comp (bagInput.fst'.fst'.prod (snd (encPair F E) encTriple)))
  exact solve_poly.comp (x.fst'.prod (e.fst'.prod (e.snd'.prod bags)))

private theorem find_bind {B C : Type} (xs : List B) (f : B → Option C) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) := by
  let test := fun (p : CNF Nat × Keys) e => propose p.1 p.2 e
  have first := findWithInput (test := fun p e => (test p e).isSome)
    (ends_poly.comp (snd encCNF KS)) (optionIsSome propose_poly)
  have result := optionElimWithInput (body := test) first (const none) propose_poly
  apply (result.comp (id'.prod rawKeys_poly)).of_enc_eq
  intro f
  change (encOption encBool) ((ends (rawKeys f)).findSome? (propose f (rawKeys f))) =
    (encOption encBool) (((ends (rawKeys f)).find? fun a =>
      (propose f (rawKeys f) a).isSome).elim none (propose f (rawKeys f)))
  rw [← find_bind]
  cases ((ends (rawKeys f)).find? (fun a => (propose f (rawKeys f) a).isSome)) <;> rfl

end CanonicalResidual.BinaryTorsoPath.Discovery
