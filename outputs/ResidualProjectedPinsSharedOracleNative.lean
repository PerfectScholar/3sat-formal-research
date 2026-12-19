import ResidualProjectedPinsSharedOracle

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle encRows precedes_poly)

abbrev encRequest := encPair encOracle encUnary

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := encPair N B
private abbrev P := encPins
private abbrev V := encList N
private abbrev A := encCandidates
private abbrev R := encOption A
private abbrev O := encOracle
private abbrev K := encRequest

set_option maxHeartbeats 1300000

theorem compatible_poly :
    ComputableInPolyTime (fun p : Oracle × (Literal Nat × Literal Nat) => compatible p.1 p.2.1 p.2.2)
      (encPair O (encPair L L)) B := by
  let right := (snd O (encPair L L)).snd'
  let flip := right.fst'.prod (bool_not.comp right.snd')
  let pack := (fst O (encPair L L)).prod ((snd O (encPair L L)).fst'.prod flip)
  exact bool_not.comp (precedes_poly.comp pack)

theorem extend_poly :
    ComputableInPolyTime (fun p : (Oracle × Literal Nat) × Pins => extend p.1.1 p.1.2 p.2)
      (encPair (encPair O L) P) B := by
  let S := encPair O L
  let F := encPair S P
  let head := fst S P
  let self := compatible_poly.comp (head.fst'.prod (head.snd'.prod head.snd'))
  let info := (fst F L).fst'
  let each := compatible_poly.comp (info.fst'.prod (info.snd'.prod (snd F L)))
  let tail := allWithInput
    (test := fun (p : (Oracle × Literal Nat) × Pins) r => compatible p.1.1 p.1.2 r)
    (snd S P) each
  exact bool_and' self tail

private theorem next_poly :
    ComputableInPolyTime (fun p : Oracle × Nat × Candidates => next p.1 p.2.1 p.2.2)
      (encPair O (encPair N A)) A := by
  let X := encPair O (encPair N A)
  let input := fst X P
  let rows := (snd O (encPair N A)).snd'
  let letter (b : Bool) := input.snd'.fst'.prod (const (encOut := B) b)
  let hi := snd X P
  have choose (b : Bool) : ComputableInPolyTime (fun (p : Oracle × Nat × Candidates) =>
      (p.2.2.filter (extend p.1 (p.2.1,b))).map ((p.2.1,b)::·)) X A := by
    let tests := extend_poly.comp ((input.fst'.prod (letter b)).prod hi)
    let filtered := filterWithInput (test := fun (p : Oracle × Nat × Candidates) r =>
      extend p.1 (p.2.1,b) r) rows tests
    let front := fst (encPair X A) P
    let tag := front.fst'.snd'.fst'.prod (const (encOut := B) b)
    let filled := mapWithInput
      (f := fun (p : (Oracle × Nat × Candidates) × Candidates) r => (p.1.2.1,b)::r)
      (snd X A) (cons' tag (snd (encPair X A) P))
    exact filled.comp (id'.prod filtered)
  exact listAppend' (choose false) (choose true)

private theorem fit_poly :
    ComputableInPolyTime (fun p : Nat × Candidates => fit p.1 p.2) (encPair encUnary A) R := by
  let rows := snd encUnary A
  let gate := unary_le' ((length_list P).comp rows) (fst encUnary A)
  exact (gate.ite ((optionSome A).comp rows) (const none)).of_enc_eq (fun _ => by simp [fit])

private theorem step_poly :
    ComputableInPolyTime (fun p : (Request × Option Candidates) × Nat => step p.1.1 p.1.2 p.2)
      (encPair (encPair K R) N) R := by
  let W := encPair K R
  let F := encPair W N
  let data := fst F A
  let ctx := data.fst'.fst'
  let extend := next_poly.comp (ctx.fst'.prod (data.snd'.prod (snd F A)))
  let cap := fit_poly.comp (ctx.snd'.prod extend)
  refine (optionElimWithInput (body := fun (p : (Request × Option Candidates) × Nat) rows =>
    fit p.1.1.2 (next p.1.1.1 p.2 rows)) (fst W N).snd' (const none) cap).of_enc_eq ?_
  intro p
  cases p.1.2 <;> rfl

private theorem seed_poly : ComputableInPolyTime seed O A :=
  (fst B encRows).ite (const []) (const [[]])

private theorem encList_le {α : Type} (enc : α ↪ List Bool) (xs : List α) (bound : Nat)
    (point : ∀ x ∈ xs,(enc x).length ≤ bound) :
    (encList enc xs).length ≤ xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    have a := point head (List.mem_cons_self)
    have b := ih (fun t ht => point t (List.mem_cons_of_mem _ ht))
    simp only [length_encList,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul] at b ⊢
    omega

private theorem pins_length (p : Pins) : (P p).length ≤ 5*(V (p.map Prod.fst)).length := by
  induction p with
  | nil => decide
  | cons hd tl ih =>
    obtain ⟨v,b⟩ := hd
    simp only [P,encPins,V,N,length_encList,List.map_cons,List.sum_cons,length_encPair,encBool_apply,
      List.length_singleton] at ih ⊢
    omega

private theorem names_prefix {w ns : List Nat} (pre : w <+: ns.reverse) :
    (V w.reverse).length ≤ (V ns).length := by
  rw [length_encList_reverse,← length_encList_reverse encNat ns]
  rw [length_encList,length_encList]
  exact (pre.sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem run_poly : ComputableInPolyTime (fun p : Request × List Nat => run p.1 p.2) (encPair K V) R := by
  let input := encPair K V
  let param := fst K V
  have start := fit_poly.comp (param.snd'.prod (seed_poly.comp param.fst'))
  let size (p : Request × List Nat) := (input p).length
  let bound (p : Request × List Nat) := size p * (10*size p+1)+1
  have growth : PolyBounded size bound :=
    (PolyBounded.self.mul (((PolyBounded.const 10).mul .self).add (.const 1))).add (.const 1)
  refine foldlWith param ((listReverse N).comp (snd K V)) start step_poly growth ?_
  intro p i _
  let vis := p.2.reverse.take i
  have asRun : vis.foldl (step p.1) (fit p.1.2 (seed p.1.1)) = run p.1 vis.reverse := by
    rw [run,List.reverse_reverse]
  change (R (vis.foldl (step p.1) (fit p.1.2 (seed p.1.1)))).length ≤ bound p
  rw [asRun]
  cases hit : run p.1 vis.reverse with
  | none => simp [encOption_none,bound]
  | some rows =>
    obtain ⟨count,shaped⟩ := run_shape hit
    have pre : vis <+: p.2.reverse := List.take_prefix ..
    have names : (V vis.reverse).length ≤ size p := (names_prefix pre).trans
      (length_le_encPair_right K V p)
    have cap : p.1.2 ≤ size p := (by
      simpa only [encUnary_apply,List.length_replicate] using length_le_encPair_right O encUnary p.1 :
        p.1.2 ≤ (K p.1).length).trans (length_le_encPair_left K V p)
    have words := encList_le P rows (5*size p) (fun r hr => by
      have h := pins_length r
      rw [shaped r hr] at h
      omega)
    have bounded := Nat.mul_le_mul (count.trans cap) (show 2*(5*size p)+1 ≤ 10*size p+1 by omega)
    simp only [encOption_some,List.length_cons,bound]
    exact Nat.add_le_add_right (words.trans bounded) 1

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared
