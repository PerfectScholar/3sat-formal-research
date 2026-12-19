import ResidualPhaseRelativeBorderPortChainProjectedPins
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encPins := encList (encPair encNat encBool)
abbrev encCandidates := encList encPins
abbrev encContext := encPair encCNF encUnary

private abbrev V := encNat
private abbrev L := encPair V encBool
private abbrev D := encList V
private abbrev A := encPins
private abbrev W := encCandidates
private abbrev S := encOption W
private abbrev K := encContext
private abbrev F := encCNF

set_option maxHeartbeats 1000000

theorem viable_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => viable p.1 p.2)
    (encPair F A) encBool := by
  have single : ComputableInPolyTime (fun l : Nat × Bool => [l]) L (encList L) :=
    cons' id' (const [])
  have pack : ComputableInPolyTime units A F := map single
  exact TwoSAT.computableInPolyTime_solve.comp (listAppend' (fst F A) (pack.comp (snd F A)))

private theorem seed_poly : ComputableInPolyTime seed F W :=
  (viable_poly.comp (id'.prod (const []))).ite (const [[]]) (const [])

private theorem children_poly : ComputableInPolyTime (fun p : Nat × Candidates => children p.1 p.2)
    (encPair V W) W := by
  have extend (b : Bool) :
      ComputableInPolyTime (fun p : Nat × Pins => (p.1,b)::p.2) (encPair V A) A :=
    cons' ((fst V A).prod (const b)) (snd V A)
  exact listAppend' (mapWith (extend false) (fst V W) (snd V W))
    (mapWith (extend true) (fst V W) (snd V W))

attribute [local irreducible] viable children

private theorem next_poly : ComputableInPolyTime (fun p : CNF Nat × Nat × Candidates =>
    next p.1 p.2.1 p.2.2) (encPair F (encPair V W)) W := by
  let input := encPair F (encPair V W)
  have choices : ComputableInPolyTime (fun p : CNF Nat × Nat × Candidates => children p.2.1 p.2.2)
      input W := children_poly.comp (snd F (encPair V W))
  have check : ComputableInPolyTime
      (fun p : (CNF Nat × Nat × Candidates) × Pins => viable p.1.1 p.2)
      (encPair input A) encBool := viable_poly.comp ((fst input A).fst'.prod (snd input A))
  exact filterWithInput (test := fun p pins => viable p.1 pins) choices check

private theorem fit_poly : ComputableInPolyTime (fun p : Nat × Candidates => fit p.1 p.2)
    (encPair encUnary W) S := by
  let rows := snd encUnary W
  have gate := unary_le' ((length_list A).comp rows) (fst encUnary W)
  refine (gate.ite ((optionSome W).comp rows) (const none)).of_enc_eq ?_
  intro p
  simp [fit]

private theorem step_poly : ComputableInPolyTime (fun p : (Context × Option Candidates) × Nat =>
    step p.1.1 p.1.2 p.2) (encPair (encPair K S) V) S := by
  let input := encPair (encPair K S) V
  let data := fst input W
  let ctx := data.fst'.fst'
  have extend := next_poly.comp (ctx.fst'.prod (data.snd'.prod (snd input W)))
  have cap := fit_poly.comp (ctx.snd'.prod extend)
  refine (optionElimWithInput (body := fun (p : (Context × Option Candidates) × Nat) rows =>
    fit p.1.1.2 (next p.1.1.1 p.2 rows))
    (fst (encPair K S) V).snd' (const none) cap).of_enc_eq ?_
  intro p
  cases p.1.2 <;> rfl

private theorem encList_le {α : Type} (enc : α ↪ List Bool) (xs : List α) (bound : Nat)
    (point : ∀ x∈xs, (enc x).length≤bound) :
    (encList enc xs).length≤xs.length*(2*bound+1) := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    have a := point head (List.mem_cons_self)
    have b := ih (fun t ht => point t (List.mem_cons_of_mem _ ht))
    simp only [length_encList,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul] at b ⊢
    omega

private theorem pins_length (p : Pins) : (A p).length≤5*(D (p.map Prod.fst)).length := by
  induction p with
  | nil => decide
  | cons hd tl ih =>
    obtain ⟨v,b⟩ := hd
    simp only [A,D,V,length_encList,List.map_cons,List.sum_cons,length_encPair,encBool_apply,
      List.length_singleton] at ih ⊢
    omega

private theorem names_prefix {w ns : List Nat} (pre : w <+: ns.reverse) :
    (D w.reverse).length≤(D ns).length := by
  rw [length_encList_reverse,← length_encList_reverse encNat ns]
  rw [length_encList, length_encList]
  exact (pre.sublist.map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem run_poly : ComputableInPolyTime (fun p : Context × List Nat => run p.1 p.2)
    (encPair K D) S := by
  let input := encPair K D
  let par := fst K D
  have start := fit_poly.comp (par.snd'.prod (seed_poly.comp par.fst'))
  let size (p : Context × List Nat) := (input p).length
  let bound (p : Context × List Nat) := size p * (10*size p+1)+1
  have growth : PolyBounded size bound :=
    (PolyBounded.self.mul (((PolyBounded.const 10).mul .self).add (.const 1))).add (.const 1)
  refine foldlWith par ((listReverse V).comp (snd K D)) start step_poly growth ?_
  intro p i _
  let vis := p.2.reverse.take i
  have asRun : vis.foldl (step p.1) (fit p.1.2 (seed p.1.1))=run p.1 vis.reverse := by
    rw [run,List.reverse_reverse]
  change (S (vis.foldl (step p.1) (fit p.1.2 (seed p.1.1)))).length≤bound p
  rw [asRun]
  cases hit : run p.1 vis.reverse with
  | none => simp [encOption_none,bound]
  | some rows =>
    obtain ⟨count,shaped⟩ := run_shape hit
    have pre : vis <+: p.2.reverse := List.take_prefix ..
    have names : (D vis.reverse).length≤size p := (names_prefix pre).trans
      (length_le_encPair_right K D p)
    have cap : p.1.2≤size p := (by
      simpa only [encUnary_apply,List.length_replicate] using length_le_encPair_right F encUnary p.1 :
        p.1.2≤(K p.1).length).trans (length_le_encPair_left K D p)
    have words := encList_le A rows (5*size p) (fun r hr => by
      have h := pins_length r
      rw [shaped r hr] at h
      omega)
    have bounded := Nat.mul_le_mul (count.trans cap) (show 2*(5*size p)+1≤10*size p+1 by omega)
    simp only [encOption_some,List.length_cons,bound]
    exact Nat.add_le_add_right (words.trans bounded) 1

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
