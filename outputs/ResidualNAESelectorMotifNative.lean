import ResidualNAESelectorMotifSweep

namespace CanonicalResidual.LiteralSelector.NAEMotif

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev S := encPair L (encPair L L)
private abbrev W := encPair L S
private abbrev O := encOption W
private abbrev I := encPair F W

theorem neg_poly : ComputableInPolyTime neg L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem motif_poly : ComputableInPolyTime motif W F := by
  let p := fst L S
  let q := (snd L S).fst'
  let c := (snd L S).snd'.fst'
  let d := (snd L S).snd'.snd'
  let row {x y z : Witness → Lit} (a : ComputableInPolyTime x W L)
      (b : ComputableInPolyTime y W L) (c : ComputableInPolyTime z W L) :=
    cons' a (cons' b (cons' c (const (encOut := R) [])))
  let positiveC := neg_poly.comp c
  let positiveD := neg_poly.comp d
  let positiveQ := neg_poly.comp q
  let negativeP := neg_poly.comp p
  let original := cons' (row p positiveQ positiveC)
    (cons' (row negativeP (neg_poly.comp positiveQ) (neg_poly.comp positiveC))
      (cons' (row p positiveQ positiveD)
        (cons' (row negativeP (neg_poly.comp positiveQ) (neg_poly.comp positiveD))
          (cons' (row q positiveC positiveD)
            (cons' (row positiveQ (neg_poly.comp positiveC) (neg_poly.comp positiveD)) (const []))))))
  exact original

theorem sameRow_poly :
    ComputableInPolyTime (fun q : Clause Nat × Clause Nat => sameRow q.1 q.2) (encPair R R) B := by
  let base := encPair R R
  let parent := fst base L
  let l := snd base L
  let one := allWithInput (test := fun (q : Clause Nat × Clause Nat) (l : Lit) => q.1.contains l)
    (snd R R) (contains parent.fst' l)
  let other := allWithInput (test := fun (q : Clause Nat × Clause Nat) (l : Lit) => q.2.contains l)
    (fst R R) (contains parent.snd' l)
  exact bool_and' one other

theorem valid_poly : ComputableInPolyTime (fun q : CNF Nat × Witness => valid q.1 q.2) I B := by
  let w := snd F W
  let apart := bool_not.comp (beq w.fst'.fst' w.snd'.fst'.fst')
  let one := fst I R
  let inner := encPair I R
  let request := fst inner R
  let matched := sameRow_poly.comp ((snd inner R).prod request.snd')
  let seen := anyWithInput (test := fun (q : (CNF Nat × Witness) × Clause Nat) (r : Clause Nat) =>
    sameRow r q.2) one.fst' matched
  let covers := allWithInput (test := fun (q : CNF Nat × Witness) (s : Clause Nat) =>
    q.1.any fun r => sameRow r s) (motif_poly.comp w) seen
  exact bool_and' apart covers

private theorem seeds_poly : ComputableInPolyTime seeds R (encList S) := by
  let size := length_list L
  let three := beq size (const (encOut := encUnary) 3)
  let get (i : Nat) := listGetD_binary (encA := L) (encL := R) (0,false) id' (const i)
  let a := get 0
  let b := get 1
  let c := get 2
  let x := neg_poly.comp a
  let y := neg_poly.comp b
  let z := neg_poly.comp c
  let options := cons' (a.prod (y.prod z))
    (cons' (b.prod (z.prod x)) (cons' (c.prod (x.prod y)) (const [])))
  exact (three.ite options (const [])).of_enc_eq (fun r => by
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> rfl)

theorem proposals_poly : ComputableInPolyTime proposals F (encList W) := by
  let cache := encPair (encList S) (encList L)
  let request := fst cache S
  let storage := encPair cache S
  let root := fst storage L
  let pair := (snd storage L).prod root.snd'
  let link := mapWithInput (f := fun (p : (List Seed × List Lit) × Seed) a => (a,p.2)) request.snd' pair
  let join := flatMapWithInput (f := fun (p : List Seed × List Lit) s => p.2.map fun a => (a,s))
    (fst (encList S) (encList L)) link
  let source := flatMapWithInput (f := fun (_ : CNF Nat) c => seeds c) id' (seeds_poly.comp (snd F R))
  exact join.comp (source.prod alternatives_poly)

theorem pick_poly : ComputableInPolyTime pick F O :=
  findWithInput (test := fun f w => valid f w) proposals_poly valid_poly

theorem contract_poly : ComputableInPolyTime (fun q : CNF Nat × Witness => contract q.1 q.2) I F := by
  let w := snd F W
  let port := w.snd'.fst'
  let a := w.fst'
  let rename := a.fst'.prod (beq port.snd' a.snd')
  exact output_poly.comp (((fst F W).prod port.fst').prod rename)

theorem step_poly : ComputableInPolyTime step F F :=
  optionElimWithInput (body := contract) pick_poly id' contract_poly

private def storageLimit (n : Nat) : Nat := n*(4*n+2)+n

private theorem storageLimit_poly : PolyBounded (fun f : CNF Nat => (encCNF f).length)
    (fun f => storageLimit (encCNF f).length) := by
  let n : PolyBounded (fun f : CNF Nat => (encCNF f).length) (fun f => (encCNF f).length) := .self
  exact (n.mul (((PolyBounded.const 4).mul n).add (.const 2))).add n

theorem rounds_storage (f : CNF Nat) (k : Nat) :
    (encCNF (step^[k] f)).length ≤ storageLimit (encCNF f).length := by
  let n := (encCNF f).length
  obtain ⟨rows,slots,names⟩ := rounds_shape f k
  have sizes (l : Literal Nat) (hl : l ∈ (step^[k] f).flatten) : (L l).length ≤ n := by
    obtain ⟨r,hr,inside⟩ := List.mem_flatten.mp hl
    have used : l.1 ∈ (step^[k] f).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa using inside⟩
    obtain ⟨q,hq,sign,seen⟩ := CNF.mem_vars.mp (names used)
    have old : (L (l.1,sign)).length ≤ n :=
      (length_le_encList_of_mem L seen).trans (length_le_encList_of_mem R hq)
    have same : (L l).length = (L (l.1,sign)).length := by
      rcases l with ⟨v,b⟩
      simp [L,encBool_apply]
    exact same.trans_le old
  exact (GuardSupport.Folding.cnf_bytes _ n sizes).trans (Nat.add_le_add
    (Nat.mul_le_mul_right (4*n+2) (slots.trans (GuardSupport.Folding.slots_le_bytes f)))
    (rows.trans (length_le_length_encList R f)))

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  iterate ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat))
    id' step_poly storageLimit_poly (fun f k _ => rounds_storage f k)

end CanonicalResidual.LiteralSelector.NAEMotif
