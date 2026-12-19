import ResidualChoiceFrontierMajorityValueSplitSignedSharingReductionNative
import CslibFrontier.Computability.Complexity.Classes.NP.Witness

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000

def sourceCheck (f : Form) (b : Nat → Bool) : Bool :=
  f.all fun t => (b t.1 == b t.2.1) || (b t.1 == b t.2.2)

theorem sourceCheck_exact (f : Form) (b : Nat → Bool) : sourceCheck f b = true ↔ Source f b := by
  simp [Source,rowHolds,sourceCheck,List.all_eq_true,Bool.or_eq_true]

def witnessCheck (q : Form × List Nat) : Bool :=
  sourceCheck q.1 q.2.contains && !(anchorCheck q.1 q.2.contains)

theorem witnessCheck_exact (f : Form) (on : List Nat) :
    witnessCheck (f,on) = true ↔ Source f on.contains ∧ ¬ Compatible f on.contains := by
  have no : (!(anchorCheck f on.contains)) = true ↔ ¬ anchorCheck f on.contains = true := by
    cases anchorCheck f on.contains <;> decide
  rw [witnessCheck,Bool.and_eq_true,sourceCheck_exact,no,anchorCheck_exact]

def visible (f : Form) : List Nat := (requests f).flatMap fun p => [p.1,p.2]

private theorem visible_request {f : Form} {v p : Nat} (used : (v,p) ∈ requests f) :
    v ∈ visible f ∧ p ∈ visible f :=
  ⟨List.mem_flatMap.mpr ⟨(v,p),used,by simp⟩,List.mem_flatMap.mpr ⟨(v,p),used,by simp⟩⟩

private theorem visible_row {f : Form} {t : Triple} (used : t ∈ f) :
    t.1 ∈ visible f ∧ t.2.1 ∈ visible f ∧ t.2.2 ∈ visible f := by
  have edge : (t.1,t.2.2) ∈ requests f := List.mem_flatMap.mpr ⟨t,used,by simp [rowRequests]⟩
  have self : (t.2.1,t.2.1) ∈ requests f := List.mem_flatMap.mpr ⟨t,used,by simp [rowRequests]⟩
  exact ⟨(visible_request edge).1,(visible_request self).1,(visible_request edge).2⟩

theorem nonfaithful_exists (f : Form) : ¬ Faithful f ↔ ∃ b,Source f b ∧ ¬ Compatible f b := by
  classical
  constructor
  · intro fails
    by_contra missing
    apply fails
    intro b
    rw [lift_exact]
    exact ⟨And.left,fun ok => ⟨ok,by_contra fun bad => missing ⟨b,ok,bad⟩⟩⟩
  · rintro ⟨b,ok,broken⟩ all
    exact broken ((lift_exact f b).mp ((all b).mpr ok)).2

theorem witnessCheck_sound (f : Form) (on : List Nat) (accepts : witnessCheck (f,on) = true) :
    f ∈ Nonfaithful := (nonfaithful_exists f).mpr ⟨on.contains,(witnessCheck_exact f on).mp accepts⟩

theorem witnessCheck_complete (f : Form) (bad : f ∈ Nonfaithful) :
    ∃ on,on.Sublist (visible f) ∧ witnessCheck (f,on) = true := by
  obtain ⟨b,source,broken⟩ := (nonfaithful_exists f).mp bad
  let on := (visible f).filter b
  have same (v : Nat) (used : v ∈ visible f) : on.contains v = b v := by
    cases h : b v <;> simp [on,used,h]
  refine ⟨on,List.filter_sublist ..,(witnessCheck_exact f on).mpr ⟨fun t used => ?_,fun safe => ?_⟩⟩
  · obtain ⟨u,v,w⟩ := visible_row used
    simpa only [rowHolds,same _ u,same _ v,same _ w] using source t used
  · apply broken
    intro v p q left right off
    have own := same _ (visible_request left).1
    have pBit := same _ (visible_request left).2
    have qBit := same _ (visible_request right).2
    exact pBit.symm.trans ((safe v p q left right (own.trans off)).trans qBit)

private abbrev N := encList encNat
private abbrev E := encList (encPair encNat encNat)
private abbrev Q := encPair encForm N

private theorem visible_poly : ComputableInPolyTime visible encForm N := by
  let P := encPair encNat encNat
  have step : ComputableInPolyTime (fun p : Nat × Nat => [p.1,p.2]) P N :=
    cons' (fst encNat encNat) (cons' (snd encNat encNat) (const ([] : List Nat)))
  let collect := flatMapWithInput (f := fun (_ : Requests) (p : Nat × Nat) => [p.1,p.2])
    (id' (encIn := E)) (step.comp (snd E P))
  exact collect.comp requests_poly

private theorem sourceCheck_poly :
    ComputableInPolyTime (fun p : Form × List Nat => sourceCheck p.1 p.2.contains) Q encBool := by
  let b := (fst Q encTriple).snd'
  let t := snd Q encTriple
  let x := contains b t.fst'
  let y := contains b t.snd'.fst'
  let z := contains b t.snd'.snd'
  exact allWithInput (test := fun (q : Form × List Nat) (t : Triple) =>
    (q.2.contains t.1 == q.2.contains t.2.1) || (q.2.contains t.1 == q.2.contains t.2.2))
    (fst encForm N) (bool_or' (beq x y) (beq x z))

theorem witnessCheck_poly : ComputableInPolyTime witnessCheck Q encBool :=
  bool_and' sourceCheck_poly (bool_not.comp anchorCheck_poly)

theorem nonfaithful_mem_NP : Nonfaithful ∈ NP encForm := by
  obtain ⟨c,d,bound⟩ := visible_poly.polyBounded_length.exists_le
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1)^d
  refine mem_NP_of_check (p := p) (Decoder.list Decoder.nat) witnessCheck_poly witnessCheck_sound ?_
  intro f bad
  obtain ⟨on,short,pass⟩ := witnessCheck_complete f bad
  refine ⟨on,pass,(length_encList_sublist encNat short).trans ?_⟩
  simpa [p] using bound f

theorem nonfaithful_npComplete : NPComplete encForm Nonfaithful :=
  ⟨nonfaithful_mem_NP,nonfaithful_npHard⟩

theorem faithful_coNPComplete : coNPComplete encForm {f | Faithful f} := by
  classical
  have same : Nonfaithfulᶜ = {f | Faithful f} := Set.ext (fun f => by simp [Nonfaithful])
  exact same ▸ nonfaithful_npComplete.compl

theorem faithful_in_P_implies_P_eq_NP (fast : {f | Faithful f} ∈ P encForm)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  classical
  have comp : ({f | Faithful f} : Set Form)ᶜ = Nonfaithful := rfl
  exact nonfaithful_npComplete.P_eq_NP_of_mem_P (comp ▸ compl_mem_P fast) enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.SignedSharing
