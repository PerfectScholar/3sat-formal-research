import ResidualSharedMinorityTailDiscovery
import ResidualCNFParityEliminationIsolatedTrianglesThreeReadPivot
import ResidualUniqueAutarky

/-! Charge discovery, normalization and the downstream solver on binary inputs. -/
namespace CanonicalResidual.SharedMinorityTail

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination.WidthTwo.IsolatedTriangles (solveThreeRead solveThreeRead_exact solveThreeRead_poly)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encQuery := encPair encCNF encRow
private abbrev encShare := encPair encQuery encNat
private abbrev encCheck := encPair encShare encBool

private theorem eraseName_poly : ComputableInPolyTime
    (fun p : Nat × Clause Nat => eraseName p.1 p.2) (encPair encNat encRow) encRow := by
  let arg := encPair (encPair encNat encRow) encLit
  let p := fst (encPair encNat encRow) encLit
  let l := snd (encPair encNat encRow) encLit
  have keep : ComputableInPolyTime (fun x : (Nat × Clause Nat) × Literal Nat => x.2.1 != x.1.1)
      arg encBool := bool_not.comp (beq l.fst' p.fst')
  exact filterWithInput (snd encNat encRow) keep

private theorem validates_poly : ComputableInPolyTime
    (fun p : (Query × Nat) × Bool => validates p.1.1 p.1.2 p.2) encCheck encBool := by
  let names := fst encShare encBool
  let sign := snd encShare encBool
  have tailHas := anyWithInput (test := fun (p : (Query × Nat) × Bool) (l : Literal Nat) => l.1 == p.1.2)
    names.fst'.snd' (beq (snd encCheck encLit).fst' (fst encCheck encLit).fst'.snd')
  let p := fst encCheck encRow
  let row := snd encCheck encRow
  let v := p.fst'.snd'
  let bit := p.snd'
  have negative := contains row (v.prod (bool_not.comp bit))
  have positive := contains row (v.prod bit)
  have sameTail := beq (eraseName_poly.comp (v.prod row)) p.fst'.fst'.snd'
  have witnessed := anyWithInput
    (test := fun (p : (Query × Nat) × Bool) r => carriesOpposite p.1.2 p.2 r)
    names.fst'.fst' negative
  have valid := allWithInput (test := fun (p : (Query × Nat) × Bool) r =>
    !(carriesOpposite p.1.2 p.2 r) || (!r.contains (p.1.2,p.2) && eraseName p.1.2 r == p.1.1.2))
    names.fst'.fst' (bool_or' (bool_not.comp negative) (bool_and' (bool_not.comp positive) sameTail))
  exact bool_and' (bool_and' (bool_not.comp tailHas) witnessed) valid

private theorem orientation_poly : ComputableInPolyTime
    (fun p : Query × Nat => orientation p.1 p.2) encShare (encOption encBool) := by
  have trueCheck := validates_poly.comp (id'.prod (const true))
  have falseCheck := validates_poly.comp (id'.prod (const false))
  exact trueCheck.ite (const (some true)) (falseCheck.ite (const (some false)) (const none))

private theorem tailsIn_poly : ComputableInPolyTime tailsIn encRow encCNF := by
  exact mapWithInput id' (eraseName_poly.comp ((snd encRow encLit).fst'.prod (fst encRow encLit)))

theorem candidateTails_poly : ComputableInPolyTime candidateTails encCNF encCNF :=
  flatMapWithInput id' (tailsIn_poly.comp (snd encCNF encRow))

set_option maxHeartbeats 750000 in
private theorem rename_poly : ComputableInPolyTime
    (fun p : (Query × Nat) × Literal Nat => renameLiteral (orientation p.1.1) p.1.2 p.2)
    (encPair encShare encLit) encLit := by
  let inp := encPair encShare encLit
  let context := fst encShare encLit
  let l := snd encShare encLit
  have direction := orientation_poly.comp (context.fst'.prod l.fst')
  let old := fst inp encBool
  let sign := snd inp encBool
  unfold renameLiteral
  exact optionElimWithInput (body := fun (p : (Query × Nat) × Literal Nat) sign => (p.1.2,p.2.2 == sign)) direction l
    (old.fst'.snd'.prod (beq old.snd'.snd' sign))

private theorem normalizedShare_poly : ComputableInPolyTime
    (fun p : Query × Nat => normalizedShare p.1 p.2) encShare encCNF := by
  have row := mapWithInput (f := fun (p : (Query × Nat) × Clause Nat) l =>
    renameLiteral (orientation p.1.1) p.1.2 l) (snd encShare encRow)
    (rename_poly.comp ((fst (encPair encShare encRow) encLit).fst'.prod
      (snd (encPair encShare encRow) encLit)))
  have mapped := mapWithInput (f := fun p r => (r.map (renameLiteral (orientation p.1) p.2)).dedup)
    (fst encQuery encNat).fst' ((AutarkyProfile.dedup_poly encLit).comp row)
  refine (AutarkyProfile.uniqueRows_poly.comp mapped).of_enc_eq ?_
  intro p
  simp [normalizedShare,sharedCNF,List.map_map,Function.comp_def]

private theorem names_poly : ComputableInPolyTime distinctNames encCNF (encList encNat) :=
  (AutarkyProfile.dedup_poly encNat).comp (CNF.computableInPolyTime_vars encNat)

private theorem repFor_poly : ComputableInPolyTime repFor encQuery (encOption encNat) :=
  findWithInput (test := fun p v => (orientation p v).isSome)
    ((CNF.computableInPolyTime_vars encNat).comp (fst encCNF encRow)) (optionIsSome orientation_poly)

set_option maxHeartbeats 750000 in
private theorem propose_poly : ComputableInPolyTime propose encQuery (encOption encCNF) := by
  let count := (length_list encNat).comp names_poly
  have improve' := unary_lt' (count.comp normalizedShare_poly) (count.comp (fst encQuery encNat).fst')
  exact optionElimWithInput (body := fun p rep => if improve p rep then some (normalizedShare p rep) else none)
    repFor_poly (const none) (improve'.ite ((optionSome encCNF).comp normalizedShare_poly) (const none))

theorem shareStep_poly : ComputableInPolyTime shareStep encCNF encCNF := by
  have pick := findWithInput (test := fun f tail => (propose (f,tail)).isSome)
    candidateTails_poly (optionIsSome propose_poly)
  exact optionElimWithInput (body := fun f tail => (propose (f,tail)).getD f) pick id'
    (optionGetDWithInput propose_poly (fst encCNF encRow))

def finishShare (f : CNF Nat) : CNF Nat := shareStep^[(distinctNames f).length] f

theorem finishShare_fixed (f : CNF Nat) : pickTail (finishShare f) = none := by
  have stops (g : CNF Nat) (n : Nat) (enough : (distinctNames g).length ≤ n) :
      pickTail (shareStep^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      change pickTail g = none
      by_contra hit
      have := shareStep_descends g hit
      omega
    | succ n ih =>
      by_cases fixed : pickTail g = none
      · have same : shareStep g = g := by simp [shareStep,fixed]
        rw [Function.iterate_fixed same,fixed]
      · rw [Function.iterate_succ_apply]
        have := shareStep_descends g fixed
        exact ih _ (by omega)
  exact stops _ _ le_rfl

theorem finishShare_sat (f : CNF Nat) : (finishShare f).Satisfiable ↔ f.Satisfiable := by
  unfold finishShare
  generalize (distinctNames f).length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',shareStep_sat,ih]

private def bitBound (n : Nat) := n * (2 * (n * (4*n+5)) + 1)

private theorem literal_bits {f : CNF Nat} {l : Literal Nat} (used : l.1 ∈ f.vars) :
    (encLit l).length ≤ 2 * (encCNF f).length + 2 := by
  obtain ⟨original,listed,same⟩ := List.mem_map.mp used
  obtain ⟨row,inFormula,inRow⟩ := List.mem_flatten.mp listed
  have bits := (length_le_encPair_left encNat encBool original).trans
    ((length_le_encList_of_mem encLit inRow).trans (length_le_encList_of_mem encRow inFormula))
  change (encNat original.1).length ≤ (encCNF f).length at bits
  change (encPair encNat encBool l).length ≤ _
  rw [length_encPair,← same,encBool_apply,List.length_singleton]
  omega

private theorem iterate_bits_of_shape (step : CNF Nat → CNF Nat)
    (rows : ∀ f, (step f).length ≤ f.length)
    (width : ∀ f n, (∀ r ∈ f, r.length ≤ n) → ∀ r ∈ step f, r.length ≤ n)
    (names : ∀ f, (step f).vars ⊆ f.vars) (f : CNF Nat) (i : Nat) :
    (encCNF (step^[i] f)).length ≤ bitBound (encCNF f).length := by
  let n := (encCNF f).length
  have baseRows : f.length ≤ n := length_le_length_encList encRow f
  have baseWidth : ∀ r ∈ f, r.length ≤ n := fun r used =>
    (length_le_length_encList encLit r).trans (length_le_encList_of_mem encRow used)
  have trace : let g := step^[i] f
      g.length ≤ n ∧ (∀ r ∈ g, r.length ≤ n) ∧ g.vars ⊆ f.vars := by
    induction i with
    | zero => exact ⟨baseRows,baseWidth,fun _ h => h⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(rows _).trans ih.1,width _ n ih.2.1,fun _ h => ih.2.2 (names _ h)⟩
  let g := step^[i] f
  have rowBits (r : Clause Nat) (used : r ∈ g) : (encRow r).length ≤ n * (4*n+5) := by
    have each (l : Literal Nat) (seen : l ∈ r) : (encLit l).length ≤ 2*n+2 :=
      literal_bits (trace.2.2 (List.mem_map_of_mem (List.mem_flatten.mpr ⟨r,used,seen⟩)))
    have bits := (length_encList_le encLit r each).trans (Nat.mul_le_mul_right _ (trace.2.1 r used))
    simpa only [show 2 * (2*n+2) + 1 = 4*n+5 by omega] using bits
  exact (length_encList_le encRow g rowBits).trans (Nat.mul_le_mul_right _ trace.1)

theorem iterate_bits (f : CNF Nat) (i : Nat) :
    (encCNF (shareStep^[i] f)).length ≤ bitBound (encCNF f).length :=
  iterate_bits_of_shape shareStep shareStep_rows shareStep_width shareStep_names f i

theorem iteratePoly_of_shape {step : CNF Nat → CNF Nat} {count : CNF Nat → Nat}
    (hcount : ComputableInPolyTime count encCNF encUnary)
    (hstep : ComputableInPolyTime step encCNF encCNF)
    (rows : ∀ f, (step f).length ≤ f.length)
    (width : ∀ f n, (∀ r ∈ f, r.length ≤ n) → ∀ r ∈ step f, r.length ≤ n)
    (names : ∀ f, (step f).vars ⊆ f.vars) :
    ComputableInPolyTime (fun f => step^[count f] f) encCNF encCNF := by
  have bound : PolyBounded id bitBound := by
    unfold bitBound
    exact PolyBounded.self.mul ((PolyBounded.const 2).mul
      (PolyBounded.self.mul (((PolyBounded.const 4).mul PolyBounded.self).add (.const 5))) |>.add (.const 1))
  exact iterate hcount id' hstep (bound.comp PolyBounded.self)
    (fun f i _ => iterate_bits_of_shape step rows width names f i)

theorem finishShare_poly : ComputableInPolyTime finishShare encCNF encCNF :=
  iteratePoly_of_shape ((length_list encNat).comp names_poly) shareStep_poly
    shareStep_rows shareStep_width shareStep_names

def solveAfterShare (f : CNF Nat) : Option Bool := solveThreeRead (finishShare f)

theorem solveAfterShare_exact {f : CNF Nat} {b : Bool} (hit : solveAfterShare f = some b) :
    b = true ↔ f.Satisfiable :=
  (solveThreeRead_exact hit).trans (finishShare_sat f)

theorem solveAfterShare_poly : ComputableInPolyTime solveAfterShare encCNF (encOption encBool) :=
  solveThreeRead_poly.comp finishShare_poly

open ParityElimination.WidthTwo.IsolatedTriangles (capEscape pickThreeRead settleSource threeReadCheck)

def sharedThree : CNF Nat :=
  [[(0,false),(1,true),(2,true)],[(3,false),(1,true),(2,true)],
   [(0,true),(3,true),(1,false)],[(0,true),(3,true),(2,false)]]

theorem sharedThree_decided : threeReadCheck sharedThree = true ∧ settleSource sharedThree = sharedThree ∧
    pickThreeRead sharedThree = none ∧ solveThreeRead sharedThree = none ∧
    shareStep sharedThree = [[(0,false),(1,true),(2,true)],[(0,true),(1,false)],[(0,true),(2,false)]] ∧
    solveAfterShare sharedThree = some true := by decide

theorem capEscape_unchanged : pickTail capEscape = none ∧ solveAfterShare capEscape = none := by decide

end CanonicalResidual.SharedMinorityTail

#print axioms CanonicalResidual.SharedMinorityTail.discovered_guard
#print axioms CanonicalResidual.SharedMinorityTail.shareStep_width
#print axioms CanonicalResidual.SharedMinorityTail.shareStep_descends
#print axioms CanonicalResidual.SharedMinorityTail.finishShare_fixed
#print axioms CanonicalResidual.SharedMinorityTail.finishShare_sat
#print axioms CanonicalResidual.SharedMinorityTail.finishShare_poly
#print axioms CanonicalResidual.SharedMinorityTail.solveAfterShare_exact
#print axioms CanonicalResidual.SharedMinorityTail.solveAfterShare_poly
#print axioms CanonicalResidual.SharedMinorityTail.sharedThree_decided
#print axioms CanonicalResidual.SharedMinorityTail.capEscape_unchanged
