import ResidualGuardedLayerBankBranchPortVetoStarLinear
import ResidualBinaryBackground

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Linear

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut
open DistinctSupports (support support_mem)

set_option maxHeartbeats 650000

theorem finish_keeps_rows {f : CNF Nat} (shape : Shape f) :
    LocalBinary.saturate (f ++ closure f) = (closure f,f) := by
  let k := closure f
  have binary : LocalBinary.Binary k := fun r h =>
    ((StarConsequences.catalog_mem f r).mp ((rounds_sublist (setup f) _).subset h)).1
  have initial : LocalBinary.start (f ++ k) = (k,f) := by
    have first : f.filter LocalBinary.isBinary = [] := base_empty shape
    have second : f.filter (fun r => !LocalBinary.isBinary r) = f :=
      List.filter_eq_self.mpr (fun r h => by simp [LocalBinary.isBinary,(shape.1 r h).1])
    have third : k.filter LocalBinary.isBinary = k :=
      List.filter_eq_self.mpr (fun r h => by simp [LocalBinary.isBinary,binary r h])
    have fourth : k.filter (fun r => !LocalBinary.isBinary r) = [] :=
      List.filter_eq_nil_iff.mpr (fun r h => by simp [LocalBinary.isBinary,binary r h])
    simp only [LocalBinary.start,List.filter_append,first,second,third,fourth,List.nil_append,List.append_nil]
  have freeEval (a : Nat → Bool) : k.eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r used => closure_taut shape r used a
  have fixed : LocalBinary.Fixed (k,f) := by
    intro r used
    have row := shape.1 r used
    exact LocalBinary.tryRow_none_of_free (background := fun _ => True)
      binary (fun a _ => freeEval a) row.1 row.2 (fun a => ⟨a,trivial,fun _ _ => rfl⟩)
  unfold LocalBinary.saturate
  rw [initial,Function.iterate_fixed (LocalBinary.sweep_of_fixed fixed)]

theorem solve_declines {f : CNF Nat} (shape : Shape f) (nonempty : f ≠ []) : solve f = none := by
  have width : StarConsequences.widthCheck f = true :=
    List.all_eq_true.mpr fun r h => decide_eq_true (shape.1 r h).1.le
  have binary : LocalBinary.Binary (closure f) := fun r h =>
    ((StarConsequences.catalog_mem f r).mp ((rounds_sublist (setup f) _).subset h)).1
  have check : TwoSAT.solve ((LocalBinary.start f).1 ++ closure f) = true := by
    rw [base_empty shape,List.nil_append]
    exact (TwoSAT.solve_eq_true_iff _).mpr ⟨binary,fun _ => false,
      (CNF.eval_eq_true_iff ..).mpr fun r used => closure_taut shape r used _⟩
  have check' : TwoSAT.solve (Discovered.base f ++ closure f) = true := check
  simp [solve,width,StarConsequences.finish,check',LocalBinary.tryBinary,
    finish_keeps_rows shape,LocalBinary.finishBinary,nonempty]

def compatible (r s : Clause Nat) (l : Literal Nat) : Bool :=
  !(s.contains l) || r.all (fun t => !(CommonPivot.touches t.1 s) || t.1 == l.1)

def pairCheck (r s : Clause Nat) : Bool := r == s || r.all (compatible r s)

def shapeCheck (f : CNF Nat) : Bool := EUThreeSAT.syntaxCheck f && f.all (fun r => f.all (pairCheck r))

theorem pairCheck_exact (r s : Clause Nat) : pairCheck r s = true ↔ Separated r s := by
  have see (v : Nat) : CommonPivot.touches v s = true ↔ v ∈ support s :=
    (CommonPivot.touches_iff ..).trans support_mem.symm
  simp only [pairCheck,compatible,Separated,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,see]
  apply or_congr Iff.rfl
  constructor
  · intro check l h inS t used other
    exact ((check l h).resolve_left (not_not_intro inS) t used).resolve_left (not_not_intro other)
  · intro close l used
    by_cases shared : l ∈ s
    · refine Or.inr fun t h => ?_
      by_cases common : t.1 ∈ support s
      · exact Or.inr (close l used shared t h common)
      · exact Or.inl common
    · exact Or.inl shared

theorem shapeCheck_exact (f : CNF Nat) : shapeCheck f = true ↔ Shape f := by
  rw [shapeCheck,Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff,List.all_eq_true,Shape]
  simp only [List.all_eq_true,pairCheck_exact]
  apply and_congr _ Iff.rfl
  constructor
  · intro h r used
    obtain ⟨len,unique⟩ := h r used
    have size := List.toFinset_card_of_nodup unique
    exact ⟨len,by simpa only [support,size,List.length_map] using len⟩
  · intro h r used
    obtain ⟨len,size⟩ := h r used
    have same : (support r).card = (r.map Prod.fst).length := by rw [size,List.length_map,len]
    exact ⟨len,Multiset.toFinset_card_eq_card_iff_nodup.mp same⟩

private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev B := encBool
private abbrev LS := encPair R R

private theorem compatible_poly : ComputableInPolyTime (fun p : (Clause Nat × Clause Nat) × Literal Nat =>
    compatible p.1.1 p.1.2 p.2) (encPair LS L) B := by
  let r := (fst LS L).fst'
  let s := (fst LS L).snd'
  let l := snd LS L
  let mentions := contains s l
  let p := fst (encPair LS L) L
  let other := snd (encPair LS L) L
  let source := p.fst'.snd'
  have checkName : ComputableInPolyTime (fun p : ((Clause Nat × Clause Nat) × Literal Nat) × Literal Nat =>
      CommonPivot.touches p.2.1 p.1.1.2) (encPair (encPair LS L) L) B :=
    anyWithInput (test := fun (p : ((Clause Nat × Clause Nat) × Literal Nat) × Literal Nat)
        (word : Literal Nat) => word.1 == p.2.1) source
      (beq (snd (encPair (encPair LS L) L) L).fst' (fst (encPair (encPair LS L) L) L).snd'.fst')
  let same := beq other.fst' p.snd'.fst'
  let inside := allWithInput (test := fun (p : (Clause Nat × Clause Nat) × Literal Nat) t =>
      !(CommonPivot.touches t.1 p.1.2) || t.1 == p.2.1) r
    (bool_or' (bool_not.comp checkName) same)
  exact bool_or' (bool_not.comp mentions) inside

theorem pairCheck_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => pairCheck p.1 p.2) LS B :=
  bool_or' (beq (fst R R) (snd R R))
    (allWithInput (test := fun (p : Clause Nat × Clause Nat) l => compatible p.1 p.2 l)
      (fst R R) compatible_poly)

theorem shapeCheck_poly : ComputableInPolyTime shapeCheck C B := by
  let checkFor := allWithInput (test := fun (p : CNF Nat × Clause Nat) s => pairCheck p.2 s)
    (fst C R) (pairCheck_poly.comp ((fst (encPair C R) R).snd'.prod (snd (encPair C R) R)))
  let checkAll := allWithInput (test := fun (f : CNF Nat) r => f.all (pairCheck r)) id' checkFor
  exact bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck checkAll

def solveSkipping (f : CNF Nat) : Option Bool :=
  if shapeCheck f && !f.isEmpty then none else solve f

theorem solveSkipping_eq (f : CNF Nat) : solveSkipping f = solve f := by
  unfold solveSkipping
  split
  · rename_i yes
    rw [Bool.and_eq_true,shapeCheck_exact,Bool.not_eq_true'] at yes
    exact (solve_declines yes.1 (fun h => by simp [h] at yes)).symm
  · rfl

attribute [local irreducible] shapeCheck solve in
theorem solveSkipping_poly : ComputableInPolyTime solveSkipping C (encOption B) := by
  have someRow : ComputableInPolyTime (fun f : CNF Nat => !f.isEmpty) C B := by fun_prop
  exact ((bool_and' shapeCheck_poly someRow).ite (const none) solve_poly).of_enc_eq (fun _ => rfl)

def prepare (f : CNF Nat) : CNF Nat := if shapeCheck f then f else addLearned f

theorem prepare_exact (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = true ↔ f.eval a = true := by
  unfold prepare
  split
  · rfl
  · exact addLearned_exact f a

attribute [local irreducible] shapeCheck addLearned in
theorem prepare_poly : ComputableInPolyTime prepare C C :=
  (shapeCheck_poly.ite id' addLearned_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Linear
