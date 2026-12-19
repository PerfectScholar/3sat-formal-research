import ResidualTernaryContextControlsBarrierNative

/-! Recognizing preservation of mere satisfiability for a prescribed merge is NP-hard. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier.Answer

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_valid legalize_exact)

def isolate (f : Input) : Input := f.zipIdx.map fun p => (p.1.1,(p.2+1,p.1.2.2))

private theorem isolate_source (f : Input) : source (isolate f) = source f := by
  unfold isolate source
  rw [List.map_map]
  calc
    _ = (f.zipIdx.map Prod.fst).map (fun r => literals r.1) := by rw [List.map_map]; rfl
    _ = _ := by rw [List.zipIdx_map_fst]

private theorem isolate_nonzero {f : Input} {r : Row} (hr : r ∈ isolate f) : r.2.1 ≠ 0 := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  exact Nat.succ_ne_zero _

private theorem isolate_unique {f : Input} {r s : Row} (hr : r ∈ isolate f) (hs : s ∈ isolate f)
    (same : r.2.1 = s.2.1) : r = s := by
  obtain ⟨⟨r,i⟩,ir,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨s,j⟩,js,rfl⟩ := List.mem_map.mp hs
  change i+1 = j+1 at same
  have ij : i = j := Nat.add_right_cancel same
  subst j
  obtain ⟨hi,readR⟩ := List.mem_zipIdx' ir
  obtain ⟨_,readS⟩ := List.mem_zipIdx' js
  have eq : r = s := readR.trans readS.symm
  subst s
  rfl

def low : Row := (((0,true),(0,false),(0,true)),(0,false))

def high : Row := (((0,true),(0,true),(0,false)),(0,false))

def augment (f : Input) : Input := low :: high :: isolate f

private theorem parts {f : Input} {r : Row} (hr : r ∈ augment f) :
    r = low ∨ r = high ∨ r ∈ isolate f := by
  simpa only [augment,List.mem_cons] using hr

theorem one_pair (f : Input) {r s : Row} (hr : r ∈ augment f) (hs : s ∈ augment f)
    (different : r ≠ s) (same : r.2.1 = s.2.1) :
    (r = low ∧ s = high) ∨ (r = high ∧ s = low) := by
  rcases parts hr with rfl | rfl | hr <;> rcases parts hs with rfl | rfl | hs
  · exact (different rfl).elim
  · exact Or.inl ⟨rfl,rfl⟩
  · exact (isolate_nonzero hs same.symm).elim
  · exact Or.inr ⟨rfl,rfl⟩
  · exact (different rfl).elim
  · exact (isolate_nonzero hs same.symm).elim
  · exact (isolate_nonzero hr same).elim
  · exact (isolate_nonzero hr same).elim
  · exact (different (isolate_unique hr hs same)).elim

theorem augment_eval (f : Input) (a : Nat → Bool) :
    (source (augment f)).eval a = (source f).eval a := by
  change CNF.eval a (literals low.1 :: literals high.1 :: source (isolate f)) = _
  rw [isolate_source]
  cases h : a 0 <;> simp [low,high,literals,Literal.eval,CNF.eval_cons,Clause.eval_cons,h]

theorem augment_shape (f : Input) (live : (source f).Satisfiable) : Shape (augment f) := by
  constructor
  · obtain ⟨a,yes⟩ := live
    exact ⟨a,by rwa [augment_eval]⟩
  · refine ⟨low,by simp [augment],high,by simp [augment],by decide,rfl,?_⟩
    exact fun u hu v hv different same => one_pair f hu hv different same

private theorem self_quiet (p : Point) (b : Bool) (x : force p b false = true) :
    force p b true ≠ true := by
  intro y
  have no := (Bool.and_eq_true_iff.mp x).2
  have yes := (Bool.and_eq_true_iff.mp y).1
  change !(allowed p (true ^^ b)) = true at no
  rw [yes] at no
  contradiction

theorem compatible_iff (f : Input) (a : Nat → Bool) :
    Compatible (augment f) a ↔ a 0 = true := by
  constructor
  · intro h
    by_contra on
    have off := Bool.eq_false_iff.mpr on
    have first : force (value a low.1) low.2.2 false = true := by
      simp [low,value,Literal.eval,force,allowed,off]
    have second : force (value a high.1) high.2.2 true = true := by
      simp [high,value,Literal.eval,force,allowed,off]
    exact h low (by simp [augment]) high (by simp [augment]) rfl first second
  · intro on r hr s hs share left
    by_cases same : r = s
    · subst s
      exact self_quiet _ _ left
    · rcases one_pair f hr hs same share with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [low,value,Literal.eval,force,allowed,on] at left
      · simp [high,value,Literal.eval,force,allowed,on] at left

theorem joint_exact (f : Input) (a : Nat → Bool) :
    (∃ control, (specialize (augment f) control).eval a = true) ↔
      (source f).eval a = true ∧ a 0 = true := by
  rw [projection,augment_eval,compatible_iff]

def reduce (f : CNF Nat) : HardInput :=
  ⟨augment (prepare f),augment_shape _ (prepare_shape f).live⟩

def answerSafe : Set HardInput :=
  {p | (source p.1).Satisfiable ↔ ∃ a control, (specialize p.1 control).eval a = true}

theorem reduction_exact (f : CNF Nat) : reduce f ∈ answerSafe ↔ f ∈ ThreeSAT := by
  change ((source (augment (prepare f))).Satisfiable ↔
    ∃ a control, (specialize (augment (prepare f)) control).eval a = true) ↔ _
  have live := (augment_shape (prepare f) (prepare_shape f).live).live
  constructor
  · intro keeps
    obtain ⟨a,compatible⟩ := keeps.mp live
    obtain ⟨model,on⟩ := (joint_exact (prepare f) a).mp compatible
    exact (legalize_exact f).mp ⟨_,true_branch _ (legalize_valid f) a model on⟩
  · intro sat
    obtain ⟨a,yes⟩ := (legalize_exact f).mpr sat
    refine ⟨fun _ => ⟨install (legalize f) a true,(joint_exact ..).mpr ⟨?_,rfl⟩⟩,fun _ => live⟩
    exact install_model (legalize f) a true (legalize_valid f) (fun _ => yes)

private abbrev L := BatchBinary.encLit
private abbrev T := encPair L (encPair L L)
private abbrev R := encPair T (encPair encNat encBool)

theorem isolate_poly : ComputableInPolyTime isolate encInput encInput := by
  let row := fst R encUnary
  let label := binary_add' (unary_to_binary.comp (snd R encUnary)) (const 1)
  let rebuild := row.fst'.prod (label.prod row.snd'.snd')
  exact (map rebuild).comp (zipIdx R)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encHard := by
  have augment' : ComputableInPolyTime augment encInput encInput :=
    cons' (const low) (cons' (const high) isolate_poly)
  exact (augment'.comp prepare_poly).of_enc_eq (fun _ => rfl)

theorem answer_hard : NPHard encHard answerSafe :=
  ThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduction_exact f).symm⟩

theorem P_eq_NP_of_answer_sharing (ask : HardInput → Bool) (time : ComputableInPolyTime ask encHard encBool)
    (correct : ∀ f, ask f = true ↔ f ∈ answerSafe) {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduce) (time.comp reduce_poly)
    (fun f => (correct _).trans (reduction_exact f)) enc

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Context.Barrier.Answer
