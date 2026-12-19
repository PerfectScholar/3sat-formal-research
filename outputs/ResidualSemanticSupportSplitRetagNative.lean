import ResidualSemanticSupportSplitRetag

namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SinglePairPivot (rowCount)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev U := encUnary
private abbrev A := encPair encCNF N
private abbrev S := encPair N U
private abbrev C := encPair encCNF R
private abbrev J := encPair R U

set_option maxHeartbeats 2000000

private theorem rowCount_poly (s : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => rowCount p.1 (p.2,s)) A U := by
  have test : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => p.2.contains (p.1.2,s))
      (encPair A R) encBool :=
    PureSweep.contains_poly.comp ((snd A R).prod ((fst A R).snd'.prod (const s)))
  have kept := filterWithInput (test := fun p r => r.contains (p.2,s)) (fst encCNF N) test
  simpa only [rowCount,List.countP_eq_length_filter,Function.comp_def] using (length_list R).comp kept

theorem marked_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => marked p.1 p.2) A encBool :=
  bool_and' (beq (rowCount_poly false) (const 1)) (beq (rowCount_poly true) (const 1))

private theorem read_poly (s : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => readLink p.1 s p.2) C (encOption N) := by
  have test : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat =>
      (p.2.2 == s) && marked p.1.1 p.2.1) (encPair C L) encBool :=
    bool_and' (beq (snd C L).snd' (const s))
      (marked_poly.comp ((fst C L).fst'.prod (snd C L).fst'))
  have found := findWithInput (test := fun p (l : Literal Nat) => (l.2 == s) && marked p.1 l.1) (snd encCNF R) test
  exact optionMapWithInput (f := fun _ (l : Literal Nat) => l.1) found (snd C L).fst'

private theorem zip_poly : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) encCNF (encList J) := zipIdx R

private theorem owner_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => owner p.1 p.2) A (encOption J) := by
  have test : ComputableInPolyTime (fun p : (CNF Nat × Nat) × (Clause Nat × Nat) => p.2.1.contains (p.1.2,true))
      (encPair A J) encBool :=
    PureSweep.contains_poly.comp ((snd A J).fst'.prod ((fst A J).snd'.prod (const true)))
  exact findWithInput (test := fun p (r : Clause Nat × Nat) => r.1.contains (p.2,true))
    (zip_poly.comp (fst encCNF N)) test

private theorem parent_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => parent p.1 p.2) A (encOption N) := by
  have run := optionElimWithInput (body := fun (p : CNF Nat × Nat) (r : Clause Nat × Nat) => readLink p.1 false r.1)
    owner_poly (const none) ((read_poly false).comp ((fst A J).fst'.prod (snd A J).fst'))
  exact run.of_enc_eq fun p => by cases h : owner p.1 p.2 <;> simp [parent,h]

private theorem step_poly : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => step p.1 p.2)
    (encPair encCNF S) S := by
  let E := encPair encCNF S
  let sr := snd encCNF S
  have link : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => parent p.1 p.2.1)
      E (encOption N) := parent_poly.comp ((fst encCNF S).prod sr.fst')
  have next : ComputableInPolyTime (fun p : (CNF Nat × (Nat × Nat)) × Nat => (p.2,p.1.2.2+1))
      (encPair E N) S := (snd E N).prod (unary_add' (fst E N).snd'.snd' (const 1))
  exact optionElimWithInput (body := fun (p : CNF Nat × (Nat × Nat)) v => (v,p.2.2+1)) link sr next

private theorem name_size {f : CNF Nat} {v : Nat} (h : v ∈ f.vars) : (N v).length ≤ (encCNF f).length := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp h
  have row := length_le_encList_of_mem R hr
  have lit := length_le_encList_of_mem L hl
  change (R r).length ≤ (encCNF f).length at row
  change (L (v,b)).length ≤ (R r).length at lit
  simp only [length_encPair] at lit
  change (encNat v).length ≤ (encCNF f).length
  omega

theorem trace_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => trace p.1 p.2) A S := by
  let first := fst encCNF N
  let count := (length_list R).comp first
  let init := (snd encCNF N).prod (const (encOut := U) 0)
  let invariant (p : CNF Nat × Nat) (i : Nat) (state : Nat × Nat) : Prop :=
    (state.1 = p.2 ∨ state.1 ∈ p.1.vars) ∧ state.2 ≤ i
  refine (iterateWith_spec first count init step_poly invariant
    (fun _ => ⟨Or.inl rfl,le_rfl⟩) ?_ (size := fun p => 4 * (A p).length + 1)
    (((PolyBounded.const 4).mul PolyBounded.self).add (.const 1)) ?_).1
  · intro p i state _ ok
    cases h : parent p.1 state.1 with
    | none => exact ⟨by simpa [step,h] using ok.1,by simpa [step,h] using ok.2.trans (Nat.le_succ i)⟩
    | some v => exact ⟨by simpa [step,h] using Or.inr (parent_live h),by simpa [step,h] using Nat.succ_le_succ ok.2⟩
  · intro p i state hi ok
    have hlen : p.1.length ≤ (encCNF p.1).length := SizedListEncoding.length_le (encA := R) (encL := encList R) _
    have pos : (N state.1).length ≤ (N p.2).length + (encCNF p.1).length := by
      rcases ok.1 with h | h
      · rw [h]; omega
      · have b := name_size h
        omega
    change i ≤ p.1.length at hi
    have depth := ok.2
    simp only [A,length_encPair,encUnary_apply,List.length_replicate]
    omega

private theorem starts_poly : ComputableInPolyTime starts encCNF (encList U) := by
  have read := (fst encCNF J).prod (snd encCNF J).fst'
  have h : ComputableInPolyTime (fun p : CNF Nat × (Clause Nat × Nat) => isStart p.1 p.2.1)
      (encPair encCNF J) encBool := by
    apply (bool_and' (optionIsSome ((read_poly true).comp read))
      (bool_not.comp (optionIsSome ((read_poly false).comp read)))).of_enc_eq
    intro p
    cases h : readLink p.1 false p.2.1 <;> simp [isStart,h]
  exact (map (snd R U)).comp (filterWithInput zip_poly h)

private theorem rootIndex_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => rootIndex p.1 p.2) A U :=
  optionGetDWithInput (optionMapWithInput (f := fun _ (q : Clause Nat × Nat) => q.2) owner_poly (snd A J).snd')
    ((length_list R).comp (fst encCNF N))

private theorem rank_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => rank p.1 p.2) (encPair encCNF U) U := by
  let E := encPair encCNF U
  have compare : ComputableInPolyTime (fun p : (CNF Nat × Nat) × Nat => p.2 != p.1.2) (encPair E U) encBool :=
    bool_not.comp (beq (snd E U) (fst E U).snd')
  exact (length_list U).comp (takeWhileWithInput (pred := fun p i => i != p.2)
    (starts_poly.comp (fst encCNF U)) compare)

theorem label_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => label p.1 p.2) A N := by
  let first := fst encCNF N
  let root := rootIndex_poly.comp (first.prod trace_poly.fst')
  let index := unary_to_binary.comp (rank_poly.comp (first.prod root))
  let depth := unary_to_binary.comp trace_poly.snd'
  let paired := binary_pair' index depth
  let even := binary_mul' (const 2) (snd encCNF N)
  let odd := binary_add' (binary_mul' (const 2) paired) (const 1)
  exact marked_poly.ite odd even

theorem renamed_poly : ComputableInPolyTime renamed encCNF encCNF := by
  have lit : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat => (label p.1.1 p.2.1,p.2.2))
      (encPair C L) L :=
    (label_poly.comp ((fst C L).fst'.prod (snd C L).fst')).prod (snd C L).snd'
  have row : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.2.relabel (label p.1)) C R :=
    mapWithInput (snd encCNF R) lit
  exact mapWithInput id' row

theorem safe_poly : ComputableInPolyTime safe encCNF encBool := by
  have old := CNF.computableInPolyTime_distinctVars N
  have new := (AutarkyProfile.dedup_poly N).comp (mapWithInput old label_poly)
  exact beq ((length_list N).comp new) ((length_list N).comp old)

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  safe_poly.ite (SplitAlign.attempt_poly.comp renamed_poly) (const none)

end CanonicalResidual.SemanticSupport.SplitRetag
