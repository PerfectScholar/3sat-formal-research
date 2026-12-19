import ResidualScopeGuardWitnessChains
import ResidualScopeGuardWitnessBatchNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.BinarySubstitution (Bridge)

set_option maxHeartbeats 1200000

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair L L
private abbrev K := encOption L
private abbrev O := encOption K
private abbrev Item := encPair N O
private abbrev T := encList Item
private abbrev P := encPair Ns C
private abbrev Q := encPair P N
private abbrev TN := encPair T N
private abbrev TF := encPair T encUnary
private abbrev TFN := encPair TF N

private theorem internal_poly : ComputableInPolyTime
    (fun p : ((List Nat × CNF Nat) × Nat) × Bridge => internal p.1.1.2 p.1.2 p.2)
    (encPair Q E) B := by
  let p := fst Q E
  let e := snd Q E
  have same := beq e.fst' (p.snd'.prod (const false))
  let f := p.fst'.snd'
  have reverse := bool_not.comp (BinarySubstitution.valid_poly.comp (f.prod (e.snd'.prod e.fst')))
  have allowed := bool_or' (bool_or' e.snd'.snd' reverse) (binary_lt' p.snd' e.snd'.fst')
  exact bool_and' (bool_and' same allowed) (BinarySubstitution.valid_poly.comp (f.prod e))

private theorem choose_poly : ComputableInPolyTime
    (fun p : (List Nat × CNF Nat) × Nat => choose p.1.1 p.1.2 p.2) Q O := by
  let f := (fst P N).snd'
  have candidate := BinarySubstitution.candidates_poly.comp f
  have search := findWithInput (test := fun (p : (List Nat × CNF Nat) × Nat) b =>
    internal p.1.2 p.2 b) candidate internal_poly
  have rescue : ComputableInPolyTime (fun p : (List Nat × CNF Nat) × Nat =>
      ((BinarySubstitution.candidates p.1.2).find? (internal p.1.2 p.2)).map (fun b => some b.2)) Q O :=
    optionMapWithInput (f := fun (_ : (List Nat × CNF Nat) × Nat) (b : Bridge) => some b.2)
      search ((optionSome L).comp (snd Q E).snd')
  have run := optionElimWithInput (body := fun (_ : (List Nat × CNF Nat) × Nat) r => some r)
    chooseRule_poly rescue ((optionSome K).comp (snd Q K))
  exact run.of_enc_eq fun p => by cases h : chooseRule p.1.1 p.1.2 p.2 <;> simp [choose,h]

theorem raw_poly : ComputableInPolyTime raw C T := by
  have make := mapWithInput (f := fun (p : List Nat × CNF Nat) v => (v,choose p.1 p.2 v))
    (fst Ns C) ((snd P N).prod choose_poly)
  exact make.comp (pool_poly.prod id')

private theorem next_poly : ComputableInPolyTime (fun p : Table × Nat => next p.1 p.2) TN N := by
  let ctx := fst TN K
  have pick : ComputableInPolyTime (fun p : (Table × Nat) × Rule =>
      p.2.elim p.1.2 (fun l => if l.2 then l.1 else p.1.2)) (encPair TN K) N := by
    let back := (fst (encPair TN K) L).fst'.snd'
    let l := snd (encPair TN K) L
    exact optionElimWithInput (body := fun (p : (Table × Nat) × Rule) l => if l.2 then l.1 else p.1.2)
      (snd TN K) ctx.snd' (l.snd'.ite l.fst' back)
  have run := optionElimWithInput (body := fun (p : Table × Nat) (r : Rule) =>
    r.elim p.2 (fun l => if l.2 then l.1 else p.2)) lookup_poly (snd T N) pick
  exact run.of_enc_eq fun p => by
    cases h : lookup p.1 p.2 with
    | none => simp [next,h]
    | some r => rcases r with _ | ⟨v,b⟩ <;> simp [next,h]; cases b <;> rfl

private theorem next_growth (t : Table) (v : Nat) : (N (next t v)).length ≤ (N v).length + (T t).length := by
  cases hit : lookup t v with
  | none => simp [next,hit]
  | some rule =>
    rcases rule with _ | ⟨w,b⟩
    · simp [next,hit]
    cases b
    · simp [next,hit]
    · unfold lookup at hit
      cases h : t.find? (fun a => a.1 == v) with
      | none => simp [h] at hit
      | some a =>
        have eq : a.2 = some (some (w,true)) := by simpa [h] using hit
        have bound := (length_le_encPair_right N O a).trans (length_le_encList_of_mem Item (List.mem_of_find?_eq_some h))
        have word : (L (w,true)).length ≤ (O a.2).length := by simp [eq,O,K]
        have size := (length_le_encPair_left N B (w,true)).trans (word.trans bound)
        rw [next,show lookup t v = some (some (w,true)) from hit]
        exact size.trans (Nat.le_add_left _ _)

private theorem leaf_poly : ComputableInPolyTime (fun p : Table × Nat => leaf p.1 p.2) TN K := by
  let l := snd (encPair TN K) L
  have r : ComputableInPolyTime (fun p : (Table × Nat) × Rule => p.2.filter (fun l => !l.2))
      (encPair TN K) K := by
    have run := optionElimWithInput (body := fun (_ : (Table × Nat) × Rule) (l : Literal Nat) =>
      if l.2 then none else some l) (snd TN K) (const none)
      (l.snd'.ite (const none) ((optionSome L).comp l))
    exact run.of_enc_eq fun p => by rcases p with ⟨_,_ | ⟨v,b⟩⟩ <;> simp; cases b <;> rfl
  have run := optionElimWithInput (body := fun (_ : Table × Nat) (r : Rule) => r.filter (fun l => !l.2))
    lookup_poly ((optionSome L).comp ((snd T N).prod (const true))) r
  exact run.of_enc_eq fun p => by
    cases h : lookup p.1 p.2 with
    | none => simp [leaf,h]
    | some r => rcases r with _ | ⟨v,b⟩ <;> simp [leaf,h]; cases b <;> rfl

theorem resolve_poly : ComputableInPolyTime (fun p : (Table × Nat) × Nat => resolve p.1.1 p.1.2 p.2)
    TFN K := by
  let t := (fst TF N).fst'
  let fuel := (fst TF N).snd'
  have follow := iterateWith_of_bounded_growth (step := next) t fuel (snd TF N) next_poly
    t.polyBounded_length (fun (p : (Table × Nat) × Nat) v => next_growth p.1.1 v)
  exact leaf_poly.comp (t.prod follow)

private theorem settled_poly : ComputableInPolyTime (fun p : (Table × Nat) × Nat => settled p.1.1 p.1.2 p.2)
    TFN O := by
  have chosen := lookup_poly.comp ((fst TF N).fst'.prod (snd TF N))
  have run := (beq chosen (const none)).ite (const none) ((optionSome K).comp resolve_poly)
  exact run.of_enc_eq fun p => by cases h : lookup p.1.1 p.2 <;> simp [settled,h]

private abbrev Data := encPair Ns TF

private theorem flatten_poly : ComputableInPolyTime
    (fun p : List Nat × (Table × Nat) => flatten p.1 p.2.1 p.2.2) Data T := by
  have one : ComputableInPolyTime (fun p : (List Nat × (Table × Nat)) × Nat =>
      settled p.1.2.1 p.1.2.2 p.2) (encPair Data N) O :=
    settled_poly.comp ((fst Data N).snd'.prod (snd Data N))
  unfold flatten register
  exact mapWithInput (f := fun (p : List Nat × (Table × Nat)) v => (v,settled p.2.1 p.2.2 v))
    (fst Ns TF) ((snd Data N).prod one)

theorem table_poly : ComputableInPolyTime table C T := by
  have size : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars.length) C encUnary :=
    (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have args : ComputableInPolyTime (fun f : CNF Nat => (pool f,raw f,f.distinctVars.length)) C Data :=
    pool_poly.prod (raw_poly.prod size)
  exact (flatten_poly.comp args).of_enc_eq (fun _ => rfl)

theorem contract_poly : ComputableInPolyTime contract C C := rewrite_poly.comp (table_poly.prod id')

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains
