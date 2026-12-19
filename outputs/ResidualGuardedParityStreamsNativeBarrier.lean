import ResidualGuardedParityStreamsBarrier
import ResidualAffinePropagationBarrierNative

namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffinePropagationBarrier (admissible admissible_iff admissible_poly selector pickLiteral)

abbrev encInstruction := encPair encNat (encPair encBool (encPair encBool encBool))
abbrev encProgram := encList encInstruction
abbrev encPrograms := encPair encProgram encProgram
private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encIndexed := encPair encRow encUnary
private abbrev encEntry := encPair encNat (encPair encLit encBool)
private abbrev encEntries := encList encEntry

private theorem pick_poly (k : Nat) :
    ComputableInPolyTime (fun c : Clause Nat => pickLiteral c k) encRow encLit := by
  let fallback : Literal Nat := (0,true)
  have inside := unary_lt' (const k) (length_list encLit)
  have element := listGetDWithInput (id' (encIn := encRow)) (const k) fallback
  have head := headD (encA := encLit) (encL := encRow) fallback
  exact (inside.ite element head).of_enc_eq (fun c => by
    by_cases h : k < c.length <;> simp [pickLiteral,h,fallback])

private theorem entry_poly (k : Nat) :
    ComputableInPolyTime (fun p => entry p k) encIndexed encEntry := by
  have name := binary_add'
    (binary_add' (binary_mul' (const 4) (unary_to_binary.comp (snd encRow encUnary))) (const k)) (const 1)
  exact name.prod (((pick_poly k).comp (fst encRow encUnary)).prod (const (decide (k=2))))

private theorem entries_poly : ComputableInPolyTime entries encCNF encEntries := by
  have row := cons' (entry_poly 0) (cons' (entry_poly 1) (cons' (entry_poly 2) (const ([] : List Entry))))
  exact flatMapWithInput (f := fun (_ : CNF Nat) p => block p) (zipIdx encRow)
    (row.comp (snd encCNF encIndexed))

theorem left_poly : ComputableInPolyTime left encCNF encProgram := by
  let t := snd encNat (encPair encLit encBool)
  have instr : ComputableInPolyTime clauseInstruction encEntry encInstruction :=
    (fst encNat _).prod ((const false).prod (t.snd'.prod t.fst'.snd'))
  exact (map instr).comp entries_poly

private theorem equality_poly (test : Bool) :
    ComputableInPolyTime (equalityInstruction test) encEntry encInstruction :=
  (fst encNat _).prod (const (true,test,false))

private theorem equalityBlock_poly : ComputableInPolyTime equalityBlock encEntries encProgram := by
  let present := unary_lt' (const 0) (length_list encEntry)
  let d : Entry := (0,(0,true),false)
  have first := (equality_poly false).comp (headD (encA := encEntry) (encL := encEntries) d)
  have rest := (map (equality_poly true)).comp
    (listDropWithInput (id' (encIn := encEntries)) (const 1))
  exact (present.ite (cons' first rest) (const [])).of_enc_eq (fun es => by cases es <;> rfl)

private theorem group_poly :
    ComputableInPolyTime (fun p => group p.1 p.2) (encPair encCNF encNat) encEntries := by
  let arg := fst (encPair encCNF encNat) encEntry
  let e := snd (encPair encCNF encNat) encEntry
  have src := (entries_poly.comp (fst encCNF encNat))
  have test := decide_eq' e.snd'.fst'.fst' arg.snd'
  exact (filterWithInput src test).of_enc_eq (fun _ => rfl)

theorem right_poly : ComputableInPolyTime right encCNF encProgram :=
  flatMapWithInput (f := fun f v => equalityBlock (group f v))
    (CNF.computableInPolyTime_distinctVars encNat) (equalityBlock_poly.comp group_poly)

private def noInstance : CNF Nat := [[(0,true)],[(0,false)]]

private theorem noInstance_valid : ∀ c ∈ noInstance, 0 < c.length ∧ c.length ≤ 3 := by
  intro c hc
  simp only [noInstance,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem noInstance_unsat : ¬ noInstance.Satisfiable := by
  rintro ⟨a,h⟩
  cases bit : a 0 <;> simp [noInstance,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit] at h

def prepare (f : CNF Nat) : CNF Nat := if admissible f then f else noInstance

theorem prepare_valid (f : CNF Nat) : ∀ c ∈ prepare f, 0 < c.length ∧ c.length ≤ 3 := by
  by_cases h : admissible f = true
  · simpa only [prepare,ite_eq_left h] using (admissible_iff f).mp h
  · simpa only [prepare,ite_eq_right h] using noInstance_valid

theorem prepare_exact (f : CNF Nat) : (prepare f).Satisfiable ↔ f ∈ ThreeSAT := by
  by_cases h : admissible f = true
  · have width : ∀ c ∈ f, c.length ≤ 3 := fun c hc => ((admissible_iff f).mp h c hc).2
    change (prepare f).Satisfiable ↔ (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
    rw [prepare,ite_eq_left h]
    exact (and_iff_right width).symm
  · have no : f ∉ ThreeSAT := by
      rintro ⟨short,⟨a,sat⟩⟩
      apply h
      exact (admissible_iff f).mpr fun c hc => ⟨by
        cases c with
        | nil => have wrong := (CNF.eval_eq_true_iff ..).mp sat [] hc; simp at wrong
        | cons => simp,short c hc⟩
    simp [prepare,h,noInstance_unsat,no]

def encode (f : CNF Nat) : Program × Program := (left (prepare f),right (prepare f))

theorem encode_poly : ComputableInPolyTime encode encCNF encPrograms :=
  (left_poly.prod right_poly).comp (admissible_poly.ite id' (const noInstance))

structure Features (p : Program × Program) : Prop where
  readOnce : (order p.1).Nodup
  sameAlphabet : (order p.1).Perm (order p.2)
  leftSat : ∃ a : Assignment, evaluate p.1 a = true
  rightSat : ∃ a : Assignment, evaluate p.2 a = true

theorem encode_features (f : CNF Nat) : Features (encode f) := by
  have own := individually_satisfiable _ (prepare_valid f)
  exact ⟨left_fresh _,same_names _ (prepare_valid f),own.1,own.2⟩

abbrev Input := {p : Program × Program // Features p}
def encInput : Input ↪ List Bool := (Function.Embedding.subtype _).trans encPrograms

def JointSAT : Set Input := {p | ∃ a : Assignment, evaluate p.1.1 a = true ∧ evaluate p.1.2 a = true}

def reduce (f : CNF Nat) : Input := ⟨encode f,encode_features f⟩

theorem reduce_poly : ComputableInPolyTime reduce encCNF encInput :=
  encode_poly.of_enc_eq (fun _ => rfl)

theorem reduce_exact (f : CNF Nat) : reduce f ∈ JointSAT ↔ f ∈ ThreeSAT :=
  (join_iff _ (prepare_valid f)).trans (prepare_exact f)

theorem joint_hard : NPHard encInput JointSAT :=
  ThreeSAT_npHard.trans ⟨reduce,reduce_poly,fun f => (reduce_exact f).symm⟩

theorem P_eq_NP_of_solver (ask : Input → Bool)
    (native : ComputableInPolyTime ask encInput encBool)
    (correct : ∀ p, ask p = true ↔ p ∈ JointSAT)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ reduce) (native.comp reduce_poly)
    (fun f => (correct _).trans (reduce_exact f)) enc

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.joint_hard
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Barrier.P_eq_NP_of_solver
