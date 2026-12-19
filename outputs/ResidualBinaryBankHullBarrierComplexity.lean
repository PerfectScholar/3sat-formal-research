import ResidualBinaryBankHullBarrierNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace CanonicalResidual.BinaryBankHull.Barrier

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 850000

abbrev Certificate := Banks × List Bool
abbrev encCertificate := encPair encBanks encBits

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev N := encNat

def assignment (q : Certificate) : Nat → Bool := SAT.assignment q.1.flatten q.2

def passesAny (q : Certificate) : Bool := q.1.any fun g => g.eval (assignment q)

def counter (q : Certificate) : Bool := (hull q.1).eval (assignment q) && !passesAny q

theorem counter_iff (q : Certificate) : counter q = true ↔
    (hull q.1).eval (assignment q) = true ∧ ¬ Models q.1 (assignment q) := by
  simp [counter,passesAny,Models,Bool.and_eq_true]

private theorem assignment_poly :
    ComputableInPolyTime (fun q : Certificate × Nat => assignment q.1 q.2)
      (encPair encCertificate N) B := by
  let data := ((ComputableInPolyTime.flatten R).comp (fst encBanks encBits)).prod (snd encBanks encBits)
  exact SAT.computableInPolyTime_assignment.comp ((data.comp (fst encCertificate N)).prod (snd encCertificate N))

theorem counter_poly : ComputableInPolyTime counter encCertificate B := by
  let enc := encPair encCertificate C
  have evalBank : ComputableInPolyTime
      (fun q : Certificate × CNF Nat => q.2.eval (assignment q.1)) enc B :=
    CNF.computableInPolyTime_eval (snd encCertificate C)
      (assignment_poly.comp ((fst enc N).fst'.prod (snd enc N)))
  have anyBank : ComputableInPolyTime (fun q : Certificate => q.1.any (fun g => g.eval (assignment q)))
      encCertificate B :=
    anyWithInput (test := fun (q : Certificate) (g : CNF Nat) => g.eval (assignment q))
      (fst encBanks encBits) evalBank
  have inHull : ComputableInPolyTime (fun q : Certificate => (hull q.1).eval (assignment q))
      encCertificate B :=
    CNF.computableInPolyTime_eval (hull_poly.comp (fst encBanks encBits)) assignment_poly
  exact bool_and' inHull (bool_not.comp anyBank)

def Language : Set Banks := {fs | UnitShape fs ∧ Reverse fs}

theorem language_iff (fs : Banks) : fs ∈ Language ↔ UnitShape fs ∧ Representable fs := by
  change (UnitShape fs ∧ Reverse fs) ↔ UnitShape fs ∧ Representable fs
  apply and_congr_right
  intro shape
  exact reverse_iff_representable (fun g used r hr => by rw [(shape g used).2.1 r hr]; decide)

theorem reduction_correct (f : CNF Nat) : reduce f ∈ Language ↔ f ∉ EUThreeSAT := by
  change (UnitShape (reduce f) ∧ Reverse (reduce f)) ↔ f ∉ EUThreeSAT
  rw [and_iff_right (reduce_unit_shape f),reduce_reverse]

def verifier (q : Certificate) : Bool := !shapeCheck q.1 || counter q

theorem verifier_poly : ComputableInPolyTime verifier encCertificate B :=
  bool_or' (bool_not.comp (shapeCheck_poly.comp (fst encBanks encBits))) counter_poly

theorem flattened_size (fs : Banks) : (encCNF fs.flatten).length ≤ (encBanks fs).length := by
  have add (a b : CNF Nat) : (encCNF (a++b)).length = (encCNF a).length + (encCNF b).length := by
    change (encList R (a++b)).length = (encList R a).length + (encList R b).length
    simp only [length_encList,List.map_append,List.sum_append]
  have eq : (encCNF fs.flatten).length = (fs.map fun g => (encCNF g).length).sum := by
    induction fs with
    | nil => rfl
    | cons g gs ih => simp only [List.flatten_cons,add,List.map_cons,List.sum_cons,ih]
  exact eq.le.trans (sum_length_le_length_encList encCNF fs)

private theorem counter_certificate {fs : Banks} {a : Nat → Bool}
    (yes : (hull fs).eval a = true) (uncovered : ¬ Models fs a) (pad : Nat) :
    counter (fs,(CNF.vars fs.flatten).map a ++ List.replicate pad false) = true := by
  let q : Certificate := (fs,(CNF.vars fs.flatten).map a ++ List.replicate pad false)
  have agrees (v : Nat) (used : v ∈ CNF.vars fs.flatten) : assignment q v = a v :=
    SAT.assignment_vars_map_append fs.flatten a _ used
  have compares : Models fs (assignment q) ↔ Models fs a :=
    agrees_on_names fun v hv => agrees v (CNF.mem_distinctVars.mp hv)
  have hullIn : (hull fs).eval (assignment q) = true := by
    rw [← yes]
    apply CNF.eval_congr
    intro v used
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    have available := (mem_catalogue.mp (List.mem_filter.mp hr).1).2 (v,b) hl
    exact agrees v (CNF.mem_distinctVars.mp available)
  exact (counter_iff q).mpr ⟨hullIn,fun model => uncovered (compares.mp model)⟩

theorem verifier_exact : IsVerifier encBanks Polynomial.X verifier Languageᶜ := by
  classical
  apply IsVerifier.of_padding
  · intro fs bits _ found accepted
    change UnitShape fs ∧ Reverse fs at accepted
    have ready := (shapeCheck_iff fs).mpr accepted.1
    have bad : counter (fs,bits) = true := by simpa [verifier,ready] using found
    have facts := (counter_iff (fs,bits)).mp bad
    exact facts.2 (accepted.2 _ facts.1)
  · intro fs denied
    change ¬ (UnitShape fs ∧ Reverse fs) at denied
    by_cases shape : UnitShape fs
    · have notReverse : ¬ Reverse fs := fun back => denied ⟨shape,back⟩
      obtain ⟨a,bad⟩ := not_forall.mp notReverse
      obtain ⟨yes,no⟩ := not_imp.mp bad
      refine ⟨(CNF.vars fs.flatten).map a,?_,fun pad => ?_⟩
      · simpa using (SAT.length_vars_le fs.flatten).trans (flattened_size fs)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (counter_certificate yes no pad))
    · refine ⟨[],by simp,fun pad => ?_⟩
      have off := Bool.eq_false_iff.mpr (fun h => shape ((shapeCheck_iff fs).mp h))
      simp [verifier,off]

theorem language_coNPComplete : coNPComplete encBanks Language := by
  have lower : PolyTimeReducible encCNF encBanks EUThreeSATᶜ Language :=
    ⟨reduce,reduce_poly,fun f => (reduction_correct f).symm⟩
  exact ⟨mem_coNP.mpr (mem_NP.mpr ⟨_,_,verifier_poly,verifier_exact⟩),
    EUThreeSAT_npHard.compl.trans lower⟩

theorem P_eq_NP_of_unit_recognizer (check : Banks → Bool)
    (native : ComputableInPolyTime check encBanks B)
    (correct : ∀ fs, UnitShape fs → (check fs = true ↔ Representable fs))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨fun f => !check (reduce f),bool_not.comp (native.comp reduce_poly),fun f => ?_⟩
    have tested := (correct (reduce f) (reduce_unit_shape f)).trans
      ((reverse_iff_representable (reduce_binary f)).symm.trans (reduce_reverse f))
    cases h : check (reduce f) <;> simp_all
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.BinaryBankHull.Barrier
