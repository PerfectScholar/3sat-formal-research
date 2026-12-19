import ResidualChoiceAffinePairCertificateTransport

/-! A live saturation fixed point absorbs every unit-certified clause of width at most two. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.UnitReplay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffinePhaseClosure (cofactor)

theorem certified_iff_scan (f : CNF Nat) (r : Clause Nat) :
    Certified f r ↔ Probe.scan 0 (AffineCertificate.assumptions r ++ f) = true := by
  constructor
  · intro certified
    apply Bool.eq_true_of_not_eq_false
    intro no
    obtain ⟨a,good⟩ := model_of_no_scan no
    apply certified a (fun q hq => good q (List.mem_append_right _ hq))
    intro l used
    exact forces_unit (good [(l.1,!l.2)] (List.mem_append_left _ (List.mem_map_of_mem used)))
  · intro yes a good falseRow
    apply trace_excludes ((Probe.scan_iff 0 _).mp yes) a
    intro q used
    rcases List.mem_append.mp used with h | h
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨(l.1,!l.2),List.mem_cons_self,falseRow l hl⟩
    · exact good q h

theorem certificate_step_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
      (decide (p.2.length ≤ 2) : Bool) && Probe.scan 0 (AffineCertificate.assumptions p.2 ++ p.1))
      (encPair encCNF BatchBinary.encRow) encBool := by
  let row := snd encCNF BatchBinary.encRow
  have width : ComputableInPolyTime (fun r : Clause Nat => r.length) BatchBinary.encRow encUnary := by
    fun_prop
  have short := unary_le' (width.comp row) (const 2)
  exact bool_and' short ((Probe.scan_poly 0).comp
    (listAppend' (AffineCertificate.assumptions_poly.comp row) (fst encCNF BatchBinary.encRow)))

private theorem scan_no_of_refutes_no {f : CNF Nat}
    (no : AffinePhaseClosure.refutes f = false) : Probe.scan 0 f = false :=
  (Bool.or_eq_false_iff.mp no).1

private theorem find_no_scan {f : CNF Nat} (root : Probe.scan 0 f = false)
    (single : AffinePhaseClosure.findFailed f = none) (l : Lit) :
    Probe.scan 0 (cofactor f l) = false := by
  by_cases used : l.1 ∈ f.vars
  · have scope : l ∈ ConsequenceClosure.signedNames f.distinctVars := by
      rcases l with ⟨v,b⟩
      exact ConsequenceClosure.signedNames_mem.mpr (CNF.mem_distinctVars.mpr used)
    have no := List.find?_eq_none.mp single l scope
    exact scan_no_of_refutes_no (Bool.eq_false_iff.mpr no)
  · simpa only [cofactor,CNF.restrict_eq_self_of_notMem_vars used] using root

private theorem set_false (a : Partial) (l : Lit) : (pin a (Unate.flip l)) l.1 = some (!l.2) := by
  rcases l with ⟨v,b⟩
  simp [pin,Unate.flip]

theorem certified_single {f : CNF Nat} (l : Lit)
    (bad : Probe.scan 0 (cofactor f (Unate.flip l)) = true) : Certified f [l] := by
  intro a good no
  exact trace_excludes ((Probe.scan_iff 0 _).mp bad) a
    (open_restrict good (l := Unate.flip l) (no l List.mem_cons_self))

private theorem certified_pair {f : CNF Nat} {l m : Lit}
    (bad : Probe.scan 0 (BinaryReplay.pinned f l m) = true) : Certified f [l,m] := by
  intro a good no
  have first := open_restrict good (l := Unate.flip l) (no l List.mem_cons_self)
  exact trace_excludes ((Probe.scan_iff 0 _).mp bad) a
    (open_restrict first (l := Unate.flip m) (no m (by simp)))

private theorem scan_pair_of_certified {f : CNF Nat} {l m : Lit}
    (different : l.1 ≠ m.1) (tested : Certified f [l,m]) :
    Probe.scan 0 (BinaryReplay.pinned f l m) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  obtain ⟨a,good⟩ := model_of_no_scan no
  let b := pin a (Unate.flip m)
  let c := pin b (Unate.flip l)
  have openB : Open b (cofactor f (Unate.flip l)) := open_pin (Unate.flip m) good
  have openC : Open c f := open_pin (Unate.flip l) openB
  apply tested c openC
  intro k used
  have pair : k = l ∨ k = m := by simpa using used
  rcases pair with rfl | rfl
  · exact set_false b k
  · change pin b (Unate.flip l) k.1 = _
    have neq : k.1 ≠ (Unate.flip l).1 := Ne.symm different
    rw [show pin b (Unate.flip l) k.1 = b k.1 by simp [pin,neq]]
    exact set_false a k

private theorem no_certified_repeated {f : CNF Nat} (l : Lit)
    (no : Probe.scan 0 (cofactor f (Unate.flip l)) = false)
    {r : Clause Nat} (only : ∀ m ∈ r, m = l) (tested : Certified f r) : False := by
  obtain ⟨a,good⟩ := model_of_no_scan no
  apply tested (pin a (Unate.flip l)) (open_pin _ good)
  intro m used
  rw [only m used]
  exact set_false a l

private theorem ordered_pair_open {f : CNF Nat} {l m : Lit} (order : l.1 < m.1)
    (root : Probe.scan 0 f = false) (single : AffinePhaseClosure.findFailed f = none)
    (all : AffinePairClosure.learned f ⊆ f) (tested : Certified f [l,m])
    (a : Partial) (good : Open a f) : RowOpen a [l,m] := by
  have bad := scan_pair_of_certified (Nat.ne_of_lt order) tested
  by_cases left : l.1 ∈ f.vars
  · by_cases right : m.1 ∈ f.vars
    · have check : BinaryReplay.checks f [l,m] = true := by
        simp [BinaryReplay.checks,order,left,right,bad]
      exact good _ (all (BinaryReplay.checks_learned check))
    · have comm : BinaryReplay.pinned f l m = cofactor (cofactor f (Unate.flip m)) (Unate.flip l) :=
        Probe.restrict_comm f (Nat.ne_of_lt order) _ _
      rw [comm, show cofactor f (Unate.flip m) = f from CNF.restrict_eq_self_of_notMem_vars right] at bad
      simp [find_no_scan root single (Unate.flip l)] at bad
  · have eq : cofactor f (Unate.flip l) = f := CNF.restrict_eq_self_of_notMem_vars left
    simp [BinaryReplay.pinned,eq,find_no_scan root single (Unate.flip m)] at bad

private theorem perm_rowOpen {a : Partial} {r q : Clause Nat} (perm : r.Perm q) :
    RowOpen a r ↔ RowOpen a q := by
  unfold RowOpen
  simp only [show (kept a r).length = (kept a q).length from (perm.filter _).length_eq]
  exact or_congr (exists_congr (fun _ => and_congr_left' perm.mem_iff)) Iff.rfl

private theorem tested_open {f : CNF Nat} (root : Probe.scan 0 f = false)
    (single : AffinePhaseClosure.findFailed f = none) (all : AffinePairClosure.learned f ⊆ f)
    {r : Clause Nat} (short : r.length ≤ 2) (tested : Certified f r)
    (a : Partial) (good : Open a f) : RowOpen a r := by
  rcases r with _ | ⟨l, _ | ⟨m, _ | ⟨k,rest⟩⟩⟩
  · exact (tested a good (by simp [Falsifies])).elim
  · exact (no_certified_repeated l (find_no_scan root single _) (by simp) tested).elim
  · rcases lt_trichotomy l.1 m.1 with before | same | after
    · exact ordered_pair_open before root single all tested a good
    · rcases l with ⟨v,b⟩
      rcases m with ⟨w,c⟩
      change v = w at same
      subst w
      by_cases eq : b = c
      · subst c
        exact (no_certified_repeated (v,b) (find_no_scan root single _) (by simp) tested).elim
      · have opposite : c = !b := by cases b <;> cases c <;> simp_all
        subst c
        exact good_taut a (List.any_eq_true.mpr ⟨(v,b),by simp,List.contains_iff_mem.mpr (by
          simp [PropagationRepair.opposite])⟩)
    · have reordered : Certified f [m,l] := by
        intro b openB fails
        apply tested b openB
        intro k used
        exact fails k (by simpa [or_comm] using used)
      exact (perm_rowOpen (List.Perm.swap l m [])).mp
        (ordered_pair_open after root single all reordered a good)
  · simp at short

theorem live_fixed_point_absorbs {f : CNF Nat} (fixed : advance f = f) (live : halted f = false)
    {r : Clause Nat} (short : r.length ≤ 2) (tested : Certified f r) :
    ∀ a, Open a f → RowOpen a r := by
  obtain ⟨single,all⟩ := fixed_facts fixed live
  exact tested_open (scan_no_of_refutes_no (Bool.or_eq_false_iff.mp live).1) single all short tested

private theorem derivation_excludes_fixed {f g : CNF Nat} (root : Probe.scan 0 f = false)
    (single : AffinePhaseClosure.findFailed f = none) (all : AffinePairClosure.learned f ⊆ f)
    (d : Derivation g) (eq : ∀ a, Open a g ↔ Open a f) : False := by
  induction d with
  | done no =>
    obtain ⟨a,good⟩ := model_of_no_scan root
    exact no ⟨a,(eq a).mpr good⟩
  | add r short tested _ ih =>
    have testedF : Certified f r := fun a good => tested a ((eq a).mpr good)
    apply ih
    intro a
    constructor
    · intro good
      exact (eq a).mp (fun _ h => good _ (List.mem_cons_of_mem _ h))
    · intro good q used
      rcases List.mem_cons.mp used with rfl | inTail
      · exact tested_open root single all short testedF a good
      · exact (eq a).mpr good q inTail

theorem Derivation.reject {f : CNF Nat} (d : Derivation f) :
    AffinePairSaturation.reject f = true := by
  have base : Derivation f.dedup := d.mono (fun _ good _ used => good _ (List.mem_dedup.mpr used))
  have steps (n : Nat) : Derivation (AffinePairSaturation.advance^[n] f.dedup) := by
    induction n with
    | zero => exact base
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.advance
  have terminal : Derivation (close f) := close_iterate f ▸ steps _
  apply Bool.eq_true_of_not_eq_false
  intro live
  obtain ⟨single,all⟩ := fixed_facts (close_fixed f) live
  exact derivation_excludes_fixed (scan_no_of_refutes_no (Bool.or_eq_false_iff.mp live).1)
    single all terminal (fun _ => Iff.rfl)

theorem Derivation.of_layer {f rs : CNF Nat} (certs : ∀ r ∈ rs, r.length ≤ 2 ∧ Certified f r)
    (d : Derivation (rs ++ f)) : Derivation f := by
  induction rs with
  | nil => exact d
  | cons r rs ih =>
    have head := certs r List.mem_cons_self
    apply ih (fun q hq => certs q (List.mem_cons_of_mem _ hq))
    exact .add r head.1 (fun a good => head.2 a (fun q hq => good q (List.mem_append_right _ hq))) d

private theorem binary_checks_certified {f : CNF Nat} {r : Clause Nat}
    (yes : BinaryReplay.checks f r = true) : r.length ≤ 2 ∧ Certified f r := by
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨k,rest⟩⟩⟩ <;> simp only [BinaryReplay.checks,Bool.and_eq_true] at yes
  · exact Bool.noConfusion yes
  · exact Bool.noConfusion yes
  · exact ⟨by simp,certified_pair yes.2⟩
  · exact Bool.noConfusion yes

theorem input_derivation : Derivation Strict.input := by
  apply Derivation.of_layer (rs := BinaryReplay.intermediate)
    (fun q hq => binary_checks_certified (List.all_eq_true.mp BinaryReplay.checked_intermediate q hq))
  have base : Strict.input ++ BinaryReplay.intermediate ⊆ BinaryReplay.intermediate ++ Strict.input :=
    fun q hq => List.mem_append.mpr ((List.mem_append.mp hq).symm)
  apply Derivation.of_layer (rs := BinaryReplay.visibleCycle)
  · intro q hq
    obtain ⟨short,check⟩ := binary_checks_certified
      (List.all_eq_true.mp BinaryReplay.checked_visible q hq)
    exact ⟨short,fun a good => check a (fun r hr => good r (base hr))⟩
  · have cert : Derivation BinaryReplay.visibleCycle := by
      apply Derivation.add [(1,true)] (by decide)
      · exact certified_single _ (by decide +kernel)
      · exact Derivation.of_trace ((Probe.scan_iff 0 _).mp (by decide +kernel))
    exact cert.mono (fun _ good q hq => good q (List.mem_append_left _ hq))

theorem input_rejected_by_saturation : AffinePairSaturation.reject Strict.input = true :=
  input_derivation.reject

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.UnitReplay
