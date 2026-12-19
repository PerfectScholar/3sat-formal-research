import ResidualCNFParityEliminationAcyclic
import ResidualCNFParityEliminationDiscover

/-! Recognize and drop unobserved acyclic XOR blocks without expanding clauses. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def acyclicBinding (defs : List Binding) (d : Binding) : Bool :=
  ((lookup defs d.1 == some d) && decide (d.2.1 < d.1)) && decide (d.2.2 < d.1)

def checkAcyclic (defs : List Binding) : Bool := defs.all (acyclicBinding defs)

theorem checkAcyclic_exact (defs : List Binding) :
    checkAcyclic defs = true ↔ PortsEarlier defs ∧ UniqueOutputs defs := by
  simp only [checkAcyclic,List.all_eq_true,acyclicBinding,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro all
    exact ⟨fun d hd => ⟨(all d hd).1.2,(all d hd).2⟩,fun d hd => (all d hd).1.1⟩
  · rintro ⟨ports,keys⟩ d hd
    exact ⟨⟨keys d hd,(ports d hd).1⟩,(ports d hd).2⟩

def checkFree (defs : List Binding) (body : CNF Nat) : Bool :=
  body.vars.all fun v => !(lookup defs v).isSome

theorem checkFree_exact (defs : List Binding) (body : CNF Nat) :
    checkFree defs body = true ↔ ∀ v ∈ body.vars, lookup defs v = none := by
  simp [checkFree]

def dropAcyclic (defs : List Binding) (f : CNF Nat) : CNF Nat :=
  let body := strip defs f
  if checkAcyclic defs && checkFree defs body then body else f

theorem dropAcyclic_eq_strip {defs : List Binding} {f : CNF Nat}
    (ports : PortsEarlier defs) (unique : UniqueOutputs defs) (unobserved : Unobserved defs f) :
    dropAcyclic defs f = strip defs f := by
  simp [dropAcyclic,(checkAcyclic_exact ..).mpr ⟨ports,unique⟩,(checkFree_exact ..).mpr unobserved]

theorem dropAcyclic_sat (defs : List Binding) (f : CNF Nat) :
    (dropAcyclic defs f).Satisfiable ↔ f.Satisfiable := by
  unfold dropAcyclic
  dsimp only
  split
  · rename_i passed
    obtain ⟨yes,free⟩ := Bool.and_eq_true_iff.mp passed
    obtain ⟨ports,unique⟩ := (checkAcyclic_exact ..).mp yes
    exact strip_acyclic_sat ports unique ((checkFree_exact ..).mp free)
  · rfl

theorem dropAcyclic_sublist (defs : List Binding) (f : CNF Nat) : (dropAcyclic defs f).Sublist f := by
  unfold dropAcyclic
  dsimp only
  split
  · exact strip_acyclic_sublist ..
  · exact List.Sublist.refl _

def autoAcyclic (f : CNF Nat) : CNF Nat := dropAcyclic (discover f) f

theorem autoAcyclic_sat (f : CNF Nat) : (autoAcyclic f).Satisfiable ↔ f.Satisfiable :=
  dropAcyclic_sat _ _

theorem autoAcyclic_header (defs : List Binding) (unique : UniqueOutputs defs)
    (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1) :
    autoAcyclic (header defs) = [] := by
  have earlier : PortsEarlier defs := fun d hd =>
    ⟨(ordered d hd).1.trans (ordered d hd).2,(ordered d hd).2⟩
  have empty : strip defs (header defs) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    simp [hr]
  have pure : Unobserved defs (header defs) := by
    unfold Unobserved
    rw [empty]
    intro v used
    obtain ⟨_,absent,_,_⟩ := CNF.mem_vars.mp used
    exact (List.not_mem_nil absent).elim
  unfold autoAcyclic
  rw [discover_header defs ordered,dropAcyclic_eq_strip earlier unique pure,empty]

def preprocess (f : CNF Nat) : CNF Nat := autoProject (autoAcyclic f)

theorem preprocess_sat (f : CNF Nat) : (preprocess f).Satisfiable ↔ f.Satisfiable :=
  (autoProject_sat _).trans (autoAcyclic_sat _)

set_option maxHeartbeats 650000 in
private theorem acyclicBinding_poly :
    ComputableInPolyTime (fun p : List Binding × Binding => acyclicBinding p.1 p.2)
      (encPair encDefinitions encBinding) encBool := by
  let input := encPair encDefinitions encBinding
  let b := snd encDefinitions encBinding
  have observed := lookup_poly.comp ((fst encDefinitions encBinding).prod b.fst')
  have same := decide_eq' observed ((optionSome encBinding).comp b)
  have key : ComputableInPolyTime (fun p : List Binding × Binding => lookup p.1 p.2.1 == some p.2)
      input encBool :=
    same.of_enc_eq (fun _ => by
      apply congrArg (fun x => encBool x)
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq,decide_eq_true_eq,Function.comp_apply])
  exact bool_and' (bool_and' key (binary_lt' b.snd'.fst' b.fst')) (binary_lt' b.snd'.snd' b.fst')

theorem checkAcyclic_poly : ComputableInPolyTime checkAcyclic encDefinitions encBool :=
  allWithInput (test := acyclicBinding) id' acyclicBinding_poly

theorem checkFree_poly : ComputableInPolyTime (fun p : List Binding × CNF Nat => checkFree p.1 p.2)
    encProject encBool := by
  let input := encPair encProject encNat
  let q := fst encProject encNat
  let v := snd encProject encNat
  have list := (CNF.computableInPolyTime_vars encNat).comp (snd encDefinitions encCNF)
  have absent := bool_not.comp (optionIsSome (lookup_poly.comp (q.fst'.prod v)))
  exact allWithInput (encIn := encProject) (encA := encNat)
    (test := fun (p : List Binding × CNF Nat) w => !(lookup p.1 w).isSome) list absent

theorem dropAcyclic_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => dropAcyclic p.1 p.2) encProject encCNF := by
  let defs := fst encDefinitions encCNF
  have test := bool_and' (checkAcyclic_poly.comp defs) (checkFree_poly.comp (defs.prod strip_poly))
  exact test.ite strip_poly (snd encDefinitions encCNF)

set_option maxHeartbeats 650000 in
theorem autoAcyclic_poly : ComputableInPolyTime autoAcyclic encCNF encCNF :=
  dropAcyclic_poly.comp (discover_poly.prod (id' (encIn := encCNF)))

set_option maxHeartbeats 650000 in
theorem preprocess_poly : ComputableInPolyTime preprocess encCNF encCNF :=
  autoProject_poly.comp autoAcyclic_poly

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.autoAcyclic_header
#print axioms CanonicalResidual.ParityElimination.preprocess_sat
#print axioms CanonicalResidual.ParityElimination.preprocess_poly
