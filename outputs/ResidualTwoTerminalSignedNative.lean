import ResidualTwoTerminalSignedStructure
import ResidualNAEWireNative

/-! Native complexity with both preprocessor fixed points and connected pinned phases. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat

private theorem sourceName_poly : ComputableInPolyTime sourceName encNat encNat := by
  unfold sourceName
  fun_prop

private theorem leafName_poly : ComputableInPolyTime leafName encNat encNat := by
  unfold leafName
  fun_prop

private theorem widen_poly : ComputableInPolyTime widen encRow encCNF := by
  have size := length_list encLit
  have exactlyOne := beq size (const (encOut := encUnary) 1)
  have push (b : Bool) : ComputableInPolyTime (fun r : Clause Nat => r ++ [(salt,b)]) encRow encRow :=
    listAppend' id' (const [(salt,b)])
  have one : ComputableInPolyTime (fun r : Clause Nat => [r ++ [(salt,false)],r ++ [(salt,true)]]) encRow encCNF :=
    cons' (push false) (cons' (push true) (const []))
  have unchanged : ComputableInPolyTime (fun r : Clause Nat => [r]) encRow encCNF := cons' id' (const [])
  apply (exactlyOne.ite one unchanged).of_enc_eq
  rintro (_ | ⟨l,ls⟩)
  · rfl
  · cases ls <;> rfl

private theorem payload_poly : ComputableInPolyTime payload encCNF encCNF :=
  (NAE.listFlatMap_poly widen_poly).comp (CNF.computableInPolyTime_relabel sourceName_poly)

private theorem roots_poly : ComputableInPolyTime roots encCNF encNames := by
  have vars := (map sourceName_poly).comp (CNF.computableInPolyTime_distinctVars encNat)
  exact listAppend' (const [salt,sourceName 0,sourceName 1]) vars

private theorem xorRows_poly : ComputableInPolyTime xorRows encNat encCNF := by
  have emit (a b c : Bool) : ComputableInPolyTime (fun v => [(v,a),(anchor,b),(leafName v,c)]) encNat encRow :=
    cons' (id'.prod (const a)) (cons' (const (anchor,b)) (cons' (leafName_poly.prod (const c)) (const [])))
  exact cons' (emit true true false) (cons' (emit true false true)
    (cons' (emit false true true) (cons' (emit false false false) (const []))))

theorem protect_poly : ComputableInPolyTime protect encCNF encCNF := by
  have spokes := (NAE.listFlatMap_poly xorRows_poly).comp roots_poly
  exact listAppend' (listAppend' (listAppend' payload_poly spokes) (const (copyRows 0 (sourceName 0))))
    (const (copyRows 1 (sourceName 1)))

def compile (f : CNF Nat) : CNF Nat := protect (PhaseHardness.compile f)

theorem compile_poly : ComputableInPolyTime compile encCNF encCNF :=
  protect_poly.comp PhaseHardness.compile_poly

theorem protect_clause_bound (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (protect f).length ≤ 20 + 14 * f.length := by
  have widenBound (r : Clause Nat) : (widen r).length ≤ 2 := by
    cases r with
    | nil => simp [widen]
    | cons l rest => cases rest <;> simp [widen]
  have lengthPayload : (payload f).length ≤ 2 * f.length := by
    rw [payload,List.length_flatMap]
    have maxWidth : ∀ m ∈ (f.relabel sourceName).map (fun r => (widen r).length), m ≤ 2 := by
      intro m hm
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
      exact widenBound r
    simpa [CNF.relabel,Nat.mul_comm] using List.sum_le_length_nsmul _ 2 maxWidth
  have lengthSpokes : (spokes f).length = 4 * (3 + f.numVars) := by
    have tally : (roots f).length = 3 + f.numVars := by
      simp [roots,CNF.length_distinctVars]
      omega
    have same : (fun v => (xorRows v).length) = (fun _ => 4) := rfl
    simp [spokes,List.length_flatMap,same,List.map_const',tally,Nat.mul_comm]
  have names := CNF.numVars_le_mul_length wide
  simp only [protect,privateRows,List.length_append,lengthSpokes,show ∀ p v, (copyRows p v).length = 4 from fun _ _ => rfl]
  omega

theorem compile_clause_bound (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (compile f).length ≤ 104 + 112 * f.length := by
  have extension := protect_clause_bound _ (PhaseHardness.compile_width f)
  have previous := PhaseHardness.compile_clause_bound f wide
  change (protect (PhaseHardness.compile f)).length ≤ _
  omega

theorem base_nonempty (f : CNF Nat) : [] ∉ PhaseHardness.compile f := by
  intro bad
  have h : [] ∈ localRows (PhaseHardness.compile f) (interior (PhaseHardness.compile f)) := by
    rwa [PhaseHardness.localRows_compile]
  obtain ⟨_,l,hl,_⟩ := mem_local.mp h
  exact List.not_mem_nil hl

theorem phase_on_compiled (f : CNF Nat) (a b : Bool) :
    PhasePossible (compile f) ports (interior (compile f)) a b ↔ a = b ∨ f.Satisfiable := by
  rw [PhasePossible,compile,localRows_protect (base_nonempty f) (PhaseHardness.compile_width f)]
  exact (protected_phase (PhaseHardness.compile f) a b).trans (PhaseHardness.phase_on_compile f a b)

theorem equality_on_compiled (f : CNF Nat) :
    ExactEquality (compile f) (ports,interior (compile f)) ↔ ¬ f.Satisfiable := by
  change (∀ a b, PhasePossible (compile f) ports (interior (compile f)) a b ↔ a = b) ↔ _
  simp only [phase_on_compiled]
  constructor
  · intro exactEq sat
    exact Bool.false_ne_true ((exactEq false true).mp (.inr sat))
  · exact fun unsat _ _ => or_iff_left unsat

def PinnedFixed (f : CNF Nat) (a b : Bool) : Prop :=
  let q := specification f ports (interior f) a b
  q.unitPropagate = q ∧ PureSweep.prepare q = q ∧ flood 1 q ports anchor = q.distinctVars ∧
    DemandedPhases.finishUnits q = none

def Promise (f : CNF Nat) : Prop := PhaseHardness.Promise f ∧
  f.unitPropagate = f ∧ PureSweep.prepare f = f ∧ ∀ a b : Bool, PinnedFixed f a b

theorem compile_promised (f : CNF Nat) : Promise (compile f) := by
  have noEmpty := base_nonempty f
  have wide := PhaseHardness.compile_width f
  obtain ⟨allowed,left,right⟩ := protect_layout noEmpty wide
  obtain ⟨noUnits,noPure⟩ := protect_fixed noEmpty wide
  refine ⟨⟨fun r hr => (protect_width noEmpty wide r hr).2,allowed,left,right,protect_flood _,
    (phase_on_compiled f false false).mpr (.inl rfl),(phase_on_compiled f true true).mpr (.inl rfl)⟩,
    noUnits,noPure,fun a b => ?_⟩
  unfold PinnedFixed compile
  rw [specification_protect noEmpty wide]
  exact ⟨(phase_fixed noEmpty wide a b).1,(phase_fixed noEmpty wide a b).2,
    phase_flood _ a b,phase_declines_binary noEmpty wide a b⟩

theorem P_eq_NP_if_fixed_equality_decider (d : CNF Nat → Bool)
    (poly : ComputableInPolyTime d encCNF encBool)
    (correct : ∀ f, Promise f → (d f = true ↔ ExactEquality f (ports,interior f)))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  have runtime := bool_not.comp (poly.comp compile_poly)
  have decision (f : CNF Nat) : (!d (compile f)) = true ↔ f.Satisfiable := by
    have answer := (correct _ (compile_promised f)).trans (equality_on_compiled f)
    cases h : d (compile f) <;> simp_all
  exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨fun f => !d (compile f),runtime,fun f => (decision f).symm⟩) enc

theorem P_eq_NP_iff_fixed_equality_decider : P encCNF = NP encCNF ↔
    ∃ d : CNF Nat → Bool, ComputableInPolyTime d encCNF encBool ∧
      ∀ f, Promise f → (d f = true ↔ ExactEquality f (ports,interior f)) := by
  constructor
  · intro h
    obtain ⟨d,poly,covers⟩ := PhaseHardness.P_eq_NP_iff_promised_equality_decider.mp h
    exact ⟨d,poly,fun f promised => covers f promised.1⟩
  · rintro ⟨d,poly,covers⟩
    exact P_eq_NP_if_fixed_equality_decider d poly covers encCNF

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.phase_on_compiled
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.compile_poly
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.compile_clause_bound
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.compile_promised
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.P_eq_NP_iff_fixed_equality_decider
