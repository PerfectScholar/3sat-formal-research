import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContext

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context

open Cslib.Logic.PL
open SourceBackdoor (Names)
open TwoTerminal (localRows)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary)

set_option maxHeartbeats 1200000

/-- Agreement on the selected names determines the entire boundary on models of the scaffold. -/
def Determines (base : CNF Nat) (ports keys : Names) : Prop :=
  ∀ a b : Nat → Bool, base.eval a = true → base.eval b = true →
    (∀ v ∈ keys, a v = b v) → ∀ v ∈ ports, a v = b v

private theorem phase_eq_of_agree {names : Names} {a b : Nat → Bool}
    (same : ∀ v ∈ names, a v = b v) :
    names.map (fun v => (v,a v)) = names.map (fun v => (v,b v)) :=
  List.map_congr_left (fun v hv => congrArg (v,·) (same v hv))

private theorem agree_of_phase_eq {names : Names} {a b : Nat → Bool}
    (same : names.map (fun v => (v,a v)) = names.map (fun v => (v,b v))) :
    ∀ v ∈ names, a v = b v := by
  induction names with
  | nil => simp
  | cons h tail ih =>
    obtain ⟨sameHead,sameTail⟩ := List.cons.inj same
    intro v lv
    rcases List.mem_cons.mp lv with rfl | inside
    · exact congrArg Prod.snd sameHead
    · exact ih sameTail _ inside

theorem projection_keys_count {base : CNF Nat} {ports keys : Names} (thin : ProjectedPins.Binary base)
    (determines : Determines base ports keys) :
    (ProjectedPins.projection base ports).length ≤ 2 ^ keys.length := by
  classical
  let all := ProjectedPins.projection base ports
  let witness (p : {x // x ∈ all}) :=
    ((ProjectedPins.projection_exact thin ports p.1).mp p.2).choose
  let key (p : {x // x ∈ all}) : Pins := keys.map fun v => (v,witness p v)
  have model (p : {x // x ∈ all}) : base.eval (witness p) = true ∧
      p.1 = ports.map fun v => (v,witness p v) :=
    ((ProjectedPins.projection_exact thin ports p.1).mp p.2).choose_spec
  have separate : Function.Injective key := by
    intro p q same
    apply Subtype.ext
    rw [(model p).2,(model q).2]
    exact phase_eq_of_agree (determines _ _ (model p).1 (model q).1 (agree_of_phase_eq same))
  have inKeys : all.attach.map key ⊆ ProjectedPins.projection base keys := by
    intro row hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact (ProjectedPins.projection_exact thin keys _).mpr ⟨witness p,(model p).1,rfl⟩
  have nodup : (all.attach.map key).Nodup :=
    ((ProjectedPins.projection_nodup base ports).attach).map separate
  exact (by simpa only [List.length_map,List.length_attach,all] using nodup.length_le_of_subset inKeys :
    (ProjectedPins.projection base ports).length ≤ (ProjectedPins.projection base keys).length).trans
    (ProjectedPins.projection_length_le base keys)

private theorem denies_iff (keys : Names) (a b : Nat → Bool) :
    Clause.eval a (keys.map fun v => (v,!b v)) = true ↔ ¬ ∀ v ∈ keys, a v = b v := by
  classical
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,hv⟩ agrees
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp hl
    have bad := (agrees v vm).symm.trans hv
    change b v = !b v at bad
    cases value : b v <;> simp [value] at bad
  · intro differs
    push Not at differs
    obtain ⟨v,vm,bad⟩ := differs
    exact ⟨(v,!b v),List.mem_map_of_mem vm,Bool.eq_not_of_ne bad⟩

theorem binary_keys_summarize {base : CNF Nat} {ports keys : Names} {positive : Phases}
    (thin : ProjectedPins.Binary base) (within : keys ⊆ ports) (small : keys.length ≤ 2)
    (determines : Determines base ports keys) (included : positive ⊆ ProjectedPins.projection base ports) :
    (summarize ports (ProjectedPins.projection base ports) positive).isSome = true := by
  classical
  let all := ProjectedPins.projection base ports
  let witness (p : {x // x ∈ all}) :=
    ((ProjectedPins.projection_exact thin ports p.1).mp p.2).choose
  have model (p : {x // x ∈ all}) : base.eval (witness p) = true ∧
      p.1 = ports.map fun v => (v,witness p v) :=
    ((ProjectedPins.projection_exact thin ports p.1).mp p.2).choose_spec
  let denyOn (p : {x // x ∈ all}) : Clause Nat := keys.map fun v => (v,!witness p v)
  let g : CNF Nat := (all.attach.filter fun p => !positive.contains p.1).map denyOn
  have limits (p : {x // x ∈ all}) : ∀ l ∈ denyOn p, l.1 ∈ ports := by
    rintro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact within hv
  have shape : ∀ r ∈ g, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ ports := by
    intro r used
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
    exact ⟨by simpa only [denyOn,List.length_map] using small,limits p⟩
  apply summarize_iff included |>.mpr
  refine ⟨g,shape,?_⟩
  intro p hp
  let entry : {x // x ∈ all} := ⟨p,hp⟩
  have pins := (model entry).2
  change p = _ at pins
  have same : accepts g p = g.eval (witness entry) := by
    have result := accepts_exact (fun r hr => (shape r hr).2) (witness entry)
    exact pins.symm ▸ result
  rw [same]
  constructor
  · intro yes
    by_contra bad
    have seen : entry ∈ all.attach.filter (fun x : {x // x ∈ all} => !positive.contains x.1) := by
      simp [entry,bad]
    have holds := (CNF.eval_eq_true_iff _ _).mp yes _ (List.mem_map_of_mem seen)
    exact (denies_iff keys _ _).mp holds (fun _ _ => rfl)
  · intro yes
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro r hr
    obtain ⟨other,picked,rfl⟩ := List.mem_map.mp hr
    apply (denies_iff keys _ _).mpr
    intro agree
    have portsAgree := determines _ _ (model entry).1 (model other).1 agree
    have samePins : p = other.1 := pins.trans ((phase_eq_of_agree portsAgree).trans (model other).2.symm)
    have no : other.1 ∉ positive := by simpa using (List.mem_filter.mp picked).2
    exact no (samePins ▸ yes)

theorem inspect_of_binary_keys {cap : Nat} {base f : CNF Nat} {ports keys : Names}
    (thin : ProjectedPins.Binary base) (within : keys ⊆ ports) (small : keys.length ≤ 2) (budget : 4 ≤ cap)
    (determines : Determines base ports keys) {xs : Names} (cover : SourceBackdoor.choose f = some xs) :
    ∃ g, inspect cap base f ports = some g := by
  let phases := ProjectedPins.projection base ports
  have count : phases.length ≤ cap := (projection_keys_count thin determines).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) small).trans budget)
  have listed := ProjectedPins.run_complete thin count
  let positive := select phases (bodies f (interior ports xs))
  have included : positive ⊆ phases := fun _ h => (List.mem_filter.mp h).1
  have good := binary_keys_summarize thin within small determines included
  change (summarize ports phases positive).isSome = true at good
  cases emitted : summarize ports phases positive with
  | none => simp [emitted] at good
  | some g =>
    refine ⟨g,?_⟩
    change ProjectedPins.run (base,cap) ports = some phases at listed
    simp only [inspect,read,listed,Option.bind_some,cover,Option.map_some,show
      summarize ports phases (select phases (bodies f (interior ports xs))) = some g from emitted]

theorem compile_of_binary_keys {cap : Nat} {f : CNF Nat} (budget : 4 ≤ cap)
    (wide : ∀ r ∈ f, r.length ≤ 3)
    (localKeys : ∀ b ∈ regions (ternary f), ∃ keys : Names,
      keys ⊆ boundary (binaryRows f).distinctVars b ∧ keys.length ≤ 2 ∧
        Determines (binaryRows f) (boundary (binaryRows f).distinctVars b) keys)
    (localCover : ∀ b ∈ regions (ternary f), ∃ xs, SourceBackdoor.choose (localRows (ternary f) b) = some xs) :
    ∃ g, compile cap f = some g := by
  let base := binaryRows f
  have ready : (build cap base (ternary f) base.distinctVars).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro report included
    obtain ⟨block,hb,rfl⟩ := List.mem_map.mp included
    obtain ⟨keys,scope,count,determined⟩ := localKeys block hb
    obtain ⟨xs,chosen⟩ := localCover block hb
    have exactReport : ∃ g, packet cap base (ternary f) base.distinctVars block = some g :=
      inspect_of_binary_keys (fun r hr => (mem_binary.mp hr).2) scope count budget determined chosen
    obtain ⟨g,hg⟩ := exactReport
    simp [hg]
  exact ⟨assemble base (build cap base (ternary f) base.distinctVars),
    by simp only [compile,(SourceBackdoor.narrow_iff f).mpr wide,ite_true,finish,show
      (build cap (binaryRows f) (ternary f) (binaryRows f).distinctVars).all Option.isSome = true from ready,base]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
