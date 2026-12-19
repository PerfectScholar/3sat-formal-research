import ResidualAffineSignalExteriorParityCutSummary

/-! Test one existential boundary signal by choosing a witness on each
positive profile and ruling out both signal values on each negative. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal

open Cslib Cslib.Logic.PL PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Phases)

set_option maxRecDepth 7600
set_option maxHeartbeats 3800000

abbrev Trial := Names × Phases
abbrev Input := Nat × SummaryInput

def put (h : Nat) (b : Bool) (p : Pins) : Pins := (h,b) :: p

def both (q : Nat × Phases) : Phases := q.2.map (put q.1 false) ++ q.2.map (put q.1 true)

def extend (q : Nat × Pins × List Phases) : List Phases :=
  q.2.2.map (put q.1 false q.2.1 :: ·) ++ q.2.2.map (put q.1 true q.2.1 :: ·)

def witnesses : Nat → Nat × Phases → List Phases
  | 0, q => if q.2.isEmpty then [[]] else []
  | cap + 1, q => if q.2.isEmpty then [[]] else
      extend (q.1,q.2.headD [],witnesses cap (q.1,q.2.tail))

def trial (q : Trial) (chosen : Phases) : Option State := summarize (q.1,chosen ++ q.2,chosen)

def search (cap : Nat) (q : Input) : Option State :=
  let task : Trial := (q.1 :: q.2.1,both (q.1,rejected q.2.2))
  (witnesses cap (q.1,q.2.2.2)).findSome? (trial task)

def summarizeWithSignal (q : Input) : Option State :=
  (ParityCut.summarizeWithParity q).orElse fun _ => search 7 q

def AdmitsOne (h : Nat) (g : State) (p : Pins) : Prop := ∃ b,Admits g (put h b p)

abbrev Lifts (h : Nat) (ps chosen : Phases) : Prop :=
  List.Forall₂ (fun p t => ∃ b,t = put h b p) ps chosen

private theorem mem_both {h : Nat} {ps : Phases} {p : Pins} :
    p ∈ both (h,ps) ↔ ∃ t ∈ ps,∃ b,p = put h b t := by
  simp only [both,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨t,used,rfl⟩ | ⟨t,used,rfl⟩)
    · exact ⟨t,used,false,rfl⟩
    · exact ⟨t,used,true,rfl⟩
  · rintro ⟨t,used,b,rfl⟩
    cases b
    · exact Or.inl ⟨t,used,rfl⟩
    · exact Or.inr ⟨t,used,rfl⟩

private theorem mem_extend {h : Nat} {p : Pins} {bank : List Phases} {row : Phases} :
    row ∈ extend (h,p,bank) ↔ ∃ b xs,xs ∈ bank ∧ row = put h b p :: xs := by
  simp only [extend,List.mem_append,List.mem_map]
  constructor
  · rintro (⟨xs,used,rfl⟩ | ⟨xs,used,rfl⟩)
    · exact ⟨false,xs,used,rfl⟩
    · exact ⟨true,xs,used,rfl⟩
  · rintro ⟨b,xs,used,rfl⟩
    cases b
    · exact Or.inl ⟨xs,used,rfl⟩
    · exact Or.inr ⟨xs,used,rfl⟩

theorem witnesses_exact (h cap : Nat) (ps chosen : Phases) :
    chosen ∈ witnesses cap (h,ps) ↔ ps.length ≤ cap ∧ Lifts h ps chosen := by
  induction cap generalizing ps chosen with
  | zero =>
    cases ps with
    | nil =>
      constructor
      · intro used
        cases List.mem_singleton.mp used
        exact ⟨Nat.le_refl 0,.nil⟩
      · rintro ⟨_,g⟩
        cases g
        exact List.mem_singleton_self _
    | cons p rest => simp [witnesses]
  | succ cap ih =>
    cases ps with
    | nil =>
      constructor
      · intro used
        cases List.mem_singleton.mp used
        exact ⟨Nat.zero_le _, .nil⟩
      · rintro ⟨_,g⟩
        cases g
        exact List.mem_singleton_self _
    | cons p rest =>
      change chosen ∈ extend (h,p,witnesses cap (h,rest)) ↔ _
      constructor
      · rintro used
        obtain ⟨b,tail,listed,rfl⟩ := mem_extend.mp used
        obtain ⟨bound,relation⟩ := (ih rest tail).mp listed
        exact ⟨Nat.succ_le_succ bound,.cons ⟨b,rfl⟩ relation⟩
      · rintro ⟨bound,relation⟩
        cases relation with
        | cons lead tail =>
          obtain ⟨b,rfl⟩ := lead
          exact mem_extend.mpr ⟨b,_,(ih _ _).mpr ⟨Nat.le_of_succ_le_succ bound,tail⟩,rfl⟩

theorem witnesses_count (h cap : Nat) (ps : Phases) : (witnesses cap (h,ps)).length ≤ 2 ^ cap := by
  induction cap generalizing ps with
  | zero => cases ps <;> simp [witnesses]
  | succ cap ih =>
    cases ps with
    | nil =>
      change 1 ≤ 2 ^ (cap + 1)
      have pos : 0 < 2 ^ (cap + 1) := by positivity
      omega
    | cons p rest =>
      have size := ih rest
      change (extend (h,p,witnesses cap (h,rest))).length ≤ _
      simp only [extend,List.length_append,List.length_map,pow_succ]
      omega

private theorem find_lift {h : Nat} {ps chosen : Phases} (placement : Lifts h ps chosen) {p : Pins}
    (used : p ∈ ps) : ∃ b,put h b p ∈ chosen := by
  induction placement with
  | nil => contradiction
  | cons lead tail ih =>
    obtain ⟨b,rfl⟩ := lead
    rcases List.mem_cons.mp used with rfl | old
    · exact ⟨b,List.mem_cons_self⟩
    · obtain ⟨key,hit⟩ := ih old
      exact ⟨key,List.mem_cons_of_mem _ hit⟩

private theorem lift_source {h : Nat} {ps chosen : Phases} (placement : Lifts h ps chosen) {t : Pins}
    (used : t ∈ chosen) : ∃ p ∈ ps,∃ b,t = put h b p := by
  induction placement with
  | nil => contradiction
  | cons lead tail ih =>
    obtain ⟨b,rfl⟩ := lead
    rcases List.mem_cons.mp used with rfl | old
    · exact ⟨_,List.mem_cons_self,b,rfl⟩
    · obtain ⟨p,hp,key,same⟩ := ih old
      exact ⟨p,List.mem_cons_of_mem _ hp,key,same⟩

private theorem select_lifts {h : Nat} {g : State} (ps : Phases)
    (all : ∀ p ∈ ps,AdmitsOne h g p) : ∃ chosen,Lifts h ps chosen ∧ ∀ t ∈ chosen,Admits g t := by
  induction ps with
  | nil => exact ⟨[],.nil,fun _ h => (List.not_mem_nil h).elim⟩
  | cons p rest ih =>
    obtain ⟨b,yes⟩ := all p List.mem_cons_self
    obtain ⟨tail,placed,accepted⟩ := ih fun t ht => all t (List.mem_cons_of_mem _ ht)
    exact ⟨put h b p :: tail,.cons ⟨b,rfl⟩ placed,
      fun t ht => (List.mem_cons.mp ht).elim (fun same => same.symm ▸ yes) (accepted t)⟩

private theorem search_data {cap h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (found : search cap (h,ns,phases,positive) = some g) :
    ∃ chosen,Lifts h positive chosen ∧
      summarize (h::ns,chosen ++ both (h,rejected (phases,positive)),chosen) = some g := by
  obtain ⟨chosen,used,done⟩ := List.exists_of_findSome?_eq_some found
  exact ⟨chosen,((witnesses_exact h cap positive chosen).mp used).2,done⟩

theorem search_exact {cap h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (found : search cap (h,ns,phases,positive) = some g) {p : Pins} (present : p ∈ phases) :
    AdmitsOne h g p ↔ p ∈ positive := by
  obtain ⟨chosen,placement,done⟩ := search_data found
  constructor
  · rintro ⟨b,yes⟩
    by_contra missing
    have bad : p ∈ rejected (phases,positive) := by simp [rejected,present,missing]
    have tested : put h b p ∈ chosen ++ both (h,rejected (phases,positive)) :=
      List.mem_append_right _ (mem_both.mpr ⟨p,bad,b,rfl⟩)
    obtain ⟨q,used,key,equal⟩ := lift_source placement ((summarize_exact done tested).mp yes)
    exact missing ((List.cons.inj equal).2.symm ▸ used)
  · intro used
    obtain ⟨b,seen⟩ := find_lift placement used
    exact ⟨b,(summarize_exact done (List.mem_append_left _ seen)).mpr seen⟩

theorem search_iff {cap h : Nat} {ns : Names} {phases positive : Phases}
    (included : positive ⊆ phases) (bound : positive.length ≤ cap) :
    (search cap (h,ns,phases,positive)).isSome = true ↔
      ∃ g : State,Scoped g (h::ns) ∧ ∀ p ∈ phases,AdmitsOne h g p ↔ p ∈ positive := by
  constructor
  · intro yes
    obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_,_,done⟩ := search_data hit
    exact ⟨g,(summarize_shape done).2,fun _ hp => search_exact hit hp⟩
  · rintro ⟨g,scope,exactAt⟩
    obtain ⟨chosen,placement,accept⟩ := select_lifts positive fun p used => (exactAt p (included used)).mpr used
    let extra := both (h,rejected (phases,positive))
    have valid : ∀ t ∈ chosen ++ extra,Admits g t ↔ t ∈ chosen := by
      intro t used
      constructor
      · intro model
        rcases List.mem_append.mp used with l | r
        · exact l
        · obtain ⟨p,reject,b,rfl⟩ := mem_both.mp r
          have atPhase : p ∈ phases ∧ p ∉ positive := by simpa [rejected] using reject
          exact (atPhase.2 ((exactAt p atPhase.1).mp ⟨b,model⟩)).elim
      · exact accept t
    have yes := (summarize_iff (ns := h::ns) (fun _ used => List.mem_append_left extra used)).mpr ⟨g,scope,valid⟩
    exact List.findSome?_isSome_iff.mpr ⟨chosen,(witnesses_exact h cap positive chosen).mpr ⟨bound,placement⟩,yes⟩

theorem search_shape {cap h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (found : search cap (h,ns,phases,positive) = some g) :
    Scoped g (h::ns) ∧ (∀ e ∈ g.1,e.vars.length ≤ ns.length + 1) := by
  obtain ⟨_,_,done⟩ := search_data found
  exact ⟨(summarize_shape done).2,summarize_affine_width done⟩

theorem stamp_setSignal {h : Nat} {ns : Names} (fresh : h ∉ ns) (b : Bool) (a : Nat → Bool) :
    (h::ns).map (fun v => (v,ParityCut.setSignal h b a v)) = put h b (ns.map fun v => (v,a v)) := by
  simp only [List.map_cons,put,ParityCut.setSignal,ite_true]
  congr 1
  apply List.map_congr_left
  intro v used
  rw [ite_eq_right (fun eq : v = h => fresh (eq ▸ used))]

theorem search_models {cap h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (fresh : h ∉ ns) (found : search cap (h,ns,phases,positive) = some g) (a : Nat → Bool)
    (used : (ns.map fun v => (v,a v)) ∈ phases) :
    (∃ b,Model g (ParityCut.setSignal h b a)) ↔ (ns.map fun v => (v,a v)) ∈ positive := by
  rw [← search_exact found used]
  apply exists_congr
  intro b
  rw [← stamp_setSignal fresh,ParityCut.admits_stamp (search_shape found).1]

theorem summarizeWithSignal_scope {h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (found : summarizeWithSignal (h,ns,phases,positive) = some g) : Scoped g (h::ns) := by
  cases old : ParityCut.summarizeWithParity (h,ns,phases,positive) with
  | none => exact (search_shape (by simpa only [summarizeWithSignal,old,Option.orElse_none] using found)).1
  | some prior =>
    have same : prior = g := Option.some.inj (by simpa only [summarizeWithSignal,old,Option.orElse_some] using found)
    subst prior
    exact (ParityCut.summarizeWithParity_shape old).1

theorem summarizeWithSignal_models {h : Nat} {ns : Names} {phases positive : Phases} {g : State}
    (fresh : h ∉ ns) (found : summarizeWithSignal (h,ns,phases,positive) = some g) (a : Nat → Bool)
    (used : (ns.map fun v => (v,a v)) ∈ phases) :
    (∃ b,Model g (ParityCut.setSignal h b a)) ↔ (ns.map fun v => (v,a v)) ∈ positive := by
  cases old : ParityCut.summarizeWithParity (h,ns,phases,positive) with
  | none => exact search_models fresh (by simpa only [summarizeWithSignal,old,Option.orElse_none] using found) a used
  | some prior =>
    have same : prior = g := Option.some.inj (by simpa only [summarizeWithSignal,old,Option.orElse_some] using found)
    subst prior
    exact ParityCut.summarizeWithParity_exact fresh old a used

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal
