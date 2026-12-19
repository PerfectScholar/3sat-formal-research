import ResidualSemanticSupportForcedFloodNative

/-! Independent subregions of a one-port pocket can be tested separately. -/
namespace CanonicalResidual.SemanticSupport.ForcedFlood

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows mem_local mem_outside flood)
open NeutralFlood (Fits pinned)

theorem flood_fits {k : Nat} {f : CNF Nat} {port seed : Nat} {inside : Names}
    (fit : Fits k f port inside) (active : inside ⊆ f.distinctVars) (start : seed ∈ inside) :
    let out := flood k f (port,port) seed
    seed ∈ out ∧ out ⊆ inside ∧ Fits k f port out := by
  dsimp only
  have away : seed ≠ port := fun eq => fit.2.1 (eq ▸ start)
  obtain ⟨found,_,off,unique⟩ := TwoTerminal.flood_spec (k := k) (f := f) (border := (port,port))
    (active start) ⟨away,away⟩
  let out := flood k f (port,port) seed
  have within : out ⊆ inside := TwoTerminal.flood_least fit.2.2.2 start
  have outBound : out.length ≤ k := by
    have sub : out.toFinset ⊆ inside.toFinset :=
      fun _ h => List.mem_toFinset.mpr (within (List.mem_toFinset.mp h))
    rw [← List.toFinset_card_of_nodup unique]
    exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans fit.2.2.1)
  have bound : inside.toFinset.card ≤ k + ([seed] : Names).toFinset.card :=
    (List.toFinset_card_le _).trans (by have h := fit.2.2.1; omega)
  have closed : TwoTerminal.Closed f (port,port) out :=
    TwoTerminal.grow_enough fit.2.2.2 k [seed] (by simpa) (by simpa using active start) bound
  exact ⟨found,within,List.ne_nil_of_mem found,fun h => (off _ h).1 rfl,outBound,closed⟩

private theorem pinned_sub {f : CNF Nat} {small large : Names} (sub : small ⊆ large) (port : Nat) (b : Bool) :
    pinned f port small b ⊆ pinned f port large b := by
  intro q hq
  obtain ⟨r,hr,miss,eq⟩ := CNF.mem_restrict.mp hq
  obtain ⟨used,l,hl,inSmall⟩ := mem_local.mp hr
  exact CNF.mem_restrict.mpr ⟨r,mem_local.mpr ⟨used,l,hl,sub inSmall⟩,miss,eq⟩

theorem pinned_floods_exact {k : Nat} {f : CNF Nat} {port : Nat} {inside : Names}
    (fit : Fits k f port inside) (active : inside ⊆ f.distinctVars) (b : Bool) :
    (pinned f port inside b).Satisfiable ↔
      ∀ seed ∈ inside, (pinned f port (flood k f (port,port) seed) b).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩ seed start
    have sub := pinned_sub (f := f) (flood_fits fit active start).2.1 port b
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (sub hr)⟩
  · intro one
    let a : Nat → Bool := fun _ => b
    let rs := inside.map (flood k f (port,port))
    let frame : CNF Nat := [[(port,b)]]
    have covered : inside ⊆ rs.flatten := by
      intro v hv
      exact List.mem_flatten.mpr ⟨_,List.mem_map_of_mem hv,(flood_fits fit active hv).1⟩
    have within : rs.flatten ⊆ inside := by
      intro v hv
      obtain ⟨ns,used,hit⟩ := List.mem_flatten.mp hv
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
      exact (flood_fits fit active hs).2.1 hit
    have stable : ∀ v ∈ frame.vars, v ∉ rs.flatten := by
      intro v hv hit
      have same : v = port := by simpa [frame,CNF.vars] using hv
      exact fit.2.1 (same ▸ within hit)
    have safe : ∀ ns ∈ rs, ∀ w, frame.eval w = true → Extends (localRows (localRows f inside) ns) ns w := by
      intro ns used w model
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
      have atPort : w port = b := by simpa [frame,CNF.eval_cons,Clause.eval_cons,Literal.eval] using model
      let out := flood k f (port,port) s
      have can : (pinned f port out (w port)).Satisfiable := by rw [atPort]; exact one s hs
      obtain ⟨m,agree,ok⟩ := (NeutralFlood.pinned_extends (flood_fits fit active hs).2.2 w).mp can
      refine ⟨m,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      obtain ⟨inner,l,hl,hit⟩ := mem_local.mp hr
      exact (CNF.eval_eq_true_iff ..).mp ok r (mem_local.mpr ⟨(mem_local.mp inner).1,l,hl,hit⟩)
    have noOutside : outsideRows (localRows f inside) rs.flatten = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      obtain ⟨seen,off⟩ := mem_outside.mp hr
      obtain ⟨_,l,hl,inRegion⟩ := mem_local.mp seen
      exact off l hl (covered inRegion)
    have aModel : frame.eval a = true := by simp [frame,a,CNF.eval_cons,Clause.eval_cons,Literal.eval]
    obtain ⟨w,agree,model⟩ := (guarded_outside_exact a stable safe aModel).mp (by simp [noOutside])
    exact (NeutralFlood.pinned_extends fit a).mpr ⟨w,fun v off => agree v (fun h => off (within h)),model⟩

theorem learns_unit_of_pocket {k : Nat} {f : CNF Nat} {port : Nat} {inside : Names}
    (fit : Fits k f port inside) (active : inside ⊆ f.distinctVars) (portActive : port ∈ f.distinctVars)
    (b : Bool) (live : (pinned f port inside b).Satisfiable) (dead : ¬(pinned f port inside (!b)).Satisfiable) :
    [(port,b)] ∈ guards (plans k f) := by
  classical
  have allBad : ¬ ∀ seed ∈ inside, (pinned f port (flood k f (port,port) seed) (!b)).Satisfiable :=
    fun h => dead ((pinned_floods_exact fit active (!b)).mpr h)
  push Not at allBad
  obtain ⟨seed,start,bad⟩ := allBad
  let out := flood k f (port,port) seed
  have ready : Fits k f port out := (flood_fits fit active start).2.2
  have good : (pinned f port out b).Satisfiable := (pinned_floods_exact fit active b).mp live seed start
  have scanGood := (TwoTerminal.scan_false_iff_sat (NeutralFlood.pinned_size ready b)).mpr good
  have scanBad : Probe.scan k (pinned f port out (!b)) = true := by
    cases h : Probe.scan k (pinned f port out (!b))
    · exact (bad ((TwoTerminal.scan_false_iff_sat (NeutralFlood.pinned_size ready _)).mp h)).elim
    · rfl
  have endpoint : (port,seed) ∈ TwoTerminal.endpointPairs f.distinctVars :=
    List.mem_flatMap.mpr ⟨port,portActive,List.mem_map_of_mem (active start)⟩
  have layout := (NeutralFlood.layout_iff ..).mpr ready
  apply List.mem_dedup.mpr
  refine List.mem_flatMap.mpr ⟨offer k f (port,seed),List.mem_map_of_mem endpoint,?_⟩
  change [(port,b)] ∈ (profile k f port out).2
  cases b <;> simp_all [profile,summarize]

end CanonicalResidual.SemanticSupport.ForcedFlood
