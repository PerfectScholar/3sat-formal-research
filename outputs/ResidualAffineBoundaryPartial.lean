import ResidualAffineBoundaryCoverDiscovery

/-! Keep open CNF regions and contract independently certified affine regions. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut
open GuardedCoreProjection (Projects)
open CanonicalResidual.LinearTwoPinMinimum.BinaryFrame.GuardedMatchings

set_option maxHeartbeats 1350000

abbrev State := Equations × CNF Nat
abbrev Job := Equations × Distributed.Network
abbrev Report := CNF Nat × Option Equations

def withFrameNames (q : Job) : Distributed.Network := (anchored (XORSAT.labels q.1) q.2.1,q.2.2)

def response (p : Distributed.Network) (f : CNF Nat) : Option Equations := summary (region p f)

def answers (p : Distributed.Network) : List Report := p.2.map fun f => (f,response p f)

def kept (r : Report) : CNF Nat := if r.2.isSome then [] else r.1

def pending (p : Distributed.Network) : CNF Nat := (answers p).flatMap kept

def collect (q : Job) : State :=
  let rs := answers (withFrameNames q)
  (q.1 ++ rs.flatMap (fun r => r.2.getD []),q.2.1 ++ rs.flatMap kept)

theorem pending_mem {p : Distributed.Network} {r : Clause Nat} :
    r ∈ pending p ↔ ∃ f ∈ p.2, response p f = none ∧ r ∈ f := by
  simp only [pending,answers,List.flatMap_map,List.mem_flatMap]
  apply exists_congr
  intro f
  apply and_congr Iff.rfl
  cases response p f <;> simp [kept]

theorem collect_body_subset (q : Job) : (collect q).2 ⊆ Distributed.formula q.2 := by
  intro r used
  rcases List.mem_append.mp used with h | h
  · exact List.mem_append_left _ h
  · obtain ⟨f,hf,_,hr⟩ := pending_mem.mp h
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨f,hf,hr⟩)

theorem collect_length (q : Job) : (collect q).2.length ≤ (Distributed.formula q.2).length := by
  have packets (rs : List Report) : (rs.flatMap kept).length ≤ (rs.flatMap Prod.fst).length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have localBound : (kept r).length ≤ r.1.length := by cases h : r.2 <;> simp [kept,h]
      simpa only [List.flatMap_cons,List.length_append] using Nat.add_le_add localBound ih
  have joined := Nat.add_le_add_left (packets (answers (withFrameNames q))) q.2.1.length
  simpa [collect,Distributed.formula,answers,withFrameNames,List.flatMap_map,Function.comp_def,List.flatMap_id]
    using joined

theorem collect_board_scope {ns : List Nat} {q : Job} (core : Support.Local ns q.1)
    (formula : Envelope.BodyLocal ns (Distributed.formula q.2)) : Support.Local ns (collect q).1 := by
  intro e used v hv
  rcases List.mem_append.mp used with previous | new
  · exact core e previous hv
  obtain ⟨r,mem,belongs⟩ := List.mem_flatMap.mp new
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  change e ∈ (response (withFrameNames q) f).getD [] at belongs
  cases h : response (withFrameNames q) f with
  | none => simp [h] at belongs
  | some H =>
    rw [h,Option.getD_some] at belongs
    have border := (summary_exact h).1 e belongs hv
    obtain ⟨row,member,b,lit⟩ := CNF.mem_vars.mp (Distributed.boundary_mem.mp border).1
    exact formula row (List.mem_append_right _ (List.mem_flatten.mpr ⟨f,hf,member⟩)) (v,b) lit

private theorem forward {q : Job} {a : Assignment} (frame : q.1.Holds a)
    (model : (Distributed.formula q.2).eval a = true) : AffineUnitPropagation.Holds (collect q) a := by
  refine ⟨(holds_append ..).mpr ⟨frame,?_⟩,?_⟩
  · intro e used
    obtain ⟨r,mem,belongs⟩ := List.mem_flatMap.mp used
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    change e ∈ (response (withFrameNames q) f).getD [] at belongs
    cases h : response (withFrameNames q) f with
    | none => simp [h] at belongs
    | some H =>
      rw [h,Option.getD_some] at belongs
      have whole : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
        (CNF.eval_eq_true_iff ..).mp model c (List.mem_append_right _ (List.mem_flatten.mpr ⟨f,hf,hc⟩))
      exact ((summary_exact h).2 a).mpr ⟨a,whole,fun _ _ => rfl⟩ e belongs
  · exact (CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp model c (collect_body_subset q hc)

private theorem response_boundary {p : Distributed.Network} {f : CNF Nat} {H : Equations}
    (hit : response p f = some H) :
    Distributed.boundary (p.1 ++ pending p,p.2) f ⊆ Distributed.boundary p f := by
  intro v used
  obtain ⟨on,base | ⟨g,hg,diff,there⟩⟩ := Distributed.boundary_mem.mp used
  · obtain ⟨r,mem,b,lit⟩ := CNF.mem_vars.mp base
    rcases List.mem_append.mp mem with old | openRow
    · exact Distributed.boundary_mem.mpr ⟨on,.inl (CNF.mem_vars.mpr ⟨r,old,b,lit⟩)⟩
    · obtain ⟨g,hg,no,member⟩ := pending_mem.mp openRow
      have diff : g ≠ f := fun same => by simp [same,hit] at no
      exact Distributed.boundary_mem.mpr ⟨on,.inr ⟨g,hg,diff,CNF.mem_vars.mpr ⟨r,member,b,lit⟩⟩⟩
  · exact Distributed.boundary_mem.mpr ⟨on,.inr ⟨g,hg,diff,there⟩⟩

private theorem collect_retained_public (q : Job) {v : Nat} (name : v ∈ Envelope.alphabet (collect q)) :
    let p := withFrameNames q
    Distributed.Public (p.1 ++ pending p,p.2) v := by
  let p := withFrameNames q
  change Distributed.Public (p.1 ++ pending p,p.2) v
  have oldBase : p.1.vars ⊆ (CNF.vars (p.1 ++ pending p)) := by
    intro x used
    obtain ⟨r,mem,b,lit⟩ := CNF.mem_vars.mp used
    exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ mem,b,lit⟩
  rcases List.mem_append.mp name with eqn | raw
  · obtain ⟨e,he,hv⟩ := XORSAT.mem_labels.mp eqn
    rcases List.mem_append.mp he with earlier | added
    · exact .inl (oldBase (anchored_ports _ _ (XORSAT.mem_labels.mpr ⟨e,earlier,hv⟩)))
    obtain ⟨r,hr,belongs⟩ := List.mem_flatMap.mp added
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    change e ∈ (response p f).getD [] at belongs
    cases hit : response p f with
    | none => simp [hit] at belongs
    | some H =>
      rw [hit,Option.getD_some] at belongs
      have border := (summary_exact hit).1 e belongs hv
      obtain ⟨here,home | ⟨g,hg,diff,there⟩⟩ := Distributed.boundary_mem.mp border
      · exact .inl (oldBase home)
      · exact .inr ⟨f,hf,g,hg,diff,here,there⟩
  · obtain ⟨r,mem,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp raw)
    rcases List.mem_append.mp mem with base | remaining
    · exact .inl (oldBase (CNF.mem_vars.mpr ⟨r,List.mem_append_left _ base,b,lit⟩))
    · exact .inl (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ remaining,b,lit⟩)

theorem state_agree {q : State} {a b : Assignment} (same : ∀ v ∈ Envelope.alphabet q, b v = a v) :
    AffineUnitPropagation.Holds q b ↔ AffineUnitPropagation.Holds q a := by
  have board : Support.Local (Envelope.alphabet q) q.1 := (Envelope.input_scoped q).1
  have eval : q.2.eval b = q.2.eval a := CNF.eval_congr fun v hv =>
    same v (List.mem_append_right _ (CNF.mem_distinctVars.mpr hv))
  exact and_congr (Support.holds_agree board same) (by rw [eval])

theorem collect_exact (q : Job) (a : Assignment) :
    AffineUnitPropagation.Holds (collect q) a ↔ ∃ b, q.1.Holds b ∧
      (Distributed.formula q.2).eval b = true ∧ ∀ v ∈ Envelope.alphabet (collect q), b v = a v := by
  constructor
  · rintro ⟨board,body⟩
    let p := withFrameNames q
    let wide : Distributed.Network := (p.1 ++ pending p,p.2)
    have base : wide.1.eval a = true := by
      change (q.2.1 ++ pending p).eval a = true at body
      have rest : q.2.1.eval a = true ∧ (pending p).eval a = true := by
        simpa only [CNF.eval_append,Bool.and_eq_true] using body
      change (p.1 ++ pending p).eval a = true
      simp only [CNF.eval_append,Bool.and_eq_true]
      exact ⟨(anchored_eval ..).mpr rest.1,rest.2⟩
    have all (f : CNF Nat) (mem : f ∈ wide.2) : Projects f (Distributed.boundary wide f) a := by
      cases h : response p f with
      | none =>
        have model := (CNF.eval_eq_true_iff ..).mpr fun c hc =>
          (CNF.eval_eq_true_iff ..).mp body c (List.mem_append_right _ (pending_mem.mpr ⟨f,mem,h,hc⟩))
        exact ⟨a,model,fun _ _ => rfl⟩
      | some H =>
        have included : (f,response p f) ∈ answers p := List.mem_map_of_mem mem
        have fit : H.Holds a := by
          intro e he
          have present : e ∈ (f,response p f).2.getD [] := by simpa only [h,Option.getD_some] using he
          exact board e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,included,present⟩))
        obtain ⟨b,model,agree⟩ := ((summary_exact h).2 a).mp fit
        exact ⟨b,model,fun v hv => agree v (response_boundary h hv)⟩
    obtain ⟨b,model,agree⟩ := (Distributed.glue (p := wide) a).mp ⟨base,all⟩
    have prior : q.1.Holds b := by
      apply (Support.holds_agree (ns := XORSAT.labels q.1)
        (fun e he v hv => XORSAT.mem_labels.mpr ⟨e,he,hv⟩) ?_).mpr ((holds_append ..).mp board).1
      intro v hv
      apply agree v
      apply Or.inl
      have home : v ∈ p.1.vars := anchored_ports _ _ hv
      obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp home
      exact CNF.mem_vars.mpr ⟨r,List.mem_append_left _ hr,s,lit⟩
    have source : (Distributed.formula q.2).eval b = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      apply (CNF.eval_eq_true_iff ..).mp model r
      rcases List.mem_append.mp hr with home | part
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ home))
      · exact List.mem_append_right _ part
    exact ⟨b,prior,source,fun v used => agree v (collect_retained_public q used)⟩
  · rintro ⟨b,frame,model,same⟩
    exact (state_agree same).mp (forward frame model)

def onCut (q : State) (cut : List Nat) : State := collect (q.1,Automatic.layout (q.2,cut))

theorem onCut_exact (q : State) (cut : List Nat) (a : Assignment) :
    AffineUnitPropagation.Holds (onCut q cut) a ↔ ∃ b, AffineUnitPropagation.Holds q b ∧
      ∀ v ∈ Envelope.alphabet (onCut q cut), b v = a v := by
  have permutation := Automatic.layout_perm (q.2,cut)
  have eval (b : Assignment) : (Distributed.formula (Automatic.layout (q.2,cut))).eval b = true ↔
      q.2.eval b = true := by simp only [CNF.eval_eq_true_iff,permutation.mem_iff]
  simpa only [onCut,eval,AffineUnitPropagation.Holds,and_assoc] using collect_exact (q.1,Automatic.layout (q.2,cut)) a

theorem onCut_body_subset (q : State) (cut : List Nat) : (onCut q cut).2 ⊆ q.2 :=
  fun _ h => (Automatic.layout_perm (q.2,cut)).mem_iff.mp (collect_body_subset _ h)

theorem onCut_length (q : State) (cut : List Nat) : (onCut q cut).2.length ≤ q.2.length :=
  (collect_length _).trans (Nat.le_of_eq (Automatic.layout_perm (q.2,cut)).length_eq)

theorem onCut_scoped {q : State} {ns : List Nat} (scope : Envelope.Scoped ns q) (cut : List Nat) :
    Envelope.Scoped ns (onCut q cut) := by
  let perm := Automatic.layout_perm (q.2,cut)
  exact ⟨collect_board_scope scope.1 (fun _ h => scope.2 _ (perm.mem_iff.mp h)),
    fun _ h => scope.2 _ (onCut_body_subset q cut h)⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial
