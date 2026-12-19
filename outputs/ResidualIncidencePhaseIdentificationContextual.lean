import ResidualIncidencePhaseIdentification
import ResidualGuardedPrivateEnvelopeNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (sharedRows)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_exact)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 1700000

def Fits (a : Nat → Bool) (p : Clause') : Prop := ∀ l ∈ p, a l.1 = l.2

def denialPins (r s : Clause') : Clause' := (r ++ s).map Std.Sat.Literal.negate

/-- One row is enough if none of its literals can be added to the pins. -/
def excludes (o : Oracle) (p row : Clause') : Bool :=
  row.all fun l => !ProjectedPins.Shared.check o (l :: p)

def blocked (o : Oracle) (out : Rows) (p : Clause') : Bool :=
  !ProjectedPins.Shared.check o p || out.any (excludes o p)

/-- Share the implication table across all pairs of false rows and all exterior rows. -/
def covers (base out keep₀ keep₁ : Rows) : Bool :=
  let o := CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build base
  keep₀.all fun r => keep₁.all fun s => blocked o out (denialPins r s)

def accepts (out : Rows) (data : Sheet) (flip : Bool) : Bool :=
  let keep₀ := phase false flip data.2
  let keep₁ := phase true (!flip) data.2
  covers (data.1 ++ phase false (!flip) data.2) out keep₀ keep₁ &&
    covers (data.1 ++ phase true flip data.2) out keep₀ keep₁

def context (f : Rows) (x y : Nat) : Rows × Sheet :=
  let out := sharedRows f x y
  (out,(binaryRows out,banks (CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.localRows f x y) x y))

def certifies (f : Rows) (x y : Nat) (flip : Bool) : Bool :=
  let (out,data) := context f x y
  accepts out data flip

private theorem fit_negated (a : Nat → Bool) (r : Clause') :
    Fits a (r.map Std.Sat.Literal.negate) ↔ r.eval a = false := by
  rw [Fits,List.forall_mem_map]
  have sign (l : Literal Nat) : a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : a v <;> simp [Std.Sat.Literal.negate,h]
  simp only [sign]
  constructor
  · intro denied
    apply Bool.eq_false_of_not_eq_true
    rintro yes
    obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    exact denied l used bit
  · intro no l used bit
    exact Bool.false_ne_true (no.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,bit⟩))

theorem denial_exact (a : Nat → Bool) (r s : Clause') :
    Fits a (denialPins r s) ↔ r.eval a = false ∧ s.eval a = false := by
  have split (x y : Clause') : Fits a (x ++ y) ↔ Fits a x ∧ Fits a y :=
    ⟨fun h => ⟨fun l hl => h l (List.mem_append_left _ hl),fun l hl => h l (List.mem_append_right _ hl)⟩,
      fun h l hl => (List.mem_append.mp hl).elim (h.1 l) (h.2 l)⟩
  rw [denialPins,List.map_append,split,fit_negated,fit_negated]

theorem excludes_exact {base : Rows} (width : ∀ r ∈ base,r.length ≤ 2) (p row : Clause') :
    excludes (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build base) p row = true ↔
      ¬ ∃ a, base.eval a = true ∧ Fits a p ∧ row.eval a = true := by
  simp only [excludes,List.all_eq_true]
  constructor
  · rintro every ⟨a,baseYes,pinYes,rowYes⟩
    obtain ⟨l,used,litYes⟩ := (Clause.eval_eq_true_iff ..).mp rowYes
    have fits : Fits a (l :: p) := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | old
      · exact litYes
      · exact pinYes k old
    have yes := (pins_exact width (l :: p)).mpr ⟨a,baseYes,fits⟩
    simpa [yes] using every l used
  · intro impossible l used
    rw [Bool.not_eq_true']
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,hb,hp⟩ := (pins_exact width (l :: p)).mp yes
    exact impossible ⟨a,hb,fun k hk => hp k (List.mem_cons_of_mem _ hk),
      (Clause.eval_eq_true_iff ..).mpr ⟨l,used,hp l (by simp)⟩⟩

theorem blocked_exact {base : Rows} (width : ∀ r ∈ base,r.length ≤ 2) (out : Rows) (p : Clause') :
    blocked (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build base) out p = true ↔
      (¬ ∃ a, base.eval a = true ∧ Fits a p) ∨
        ∃ row ∈ out, ¬ ∃ a, base.eval a = true ∧ Fits a p ∧ row.eval a = true := by
  simp only [blocked,Bool.or_eq_true_iff,List.any_eq_true,excludes_exact width,Bool.not_eq_true']
  exact or_congr (by
    exact Bool.eq_false_iff.trans (not_congr (pins_exact width p))) Iff.rfl

theorem covers_sound {base out keep₀ keep₁ : Rows} (width : ∀ r ∈ base,r.length ≤ 2)
    (hit : covers base out keep₀ keep₁ = true) {a : Nat → Bool}
    (hBase : base.eval a = true) (hOut : out.eval a = true) :
    keep₀.eval a = true ∨ keep₁.eval a = true := by
  by_contra missed
  obtain ⟨r,hr,ar⟩ := bad_row (fun h => missed (.inl h))
  obtain ⟨s,hs,as⟩ := bad_row (fun h => missed (.inr h))
  have denied := (blocked_exact width out (denialPins r s)).mp
    (List.all_eq_true.mp (List.all_eq_true.mp hit r hr) s hs)
  have pinned := (denial_exact a r s).mpr ⟨ar,as⟩
  rcases denied with only | ⟨row,used,extra⟩
  · exact only ⟨a,hBase,pinned⟩
  · exact extra ⟨a,hBase,pinned,(CNF.eval_eq_true_iff ..).mp hOut row used⟩

theorem covers_exact_of_one_extra {base out keep₀ keep₁ : Rows} (width : ∀ r ∈ base,r.length ≤ 2)
    (one : ∀ r ∈ out, r ∉ base → ∀ s ∈ out, s ∉ base → r = s) :
    covers base out keep₀ keep₁ = true ↔
      ∀ a, base.eval a = true → out.eval a = true → keep₀.eval a = true ∨ keep₁.eval a = true := by
  refine ⟨fun good _ => covers_sound width good,?_⟩
  intro complete
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro s hs
  apply (blocked_exact width out (denialPins r s)).mpr
  have impossible (a : Nat → Bool) (b : base.eval a = true)
      (pins : Fits a (denialPins r s)) (hOut : out.eval a = true) : False := by
    obtain ⟨ar,as⟩ := (denial_exact a r s).mp pins
    rcases complete a b hOut with h | h
    · exact Bool.false_ne_true (ar.symm.trans ((CNF.eval_eq_true_iff ..).mp h r hr))
    · exact Bool.false_ne_true (as.symm.trans ((CNF.eval_eq_true_iff ..).mp h s hs))
  by_cases extra : ∃ row ∈ out, row ∉ base
  · obtain ⟨row,used,missing⟩ := extra
    refine Or.inr ⟨row,used,?_⟩
    rintro ⟨a,b,pins,yes⟩
    apply impossible a b pins
    apply (CNF.eval_eq_true_iff ..).mpr
    intro clause hc
    by_cases present : clause ∈ base
    · exact (CNF.eval_eq_true_iff ..).mp b clause present
    · rw [one clause hc present row used missing]
      exact yes
  · apply Or.inl
    rintro ⟨a,b,pins⟩
    apply impossible a b pins
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row used
    by_contra h
    have present : row ∈ base := Classical.byContradiction (fun missing => extra ⟨row,used,missing⟩)
    exact h ((CNF.eval_eq_true_iff ..).mp b row present)

theorem covers_keeps_prior {base keep₀ keep₁ : Rows} (width : ∀ r ∈ base,r.length ≤ 2)
    (hit : covered base keep₀ keep₁ = true) (out : Rows) :
    covers base out keep₀ keep₁ = true := by
  have complete := (covered_exact width).mp hit
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro s hs
  apply (blocked_exact width out (denialPins r s)).mpr
  apply Or.inl
  rintro ⟨a,hBase,hp⟩
  obtain ⟨ar,as⟩ := (denial_exact a r s).mp hp
  rcases complete a hBase with h | h
  · exact Bool.false_ne_true (ar.symm.trans ((CNF.eval_eq_true_iff ..).mp h r hr))
  · exact Bool.false_ne_true (as.symm.trans ((CNF.eval_eq_true_iff ..).mp h s hs))

theorem accepts_sound {out frame : Rows} {b : Banks} {flip : Bool}
    (width : ∀ p q r, r ∈ frame ++ phase p q b → r.length ≤ 2)
    (hit : accepts out (frame,b) flip = true) {a : Nat → Bool}
    (hOut : out.eval a = true) (hFrame : frame.eval a = true)
    (witness : ∃ p q, (phase p q b).eval a = true) :
    ∃ p, (phase p (signedValue p flip) b).eval a = true := by
  rcases witness with ⟨p,q,model⟩
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
  have selected : (phase false flip b).eval a = true ∨ (phase true (!flip) b).eval a = true := by
    cases p
    · by_cases same : q = flip
      · exact .inl (same ▸ model)
      · have opposite : q = !flip := by cases q <;> cases flip <;> simp_all
        exact covers_sound (width false (!flip)) left (by simp [CNF.eval_append,hFrame,← opposite,model]) hOut
    · by_cases same : q = !flip
      · exact .inr (same ▸ model)
      · have opposite : q = flip := by cases q <;> cases flip <;> simp_all
        exact covers_sound (width true flip) right (by simp [CNF.eval_append,hFrame,← opposite,model]) hOut
  rcases selected with yes | yes
  · exact ⟨false,by cases flip <;> simpa [signedValue] using yes⟩
  · exact ⟨true,by cases flip <;> simpa [signedValue] using yes⟩

theorem accepts_exact_of_one_extra {out frame : Rows} {b : Banks} {flip : Bool}
    (width : ∀ p q r, r ∈ frame ++ phase p q b → r.length ≤ 2)
    (one : ∀ r ∈ out, r ∉ frame → ∀ s ∈ out, s ∉ frame → r = s) :
    accepts out (frame,b) flip = true ↔
      ∀ a, out.eval a = true → frame.eval a = true →
        (∃ p q, (phase p q b).eval a = true) →
        ∃ p, (phase p (signedValue p flip) b).eval a = true := by
  refine ⟨fun good _ => accepts_sound width good,?_⟩
  intro exactCover
  have each (p q : Bool) :
      covers (frame ++ phase p q b) out (phase false flip b) (phase true (!flip) b) = true := by
    have oneOff : ∀ r ∈ out, r ∉ frame ++ phase p q b →
        ∀ s ∈ out, s ∉ frame ++ phase p q b → r = s :=
      fun r hr nr s hs ns => one r hr (fun h => nr (List.mem_append_left _ h))
        s hs (fun h => ns (List.mem_append_left _ h))
    apply (covers_exact_of_one_extra (width p q) oneOff).mpr
    intro a model outside
    rw [CNF.eval_append,Bool.and_eq_true_iff] at model
    obtain ⟨k,selected⟩ := exactCover a outside model.1 ⟨p,q,model.2⟩
    cases k
    · exact .inl (by cases flip <;> simpa [signedValue] using selected)
    · exact .inr (by cases flip <;> simpa [signedValue] using selected)
  exact Bool.and_eq_true_iff.mpr ⟨each false (!flip),each true flip⟩

private theorem prepare_width {f : Rows} {x y : Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (p q : Bool) (r : Clause') (used : r ∈ (prepare f x y).1 ++ phase p q (prepare f x y).2) :
    r.length ≤ 2 :=
  (List.mem_append.mp used).elim (binary_frame_width _ _) (banks_binary width x y p q _)

theorem certifies_exact_of_one_wide {f : Rows} {x y : Nat} {flip : Bool} (width : ∀ r ∈ f,r.length ≤ 3)
    (one : ∀ r ∈ sharedRows f x y, 2 < r.length → ∀ s ∈ sharedRows f x y, 2 < s.length → r = s) :
    certifies f x y flip = true ↔
      ∀ a, (sharedRows f x y).eval a = true →
        (∃ p q, (phase p q (prepare f x y).2).eval a = true) →
        ∃ p, (phase p (signedValue p flip) (prepare f x y).2).eval a = true := by
  have long (r : Clause') (used : r ∈ sharedRows f x y) (excluded : r ∉ (prepare f x y).1) :
      2 < r.length := by
    by_contra h
    exact excluded (List.mem_filter.mpr ⟨used,decide_eq_true (Nat.le_of_not_gt h)⟩)
  have extras : ∀ r ∈ sharedRows f x y, r ∉ (prepare f x y).1 →
      ∀ s ∈ sharedRows f x y, s ∉ (prepare f x y).1 → r = s :=
    fun r hr nr s hs ns => one r hr (long r hr nr) s hs (long s hs ns)
  have ready := accepts_exact_of_one_extra (flip := flip) (prepare_width (x := x) (y := y) width) extras
  refine ⟨?_,?_⟩
  · intro cert a outside grants
    have frame : (prepare f x y).1.eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun _ used =>
        (CNF.eval_eq_true_iff ..).mp outside _ (List.mem_filter.mp used).1
    exact ready.mp cert a outside frame grants
  · intro full
    exact ready.mpr (fun a outside _ grants => full a outside grants)

theorem certifies_keeps_prior {f : Rows} {x y : Nat} {flip : Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (old : canIdentify (prepare f x y) flip = true) :
    certifies f x y flip = true := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp old
  exact Bool.and_eq_true_iff.mpr
    ⟨covers_keeps_prior (prepare_width (x := x) (y := y) width false (!flip)) first _,
      covers_keeps_prior (prepare_width (x := x) (y := y) width true flip) second _⟩

theorem certifies_projects {f : Rows} {x y : Nat} {flip : Bool}
    (width : ∀ r ∈ f,r.length ≤ 3) (apart : x ≠ y) (hit : certifies f x y flip = true)
    (a : Nat → Bool) :
    (∃ p, (identify f x y flip).eval (Function.update a x p) = true) ↔
      ∃ p q, f.eval (Function.update (Function.update a y q) x p) = true := by
  apply identify_projects_of_cover apart _ a
  intro b outside witness
  have frame : (prepare f x y).1.eval b = true :=
    (CNF.eval_eq_true_iff ..).mpr fun _ used =>
      (CNF.eval_eq_true_iff ..).mp outside _ (List.mem_filter.mp used).1
  exact accepts_sound (prepare_width (x := x) (y := y) width) hit outside frame witness

#print axioms denial_exact
#print axioms excludes_exact
#print axioms blocked_exact
#print axioms covers_sound
#print axioms covers_exact_of_one_extra
#print axioms accepts_exact_of_one_extra
#print axioms certifies_exact_of_one_wide
#print axioms certifies_keeps_prior
#print axioms certifies_projects

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Contextual
