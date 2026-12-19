import ResidualCyclicWindowAffineOneBitBranchNative

/-! A completely decided one-bit branch can be removed, leaving an exact
mixed instance that can be contracted again. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Board)
open TwoTerminal (Names outsideRows mem_local mem_outside)
open AffineRelativeBasis (holds_append)
open OneBitBranch (one bitAt pin blockQuery LeafFeasible restrictions)

set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

def within (ns : Names) (es : Rows) : Prop := ∀ r ∈ es,r.vars ⊆ ns

def projectWith (ns : Names) (es : Rows) (hidden : Names) : Rows :=
  AffineRows.run ns (AffineRows.normalize ns es) hidden

private theorem normalize_exact {ns : Names} (unique : ns.Nodup) {es : Rows}
    (visible : within ns es) (a : Nat → Bool) : (AffineRows.normalize ns es).Holds a ↔ es.Holds a := by
  unfold AffineRows.normalize
  rw [AffineRows.trim_eval]
  change (∀ e ∈ es.map (AffineRows.canonical ns),e.Holds a) ↔ ∀ e ∈ es,e.Holds a
  simp only [List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun he => AffineRows.canonical_eval e unique (visible e he) a

theorem projectWith_exact {ns : Names} (unique : ns.Nodup) {es : Rows}
    (visible : within ns es) (hidden : Names) (a : Nat → Bool) :
    (projectWith ns es hidden).Holds a ↔ ∃ b,Cofactor.AgreesOutside hidden b a ∧ es.Holds b := by
  unfold projectWith
  rw [AffineRows.run_exact unique (AffineRows.normalize_board ns es) hidden a]
  simp only [normalize_exact unique visible]

theorem projectWith_board (ns : Names) (es : Rows) (hidden : Names) :
    Board ns (projectWith ns es hidden) :=
  AffineRows.run_board (AffineRows.normalize_board ns es) hidden

theorem projectWith_length (ns : Names) (es : Rows) (hidden : Names) :
    (projectWith ns es hidden).length ≤ es.length :=
  (AffineRows.run_length ..).trans (AffineRows.normalize_length ..)

def contract (ns : Names) (s : State) (g : Names) (extra : Rows) : State :=
  (projectWith ns (s.1 ++ extra) g,outsideRows s.2 g)

private theorem one_support {es : Rows} {g : Names} {e : Eqn} (got : one es g = some e) :
    e = Pair.pad ∨ e ∈ es := by
  rcases (Pair.pack_support (OneBitBranch.one_axes got)).1 with eq | chosen
  · exact Or.inl eq
  · exact Or.inr (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist _ es).subset chosen))

theorem restrictions_within {ns : Names} {es : Rows} {g : Names} {e : Eqn}
    (visible : within ns es) (got : one es g = some e) (left right : Bool) :
    within ns (restrictions g e left right) := by
  have subset : e.vars ⊆ ns := by
    rcases one_support got with rfl | used
    · exact fun _ h => (List.not_mem_nil h).elim
    · exact visible e used
  have pins (b : Bool) : (OneBitBranch.pin g e b).vars ⊆ ns :=
    fun _ h => subset (List.mem_filter.mp h).1
  cases left <;> cases right <;>
    simp [within,restrictions,pins]

theorem restrictions_length (g : Names) (e : Eqn) (l r : Bool) :
    (restrictions g e l r).length ≤ 1 := by
  cases l <;> cases r <;> simp [restrictions]

theorem ordinary_join (f : CNF Nat) (g : Names) (a : Nat → Bool) :
    f.eval a = ((TwoTerminal.localRows f g).eval a && (outsideRows f g).eval a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro valid
    exact ⟨fun p hp => valid p (mem_local.mp hp).1,fun p hp => valid p (mem_outside.mp hp).1⟩
  · rintro ⟨h,k⟩ p hp
    by_cases hit : TwoTerminal.touches g p = true
    · exact h p (List.mem_filter.mpr ⟨hp,hit⟩)
    · exact k p (List.mem_filter.mpr ⟨hp,by simp [Bool.eq_false_iff.mpr hit]⟩)

theorem model_contract {s : State} {ns g : Names} {e : Eqn} {l r : Bool}
    (unique : ns.Nodup) (visible : within ns s.1) (got : one s.1 g = some e)
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (decided : ∀ b, (if b then r else l) = true ↔ LeafFeasible s g e b) :
    Satisfiable (contract ns s g (restrictions g e l r)) ↔ Satisfiable s := by
  let extra := restrictions g e l r
  have scope : within ns (s.1 ++ extra) := by
    intro row hr
    rcases List.mem_append.mp hr with old | added
    · exact visible row old
    · exact restrictions_within visible got l r row added
  have pmodel := projectWith_exact unique scope g
  constructor
  · rintro ⟨a,projected,body⟩
    change (outsideRows s.2 g).eval a = true at body
    obtain ⟨w,agree,joined⟩ := (pmodel a).mp projected
    have ⟨wa,more⟩ := (holds_append ..).mp joined
    have accepts := (OneBitBranch.restrictions_exact g e l r w).mp more
    obtain ⟨leaf,valid,good,bit⟩ := (decided (bitAt g e w)).mp accepts
    let c := CutStream.splice g leaf w
    have parityEq : CutStream.signature g (e,Pair.pad) leaf = CutStream.signature g (e,Pair.pad) w :=
      Prod.ext bit rfl
    have glues := (CutStream.splice_exact (OneBitBranch.one_axes got) valid wa).mpr parityEq
    have localEq : (TwoTerminal.localRows s.2 g).eval c = (TwoTerminal.localRows s.2 g).eval leaf :=
      CNF.eval_congr (fun v hv => by simp [c,CutStream.splice,inside hv])
    have outsideEq : (outsideRows s.2 g).eval c = (outsideRows s.2 g).eval a := by
      apply CNF.eval_congr
      intro v hv
      obtain ⟨p,hp,b,use⟩ := CNF.mem_vars.mp hv
      have outside := (mem_outside.mp hp).2 (v,b) use
      simpa [c,CutStream.splice,outside] using agree v outside
    exact ⟨c,glues,by
      rw [ordinary_join s.2 g c,localEq,outsideEq]
      simpa only [Bool.and_eq_true] using And.intro good body⟩
  · rintro ⟨a,ha,body⟩
    have parts : (TwoTerminal.localRows s.2 g).eval a = true ∧ (outsideRows s.2 g).eval a = true := by
      simpa only [ordinary_join s.2 g a,Bool.and_eq_true] using body
    have valid := (decided (bitAt g e a)).mpr ⟨a,ha,parts.1,rfl⟩
    have pinned : extra.Holds a := (OneBitBranch.restrictions_exact g e l r a).mpr valid
    have full : ((s.1 ++ extra) : Rows).Holds a := (holds_append ..).mpr ⟨ha,pinned⟩
    exact ⟨a,(pmodel a).mpr ⟨a,fun _ _ => rfl,full⟩,parts.2⟩

#print axioms projectWith_exact
#print axioms projectWith_board
#print axioms projectWith_length
#print axioms restrictions_within
#print axioms restrictions_length
#print axioms ordinary_join
#print axioms model_contract

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction
