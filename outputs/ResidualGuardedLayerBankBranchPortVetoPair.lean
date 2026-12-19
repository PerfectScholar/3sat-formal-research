import ResidualGuardedLayerBankBranchPortTernaryBinary
import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsOracle

/-! A pair has an exact binary replacement relative to the frame precisely
when each source veto has a short subclause entailed by the pair and frame. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

open Cslib.Logic.PL Cslib.Complexity
open BoundaryStates (MajorityClosed majority)
open GuardedCoreProjection (Projects)
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorChain (Fits)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
  (pinOK pinOK_exact)

set_option maxHeartbeats 1350000

abbrev Pair := Clause Nat × Clause Nat
abbrev Probe := Oracle × Pair
abbrev Rule := Pair × (CNF Nat × CNF Nat)

def accepts (f : CNF Nat) (p : Pair) (a : Assignment) : Prop :=
  f.eval a = true ∧ p.1.eval a = true ∧ p.2.eval a = true

def possible (p : Probe) (c : Clause Nat) : Bool :=
  p.2.1.any (fun l => p.2.2.any (fun r => pinOK (p.1,l :: r :: c.map opposite)))

def short (r : Clause Nat) : CNF Nat := JointPhaseHull.unaryRows r ++ JointPhaseHull.pairedRows r
def kept (p : Probe) (r : Clause Nat) : CNF Nat := (short r).filter (fun c => !possible p c)
def inspect (o : Oracle) (p : Pair) : Rule := (p,kept (o,p) p.1,kept (o,p) p.2)
def ripe (rule : Rule) : Bool := !rule.2.1.isEmpty && !rule.2.2.isEmpty

private theorem flipped_iff (a : Assignment) (l : Literal Nat) : (opposite l).eval a = true ↔ a l.1 = !l.2 := by
  cases l with
  | mk v b => cases b <;> simp [opposite,Literal.eval]

theorem possible_exact {f : CNF Nat} (width : Binary f) (p : Pair) (c : Clause Nat) :
    possible (build f,p) c = true ↔ ∃ a,accepts f p a ∧ c.eval a = false := by
  simp only [possible,List.any_eq_true]
  constructor
  · rintro ⟨l,hl,r,hr,ready⟩
    obtain ⟨a,valid,fit⟩ := (pinOK_exact width _).mp ready
    have readL := fit l List.mem_cons_self
    have readR := fit r (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨a,⟨valid,(Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp readL⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨r,hr,(Literal.eval_eq_true_iff ..).mp readR⟩⟩,
      (Clause.eval_eq_false_iff ..).mpr ?_⟩
    intro x used
    have listed : opposite x ∈ l :: r :: c.map opposite :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem used))
    exact (flipped_iff a x).mp (fit _ listed)
  · rintro ⟨a,⟨model,yesL,yesR⟩,no⟩
    obtain ⟨l,hl,valL⟩ := (Clause.eval_eq_true_iff ..).mp yesL
    obtain ⟨r,hr,valR⟩ := (Clause.eval_eq_true_iff ..).mp yesR
    refine ⟨l,hl,r,hr,(pinOK_exact width _).mpr ⟨a,model,?_⟩⟩
    intro x used
    simp only [List.mem_cons,List.mem_map] at used
    rcases used with rfl | rfl | ⟨y,hy,rfl⟩
    · exact (Literal.eval_eq_true_iff ..).mpr valL
    · exact (Literal.eval_eq_true_iff ..).mpr valR
    · exact (flipped_iff a y).mpr ((Clause.eval_eq_false_iff ..).mp no y hy)

theorem short_exact (r c : Clause Nat) : c ∈ short r ↔ c.length ≤ 2 ∧ c ⊆ r := by
  rcases c with _ | ⟨l,_ | ⟨t,_ | ⟨u,tail⟩⟩⟩ <;>
    simp [short,JointPhaseHull.unaryRows,JointPhaseHull.pairedRows,List.mem_flatMap,List.subset_def]

theorem kept_exact {f : CNF Nat} (width : Binary f) (p : Pair) (r c : Clause Nat) :
    c ∈ kept (build f,p) r ↔ c.length ≤ 2 ∧ c ⊆ r ∧ ∀ a,accepts f p a → c.eval a = true := by
  rw [kept,List.mem_filter,short_exact]
  constructor
  · rintro ⟨⟨small,sub⟩,no⟩
    refine ⟨small,sub,fun a fit => Bool.eq_true_of_not_eq_false fun bad => ?_⟩
    have live := (possible_exact width p c).mpr ⟨a,fit,bad⟩
    simp [live] at no
  · rintro ⟨small,sub,yes⟩
    refine ⟨⟨small,sub⟩,?_⟩
    cases live : possible (build f,p) c with
    | false => rfl
    | true =>
      obtain ⟨a,valid,off⟩ := (possible_exact width p c).mp live
      exact (Bool.false_ne_true (off.symm.trans (yes a valid))).elim

private theorem satisfied_super {a : Assignment} {c r : Clause Nat} (sub : c ⊆ r) (model : c.eval a = true) :
    r.eval a = true := by
  obtain ⟨l,here,val⟩ := (Clause.eval_eq_true_iff ..).mp model
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,sub here,val⟩

theorem inspect_sound {f : CNF Nat} (width : Binary f) (p : Pair) (ready : ripe (inspect (build f) p) = true)
    (a : Assignment) : accepts f p a ↔
      f.eval a = true ∧ (kept (build f,p) p.1).eval a = true ∧ (kept (build f,p) p.2).eval a = true := by
  have live : kept (build f,p) p.1 ≠ [] ∧ kept (build f,p) p.2 ≠ [] := by
    simpa [ripe,inspect,Bool.and_eq_true] using ready
  constructor
  · intro good
    exact ⟨good.1,(CNF.eval_eq_true_iff ..).mpr (fun c hc => ((kept_exact width p p.1 c).mp hc).2.2 _ good),
      (CNF.eval_eq_true_iff ..).mpr (fun c hc => ((kept_exact width p p.2 c).mp hc).2.2 _ good)⟩
  · rintro ⟨here,left,right⟩
    obtain ⟨r,atL⟩ := List.exists_mem_of_ne_nil _ live.1
    obtain ⟨s,atR⟩ := List.exists_mem_of_ne_nil _ live.2
    exact ⟨here,satisfied_super ((kept_exact width p p.1 r).mp atL).2.1 ((CNF.eval_eq_true_iff ..).mp left r atL),
      satisfied_super ((kept_exact width p p.2 s).mp atR).2.1 ((CNF.eval_eq_true_iff ..).mp right s atR)⟩

theorem short_consequence {R : Assignment → Prop} (closed : MajorityClosed R) {r : Clause Nat}
    (small : r.length ≤ 3) (yes : ∀ a,R a → r.eval a = true) :
    ∃ c ∈ short r,∀ a,R a → c.eval a = true := by
  classical
  by_cases fits : r.length ≤ 2
  · exact ⟨r,(short_exact ..).mpr ⟨fits,fun _ h => h⟩,yes⟩
  · have three : r.length = 3 := by omega
    obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp three
    by_contra! no
    have witness (u v : Literal Nat) (inU : u ∈ [x,y,z]) (inV : v ∈ [x,y,z]) :
        ∃ a,R a ∧ a u.1 = !u.2 ∧ a v.1 = !v.2 := by
      have member : [u,v] ∈ short [x,y,z] :=
        (short_exact ..).mpr ⟨by simp,by simpa using And.intro inU inV⟩
      obtain ⟨a,ha,h⟩ := no [u,v] member
      have denied := (Clause.eval_eq_false_iff ..).mp (Bool.eq_false_iff.mpr h)
      exact ⟨a,ha,denied u List.mem_cons_self,denied v (by simp)⟩
    obtain ⟨a,ha,ax,ay⟩ := witness x y (by simp) (by simp)
    obtain ⟨b,hb,bx,bz⟩ := witness x z (by simp) (by simp)
    obtain ⟨c,hc,cy,cz⟩ := witness y z (by simp) (by simp)
    have model := yes _ (closed a b c ha hb hc)
    have off : Clause.eval (fun v => majority (a v) (b v) (c v)) [x,y,z] = false := by
      apply (Clause.eval_eq_false_iff ..).mpr
      intro l used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl | rfl
      · simp only [ax,bx]; cases l.2 <;> simp [majority]
      · simp only [ay,cy]; cases l.2 <;> simp [majority]
      · simp only [bz,cz]; cases l.2 <;> simp [majority]
    exact Bool.false_ne_true (off.symm.trans model)

theorem inspect_complete {f : CNF Nat} (width : Binary f) (p : Pair)
    (small : p.1.length ≤ 3 ∧ p.2.length ≤ 3) (closed : MajorityClosed (accepts f p)) :
    ripe (inspect (build f) p) = true := by
  obtain ⟨r,seenR,entailedR⟩ := short_consequence closed small.1 (fun _ h => h.2.1)
  obtain ⟨s,seenS,entailedS⟩ := short_consequence closed small.2 (fun _ h => h.2.2)
  have left := (kept_exact width p p.1 r).mpr ⟨((short_exact ..).mp seenR).1,((short_exact ..).mp seenR).2,entailedR⟩
  have right := (kept_exact width p p.2 s).mpr ⟨((short_exact ..).mp seenS).1,((short_exact ..).mp seenS).2,entailedS⟩
  simp [ripe,inspect,List.ne_nil_of_mem left,List.ne_nil_of_mem right]

theorem inspect_iff_projected {f : CNF Nat} (width : Binary f) (p : Pair)
    (small : p.1.length ≤ 3 ∧ p.2.length ≤ 3) :
    ripe (inspect (build f) p) = true ↔ ∃ (g : CNF Nat) (visible : Names),
      Binary g ∧ ∀ a,Projects g visible a ↔ accepts f p a := by
  constructor
  · intro ready
    let g := f ++ kept (build f,p) p.1 ++ kept (build f,p) p.2
    have smallG : Binary g := by
      intro r used
      rcases List.mem_append.mp used with before | right
      · rcases List.mem_append.mp before with frame | left
        · exact width r frame
        · exact ((kept_exact width p p.1 r).mp left).1
      · exact ((kept_exact width p p.2 r).mp right).1
    have exactG (a : Assignment) : g.eval a = true ↔ accepts f p a := by
      simpa only [g,CNF.eval_append,Bool.and_eq_true,and_assoc] using (inspect_sound width p ready a).symm
    refine ⟨g,g.vars,smallG,fun a => ?_⟩
    constructor
    · rintro ⟨b,valid,agrees⟩
      exact (exactG a).mp ((CNF.eval_congr agrees).symm.trans valid)
    · intro valid
      exact ⟨a,(exactG a).mpr valid,fun _ _ => rfl⟩
  · rintro ⟨g,visible,narrow,exactRep⟩
    apply inspect_complete width p small
    intro a b c ha hb hc
    exact (exactRep _).mp (BinaryCoreSummary.projected_majority g visible narrow _ _ _
      ((exactRep a).mpr ha) ((exactRep b).mpr hb) ((exactRep c).mpr hc))

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair
