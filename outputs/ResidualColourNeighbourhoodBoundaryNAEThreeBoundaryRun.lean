import ResidualColourNeighbourhoodBoundaryNAEThreeBoundary

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

def ordered (p : Pins) : Bool := decide (p.1 < p.2.1) && decide (p.2.1 < p.2.2)

def selected (q : Query) : List Names := (regions q).filter OneBoundary.fits

def assignment (p : Pins) (s : Names) (b : Bits) (w : List Bool) (v : Nat) : Bool :=
  if v == p.1 then false else if v == p.2.1 then b.1 else if v == p.2.2 then b.2 else value s w v

def wordAccepts (q : Query) (s : Names) (b : Bits) (w : List Bool) : Bool :=
  (localRows q.1 s).evalNAE (assignment q.2 s b w)

def armAccepts (q : Query) (s : Names) (b : Bits) : Bool :=
  (assignments 8 s).any (wordAccepts q s b)

theorem arm_accepts_exact {q : Query} {s : Names} (sorted : ordered q.2 = true)
    (listed : s ∈ regions q) (small : OneBoundary.fits s = true) (b : Bits) :
    armAccepts q s b = true ↔ atPhase (localRows q.1 s) q.2 b := by
  have less : q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by simpa [ordered] using sorted
  have xy := less.1
  have yz := less.2
  have yx : q.2.2.1 ≠ q.2.1 := Nat.ne_of_gt xy
  have zx : q.2.2.2 ≠ q.2.1 := Nat.ne_of_gt (xy.trans yz)
  have zy : q.2.2.2 ≠ q.2.2.1 := Nat.ne_of_gt yz
  have portValues (w : List Bool) : assignment q.2 s b w q.2.1 = false ∧
      assignment q.2 s b w q.2.2.1 = b.1 ∧ assignment q.2 s b w q.2.2.2 = b.2 := by
    simp [assignment,beq_iff_eq,yx,zx,zy]
  constructor
  · intro yes
    obtain ⟨w,_,valid⟩ := List.any_eq_true.mp yes
    obtain ⟨hx,hy,hz⟩ := portValues w
    exact ⟨assignment q.2 s b w,valid,by simp [phase,hx,hy,hz]⟩
  · intro yes
    let ref := assignment q.2 s b []
    obtain ⟨hx,hy,hz⟩ := portValues []
    have refPhase : phase q.2 ref = b := by simp [ref,phase,hx,hy,hz]
    obtain ⟨a,model,ax,ay,az⟩ := (phase_exact ..).mp (refPhase.symm ▸ yes)
    obtain ⟨wx,wy,wz⟩ := portValues (s.map a)
    apply List.any_eq_true.mpr
    refine ⟨s.map a,?_,?_⟩
    · rw [assignments_of_fits (of_decide_eq_true small),mem_bitWords,List.length_map]
    · apply (CNF.evalNAE_congr ?_).trans model
      intro v used
      rcases arm_names listed used with pinned | inside
      · rcases (by simpa [names] using pinned : v = q.2.1 ∨ v = q.2.2.1 ∨ v = q.2.2.2) with rfl | rfl | rfl
        exacts [wx.trans (ax.trans hx).symm,wy.trans (ay.trans hy).symm,wz.trans (az.trans hz).symm]
      · have away := region_excludes listed inside
        simp only [names,List.mem_cons,List.not_mem_nil,or_false,not_or] at away
        simp [assignment,value,beq_iff_eq,away,List.idxOf_lt_length_iff.mpr inside]

def permits (q : Query) (ns : List Names) (b : Bits) : Bool :=
  ns.all (fun s => armAccepts q s b)

def mask (q : Query) (ns : List Names) : Mask :=
  ((permits q ns (false,false),permits q ns (false,true)),
    (permits q ns (true,false),permits q ns (true,true)))

def replace (q : Query) (chosen : List Names) : Formula :=
  boundaryRows q.2 (mask q chosen) ++ outsideRows q.1 chosen.flatten

def fitsBudget (f g : Formula) : Bool :=
  decide (g.length ≤ f.length) && decide (g.vars.length ≤ f.vars.length)

def admissible (q : Query) (arms : List Names) : Bool :=
  ordered q.2 && !arms.isEmpty

def inspect (q : Query) : Option Formula :=
  let arms := selected q
  if admissible q arms then some (replace q arms) else none

theorem inspect_data {q : Query} {g : Formula} (done : inspect q = some g) :
    ordered q.2 = true ∧ selected q ≠ [] ∧ g = replace q (selected q) := by
  by_cases ready : admissible q (selected q) = true
  · have data : ordered q.2 = true ∧ selected q ≠ [] := by simpa [admissible] using ready
    have same : replace q (selected q) = g := by
      simpa only [inspect,ready,ite_true,Option.some.injEq] using done
    exact ⟨data.1,data.2,same.symm⟩
  · simp only [inspect,ready,ite_false,reduceCtorEq] at done

theorem selection_fits {q : Query} {s : Names} (chosen : s ∈ selected q) :
    s ∈ regions q ∧ OneBoundary.fits s = true := List.mem_filter.mp chosen

theorem permits_exact {q : Query} (sorted : ordered q.2 = true) (b : Bits) :
    permits q (selected q) b = true ↔ ∀ s ∈ selected q, atPhase (localRows q.1 s) q.2 b := by
  rw [permits,List.all_eq_true]
  exact forall_congr' (fun s => forall_congr' (fun found =>
    arm_accepts_exact sorted (selection_fits found).1 (selection_fits found).2 b))

private theorem append_nae (f g : Formula) (a : Nat → Bool) :
    (f ++ g).evalNAE a = (f.evalNAE a && g.evalNAE a) := by
  simp only [CNF.evalNAE,CNF.eval_append]
  ac_rfl

theorem inspect_projects {q : Query} {g : Formula} (done : inspect q = some g) (a : Nat → Bool) :
    g.evalNAE a = true ↔ ∃ b : Nat → Bool, (∀ x ∉ (selected q).flatten, b x = a x) ∧ q.1.evalNAE b = true := by
  obtain ⟨sorted,_,rfl⟩ := inspect_data done
  have lookupExact : lookup (mask q (selected q)) (phase q.2 a) = permits q (selected q) (phase q.2 a) := by
    generalize phase q.2 a = bits
    rcases bits with ⟨b,c⟩
    cases b <;> cases c <;> rfl
  rw [replace,append_nae,Bool.and_eq_true,boundary_exact,lookupExact,permits_exact sorted,and_comm]
  exact arms_exact q _ (fun _ h => (selection_fits h).1) a

theorem inspect_sat {q : Query} {g : Formula} (done : inspect q = some g) :
    g.NAESatisfiable ↔ q.1.NAESatisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (inspect_projects done a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨b,yes⟩
    exact ⟨b,(inspect_projects done b).mpr ⟨b,fun _ _ => rfl,yes⟩⟩

#print axioms arm_accepts_exact
#print axioms permits_exact
#print axioms inspect_projects
#print axioms inspect_sat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.ThreeBoundary
