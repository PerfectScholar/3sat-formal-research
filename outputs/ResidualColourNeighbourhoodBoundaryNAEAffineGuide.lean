import ResidualColourNeighbourhoodBoundaryNAEGuidedAutarkyNative
import ResidualColourNeighbourhoodBoundaryNAEPrefixPairChoicesFixed

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary.Affine (Board)
open PhaseJoin.AffineClauseLearning (pin pin_exact)
open AffineSubsumption (mix_literals mix_triple unequal_exact)

set_option maxRecDepth 21400
set_option maxHeartbeats 6800000

/-- Binary rows need odd literal parity. For ternary rows, even literal parity leaves
    the all-false pattern as the single forbidden word. -/
def rowEquation (r : Row) : AffineEquation Nat :=
  ⟨r.map Prod.fst,(r.map (fun l => !l.2)).sum + decide (r.length = 2)⟩

def chart (f : Formula) : XORSAT.System := f.map rowEquation

def reported (s : Board) : Bool :=
  XORSAT.solve s.1 && (AffineSubsumption.trim s).2.isEmpty

def undecidedRows (f : Formula) : Formula := (AffineSubsumption.trim (chart f,f)).2

def accepts (f : Formula) : Bool :=
  match undecidedRows f with
  | [] => XORSAT.solve (chart f)
  | r :: _ => r.any (fun l => reported (pin l :: chart f,f))

def Covers (e : XORSAT.System) (f : Formula) : Prop :=
  XORSAT.Satisfiable e ∧ ∀ a, e.Holds a → f.evalNAE a = true

def HasAffineGuide (f : Formula) : Prop :=
  ∃ e : AffineEquation Nat, Covers (e :: chart f) f

private theorem trim_empty_iff (s : Board) :
    (AffineSubsumption.trim s).2 = [] ↔ ∀ a, s.1.Holds a → s.2.evalNAE a = true := by
  constructor
  · intro empty a valid
    have good : FourBoundary.Affine.Joint.Holds (AffineSubsumption.trim s) a := by
      change s.1.Holds a ∧ (AffineSubsumption.trim s).2.evalNAE a = true
      exact ⟨valid,by rw [empty]; rfl⟩
    exact ((AffineSubsumption.trim_exact s a).mp good).2
  · intro all
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r left
    obtain ⟨used,kept⟩ := List.mem_filter.mp left
    have implied := (AffineSubsumption.discharged_exact s used).mpr
      (fun a valid => (models_iff ..).mp (all a valid) r used)
    simp [implied] at kept

theorem reported_exact (s : Board) : reported s = true ↔ Covers s.1 s.2 := by
  simp only [reported,Covers,Bool.and_eq_true,XORSAT.solve_eq_true_iff,List.isEmpty_iff]
  rw [trim_empty_iff]

theorem binary_chart (a : Nat → Bool) (l m : Lit) :
    (rowEquation [l,m]).Holds a ↔ Mix a [l,m] := by
  obtain ⟨x,p⟩ := l
  obtain ⟨y,q⟩ := m
  cases p <;> cases q <;> cases hx : a x <;> cases hy : a y <;>
    simp [rowEquation,AffineEquation.Holds,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,
      Bool.add_eq_xor,hx,hy]

theorem ternary_chart (a : Nat → Bool) (l m r : Lit) :
    (rowEquation [l,m,r]).Holds a ↔ (l.eval a + m.eval a + r.eval a) = false := by
  obtain ⟨x,p⟩ := l
  obtain ⟨y,q⟩ := m
  obtain ⟨z,t⟩ := r
  cases p <;> cases q <;> cases t <;> cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [rowEquation,AffineEquation.Holds,Literal.eval,Bool.add_eq_xor,hx,hy,hz]

theorem mix_from_sum (x y z : Bool) :
    x + y + z = false → (x ^^ y = true ↔ z = true) := by
  cases x <;> cases y <;> cases z <;> decide

theorem bad_ternary (a : Nat → Bool) (l m r : Lit)
    (parity : (rowEquation [l,m,r]).Holds a) (bad : ¬ Mix a [l,m,r]) :
    l.eval a = false ∧ m.eval a = false ∧ r.eval a = false := by
  have even := (ternary_chart ..).mp parity
  rw [mix_triple] at bad
  cases p : l.eval a <;> cases q : m.eval a <;> cases t : r.eval a <;>
    simp_all [AffineSubsumption.difference,Bool.add_eq_xor]

private theorem chart_holds {f : Formula} {r : Row} {a : Nat → Bool}
    (holds : (chart f).Holds a) (used : r ∈ f) : (rowEquation r).Holds a :=
  holds _ (List.mem_map_of_mem used)

private theorem add_three_eval (l : Lit) (a b c : Nat → Bool) :
    l.eval (a+b+c) = l.eval a + l.eval b + l.eval c := by
  obtain ⟨x,sign⟩ := l
  cases sign <;> cases p : a x <;> cases q : b x <;> cases t : c x <;>
    simp [Literal.eval,Pi.add_apply,Bool.add_eq_xor,p,q,t]

private theorem add_three_parity (ns : List Nat) (a b c : Nat → Bool) :
    (ns.map (a+b+c)).sum = (ns.map a).sum + (ns.map b).sum + (ns.map c).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply,ih]
    abel

theorem gate_swap {e : AffineEquation Nat} {a b c : Nat → Bool}
    (yes : e.Holds a) (off₀ : ¬ e.Holds b) (off₁ : ¬ e.Holds c) :
    e.Holds (a+b+c) := by
  unfold AffineEquation.Holds at *
  rw [add_three_parity,yes]
  generalize (e.vars.map b).sum = u at *
  generalize (e.vars.map c).sum = v at *
  cases e.rhs <;> cases u <;> cases v <;> simp_all [Bool.add_eq_xor]

/-- On a missed ternary row, any successful affine cut equals setting one of the
    three literals true throughout the base chart. -/
theorem single_literal_equivalent {f : Formula} {u v w : Lit} {e : AffineEquation Nat}
    (listed : [u,v,w] ∈ f) (bad : ∃ a, (chart f).Holds a ∧ ¬ Mix a [u,v,w])
    (works : Covers (e :: chart f) f) :
    ∃ l ∈ ([u,v,w] : Row), ∀ a, (chart f).Holds a → (e.Holds a ↔ l.eval a = true) := by
  obtain ⟨n,baseN,badN⟩ := bad
  have refN := bad_ternary n u v w (chart_holds baseN listed) badN
  obtain ⟨⟨g,good⟩,all⟩ := works
  have offN : ¬ e.Holds n := fun yes =>
    badN ((models_iff ..).mp (all n (fun r hr => (List.mem_cons.mp hr).elim
      (fun eq => eq.symm ▸ yes) (baseN r))) _ listed)
  have safeRow (a : Nat → Bool) (h : AffineSystem.Holds (e :: chart f) a) : Mix a [u,v,w] :=
    (models_iff ..).mp (all a h) _ listed
  have finish (lit : Lit) (inRef : lit ∈ ([u,v,w] : Row)) (off : lit.eval n = false)
      (forced : ∀ x, AffineSystem.Holds (e :: chart f) x → lit.eval x = true) :
      ∃ l ∈ ([u,v,w] : Row), ∀ a, (chart f).Holds a → (e.Holds a ↔ l.eval a = true) := by
    refine ⟨lit,inRef,fun x baseX => ⟨fun yes => forced x (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | used
      · exact yes
      · exact baseX r used),fun on => ?_⟩⟩
    by_contra offX
    have baseG : (chart f).Holds g := fun r hr => good r (List.mem_cons_of_mem _ hr)
    have yesG : e.Holds g := good e List.mem_cons_self
    have baseNew : (chart f).Holds (g+x+n) :=
      (isPolymorphism_parity_iff.mp (chart f).isPolymorphism_parity) _ baseG _ baseX _ baseN
    have model : AffineSystem.Holds (e :: chart f) (g+x+n) := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | used
      · exact gate_swap yesG offX offN
      · exact baseNew r used
    have clash := forced _ model
    rw [add_three_eval,forced _ good,on,off] at clash
    contradiction
  have parityFor (x : Nat → Bool) (hx : AffineSystem.Holds (e :: chart f) x) :
      u.eval x + v.eval x + w.eval x = false :=
    (ternary_chart ..).mp (chart_holds (fun r hr => hx r (List.mem_cons_of_mem _ hr)) listed)
  rcases AffineSubsumption.triangle_entails (e :: chart f) u v w safeRow with uv | uw | vw
  · apply finish w (by simp) refN.2.2
    intro x hx
    exact (mix_from_sum _ _ _ (parityFor x hx)).mp ((unequal_exact ..).mp (uv x hx))
  · apply finish v (by simp) refN.2.1
    intro x hx
    have parity : u.eval x + w.eval x + v.eval x = false := by rw [← parityFor x hx]; abel
    exact (mix_from_sum _ _ _ parity).mp ((unequal_exact ..).mp (uw x hx))
  · apply finish u (by simp) refN.1
    intro x hx
    have parity : v.eval x + w.eval x + u.eval x = false := by rw [← parityFor x hx]; abel
    exact (mix_from_sum _ _ _ parity).mp ((unequal_exact ..).mp (vw x hx))

private theorem any_anchor {f : Formula} {r : Row} (used : r ∈ undecidedRows f)
    (short : ∀ r ∈ f, r.length ≤ 3) {e : AffineEquation Nat} (works : Covers (e :: chart f) f) :
    ∃ l ∈ r, Covers (pin l :: chart f) f := by
  classical
  obtain ⟨raw,stays⟩ := List.mem_filter.mp (show r ∈
    f.filter (fun r => !AffineSubsumption.discharged (chart f) (AffineSubsumption.report (chart f,f)) r) from used)
  have bad : ∃ a, (chart f).Holds a ∧ ¬ Mix a r := by
    by_contra! all
    have hit := (AffineSubsumption.discharged_exact (chart f,f) raw).mpr all
    simp [hit] at stays
  obtain ⟨model,yes⟩ := works.1
  have mixed := (models_iff ..).mp (works.2 model yes) r raw
  have length := short r raw
  rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩
  · simp [Mix,Clause.eval_nil] at mixed
  · obtain ⟨⟨l,hl,on⟩,⟨k,hk,off⟩⟩ := (mix_literals ..).mp mixed
    have same : l = k := (List.mem_singleton.mp hl).trans (List.mem_singleton.mp hk).symm
    rw [← same,on] at off
    contradiction
  · obtain ⟨a,base,notMixed⟩ := bad
    exact (notMixed ((binary_chart ..).mp (chart_holds base raw))).elim
  · have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at length; omega)
    subst rest
    obtain ⟨l,listed,equiv⟩ := single_literal_equivalent raw bad works
    have move (a : Nat → Bool) : AffineSystem.Holds (pin l :: chart f) a ↔
        AffineSystem.Holds (e :: chart f) a := by
      simp only [AffineSystem.Holds,List.forall_mem_cons,pin_exact]
      constructor
      · rintro ⟨on,base⟩
        exact ⟨(equiv a base).mpr on,base⟩
      · rintro ⟨on,base⟩
        exact ⟨(equiv a base).mp on,base⟩
    exact ⟨l,listed,⟨model,(move _).mpr yes⟩,fun a h => works.2 a ((move a).mp h)⟩

private def always : AffineEquation Nat := ⟨[],false⟩

theorem accepts_sound (f : Formula) (yes : accepts f = true) : HasAffineGuide f := by
  cases left : undecidedRows f with
  | nil =>
    have valid := (XORSAT.solve_eq_true_iff _).mp (by simpa [accepts,left] using yes)
    have all := (trim_empty_iff (chart f,f)).mp left
    obtain ⟨a,base⟩ := valid
    refine ⟨always,⟨a,?_⟩,fun b h => all b (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩
    intro r used
    rcases List.mem_cons.mp used with rfl | live
    · rfl
    · exact base r live
  | cons r rest =>
    obtain ⟨l,_,good⟩ := List.any_eq_true.mp (by simpa [accepts,left] using yes :
      r.any (fun l => reported (pin l :: chart f,f)) = true)
    exact ⟨pin l,(reported_exact _).mp good⟩

theorem accepts_complete (f : Formula) (short : ∀ r ∈ f, r.length ≤ 3)
    (has : HasAffineGuide f) : accepts f = true := by
  obtain ⟨e,works⟩ := has
  cases left : undecidedRows f with
  | nil =>
    obtain ⟨a,good⟩ := works.1
    have valid := (XORSAT.solve_eq_true_iff (chart f)).mpr ⟨a,fun r hr => good r (List.mem_cons_of_mem _ hr)⟩
    simpa [accepts,left] using valid
  | cons r rest =>
    have used : r ∈ undecidedRows f := by rw [left]; exact List.mem_cons_self
    obtain ⟨l,there,good⟩ := any_anchor used short works
    have somePin : r.any (fun l => reported (pin l :: chart f,f)) = true :=
      List.any_eq_true.mpr ⟨l,there,(reported_exact (pin l :: chart f,f)).mpr good⟩
    simpa [accepts,left] using somePin

theorem accepts_sat (f : Formula) (pass : accepts f = true) : f.NAESatisfiable := by
  obtain ⟨_,⟨a,valid⟩,all⟩ := accepts_sound f pass
  exact ⟨a,all a valid⟩

#print axioms reported_exact
#print axioms single_literal_equivalent
#print axioms accepts_sound
#print axioms accepts_complete
#print axioms accepts_sat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
