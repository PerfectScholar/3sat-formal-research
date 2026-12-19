import ResidualMandatorySupportRegions

namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions

open Cslib.Logic.PL
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope
open GuardImplicationTable (build)
open LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic (solve_exact)

def testProjection (q : CNF Nat) : Bool :=
  q.all (fun r => decide (r.length ≤ 2)) && !(build q).1

def admitted (f : CNF Nat) (ns : Names) : Bool := testProjection (project f ns)

def accepted (f : CNF Nat) : List Names := (regions (setup f)).filter (admitted f)

def domain (f : CNF Nat) : Names := (accepted f).flatten

def erase (f : CNF Nat) : CNF Nat := UniformAutarky.erase (domain f) f

theorem admitted_exact (f : CNF Nat) (ns : Names) :
    admitted f ns = true ↔ (∀ r ∈ project f ns,r.length ≤ 2) ∧ ∃ a,Autarky f ns.toFinset a := by
  simp only [admitted,testProjection,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  apply and_congr_right
  intro width
  have conflict : (build (project f ns)).1 = true ↔ ¬ (project f ns).Satisfiable :=
    GuardImplicationTable.conflict_exact width
  exact Bool.eq_false_iff.trans ((not_congr conflict).trans
    ((not_not : ¬ ¬ (project f ns).Satisfiable ↔ _).trans (exists_congr (project_exact f ns))))

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b,f.eval b = true ∧ ∀ v ∉ domain f,b v = a v := by
  classical
  have witness (ns : Names) : ∃ value : Nat → Bool,ns ∈ accepted f → Autarky f ns.toFinset value := by
    by_cases used : ns ∈ accepted f
    · obtain ⟨value,y⟩ := ((admitted_exact f ns).mp (List.mem_filter.mp used).2).2
      exact ⟨value,fun _ => y⟩
    · exact ⟨fun _ => false,fun h => (used h).elim⟩
  choose values valid using witness
  let ds := (accepted f).map (fun ns => (ns,values ns))
  have safe : ∀ d ∈ ds,Autarky f d.1.toFinset d.2 := by
    intro d hit
    obtain ⟨ns,used,rfl⟩ := List.mem_map.mp hit
    exact valid ns used
  have flat : ds.flatMap Prod.fst = domain f := by simp [ds,domain,List.flatMap_map]
  simpa [erase,flat] using ReciprocalAutarky.erase_family_exact ds safe a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,h⟩ => let ⟨b,m,_⟩ := (erase_exact f a).mp h; ⟨b,m⟩,
    fun ⟨a,h⟩ => ⟨a,(erase_exact f a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

def process (f : CNF Nat) : Option Bool :=
  LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.solve (erase f)

theorem process_exact {f : CNF Nat} {answer : Bool} (h : process f = some answer) :
    answer = true ↔ f.Satisfiable := (solve_exact h).trans (erase_sat f)

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions
