import ResidualAffineClauseBatchNative
import ResidualMandatorySupportRegionsNative

namespace CanonicalResidual.SeedAutarky.OmissionGraph.Regions.Affine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AutarkyWidth (Autarky)
open PinSummary.ExteriorScope.GuardImplicationTable (build_poly)
open LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic (solve_exact solve_poly)

set_option maxHeartbeats 850000

def test (q : CNF Nat) : Bool := testProjection q || (AffineClauseBatch.solve q == some true)

def admitted (f : CNF Nat) (ns : Names) : Bool := test (project f ns)

def accepted (f : CNF Nat) : List Names := (regions (setup f)).filter (admitted f)

def domain (f : CNF Nat) : Names := (accepted f).flatten

def erase (f : CNF Nat) : CNF Nat := UniformAutarky.erase (domain f) f

theorem admitted_old {f : CNF Nat} {ns : Names} (h : Regions.admitted f ns = true) : admitted f ns = true := by
  change testProjection (project f ns) = true at h
  simp [admitted,test,h]

theorem admitted_sound {f : CNF Nat} {ns : Names} (h : admitted f ns = true) :
    ∃ a, Autarky f ns.toFinset a := by
  simp only [admitted,test,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with binary | affine
  · exact ((Regions.admitted_exact f ns).mp binary).2
  · obtain ⟨a,model⟩ := (AffineClauseBatch.solve_exact affine).mp rfl
    exact ⟨a,(project_exact ..).mp model⟩

theorem domain_superset (f : CNF Nat) : Regions.domain f ⊆ domain f := by
  intro v old
  obtain ⟨ns,seen,used⟩ := List.mem_flatten.mp old
  obtain ⟨src,cert⟩ := List.mem_filter.mp seen
  exact List.mem_flatten.mpr ⟨ns,List.mem_filter.mpr ⟨src,admitted_old cert⟩,used⟩

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) :
    (erase f).eval a = true ↔ ∃ b,f.eval b = true ∧ ∀ v ∉ domain f,b v = a v := by
  classical
  have witness (ns : Names) : ∃ value : Nat → Bool,ns ∈ accepted f → Autarky f ns.toFinset value := by
    by_cases used : ns ∈ accepted f
    · obtain ⟨a,valid⟩ := admitted_sound (List.mem_filter.mp used).2
      exact ⟨a,fun _ => valid⟩
    · exact ⟨fun _ => false,fun h => (used h).elim⟩
  choose values exactness using witness
  let ds := (accepted f).map (fun ns => (ns,values ns))
  have safe : ∀ d ∈ ds,Autarky f d.1.toFinset d.2 := by
    intro d h
    obtain ⟨ns,used,rfl⟩ := List.mem_map.mp h
    exact exactness ns used
  have flat : ds.flatMap Prod.fst = domain f := by simp [ds,domain,List.flatMap_map]
  simpa [erase,flat] using ReciprocalAutarky.erase_family_exact ds safe a

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,h⟩ => let ⟨b,m,_⟩ := (erase_exact f a).mp h; ⟨b,m⟩,
    fun ⟨a,h⟩ => ⟨a,(erase_exact f a).mpr ⟨a,h,fun _ _ => rfl⟩⟩⟩

def fallback (f : CNF Nat) : Option Bool :=
  LinearTwoPinMinimum.BinaryFrame.GuardedMatchings.Automatic.solve (erase f)

def process (f : CNF Nat) : Option Bool := (AffineClauseBatch.solve f).orElse (fun _ => fallback f)

theorem process_exact {f : CNF Nat} {b : Bool} (h : process f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold process at h
  cases found : AffineClauseBatch.solve f with
  | none =>
    have next : fallback f = some b := by simpa [found] using h
    exact (solve_exact next).trans (erase_sat f)
  | some ans =>
    rw [found] at h
    exact AffineClauseBatch.solve_exact ((Option.some.inj h) ▸ found)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev V := encList encNat
private abbrev B := encBool
private abbrev O := encOption B

private theorem test_poly : ComputableInPolyTime test C B := by
  have binary : ComputableInPolyTime testProjection C B :=
    bool_and' (computableInPolyTime_all_length_le 2) (bool_not.comp build_poly.fst')
  have affine := beq AffineClauseBatch.solve_poly (const (encOut := O) (some true))
  exact bool_or' binary affine

theorem domain_poly : ComputableInPolyTime domain C V := by
  have one := test_poly.comp project_poly
  have scan := filterWithInput (test := fun (f : CNF Nat) ns => admitted f ns)
    (regions_poly.comp setup_poly) one
  exact (flatten encNat).comp scan

attribute [local irreducible] domain in
theorem erase_poly : ComputableInPolyTime erase C C := by
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,domain f)) C (encPair C V) := id'.prod domain_poly
  exact (UniformAutarky.erase_poly.comp input).of_enc_eq (fun _ => rfl)

theorem process_poly : ComputableInPolyTime process C O := by
  have backup : ComputableInPolyTime fallback C O := solve_poly.comp erase_poly
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    AffineClauseBatch.solve_poly backup ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  unfold process
  cases AffineClauseBatch.solve f <;> rfl

end CanonicalResidual.SeedAutarky.OmissionGraph.Regions.Affine
