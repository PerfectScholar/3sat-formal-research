import ResidualAutarkyConsensusNative
import ResidualColourPaletteBoundaryGateWitnessParityScaffoldNative

namespace CanonicalResidual.SeedAutarky.Consensus

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardImplicationTable (vertices vertices_mem read)
open ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 1000000

@[simp] private theorem negate_negate (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem no_mirror (p : Lit) : p.negate ≠ p := by
  rcases p with ⟨v,b⟩
  cases b <;> simp [Std.Sat.Literal.negate]

private theorem initial_read_mem {ls : Marks} {p q : Lit} (pIn : p ∈ ls) :
    q ∈ read (snapshot ls (initial ls)) p ↔ q = p := by
  rw [read_exact pIn,initial_mem]
  constructor
  · exact fun h => h.2.2.symm
  · rintro rfl
    exact ⟨pIn,pIn,rfl⟩

private theorem initial_clash {ls : Marks} {p : Lit} (pIn : p ∈ ls) :
    clash (read (snapshot ls (initial ls)) p) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨w,used,opp⟩ := clash_exact.mp bad
  have eq := (initial_read_mem pIn).mp used
  subst w
  exact no_mirror p ((initial_read_mem pIn).mp opp)

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Lit} (hr : r ∈ f) (hl : l ∈ r) :
    l ∈ vertices f := (vertices_mem ..).mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem ternary_diagonal_step {f : CNF Nat} (wide : ∀ r ∈ f,3 ≤ r.toFinset.card) :
    grow (setup f) (initial (vertices f)) = initial (vertices f) := by
  apply List.filter_congr
  rintro ⟨p,q⟩ inPool
  have pIn : p ∈ vertices f := (pool_mem.mp inPool).1
  change derives f (snapshot (vertices f) (initial (vertices f))) (p,q) = (p == q)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro found
    simp only [derives,Bool.or_eq_true,List.contains_iff_mem] at found
    rcases found with (direct | compose) | row
    · exact beq_iff_eq.mpr ((initial_read_mem pIn).mp direct).symm
    · obtain ⟨w,hw,on⟩ := List.any_eq_true.mp compose
      have eq := (initial_read_mem pIn).mp hw
      subst w
      exact beq_iff_eq.mpr ((initial_read_mem pIn).mp (List.contains_iff_mem.mp on)).symm
    · obtain ⟨r,hr,test⟩ := List.any_eq_true.mp row
      simp only [accepts,Bool.and_eq_true] at test
      have packed : r.toFinset ⊆ ({p.negate,q} : Finset Lit) := by
        intro w hw
        have rIn := List.mem_toFinset.mp hw
        have live := literal_live hr rIn
        have test := List.all_eq_true.mp test.2 w rIn
        simp only [Bool.or_eq_true,List.contains_iff_mem,initial_read_mem pIn,initial_read_mem live,
          initial_clash live,Bool.false_eq_true,or_false] at test
        rcases test with flip | same
        · have wEq : w = p.negate := by rw [← flip,negate_negate]
          simp [wEq]
        · simp [same]
      have few : ({p.negate,q} : Finset Lit).card ≤ 2 := by
        have bound := Finset.card_insert_le p.negate ({q} : Finset Lit)
        simpa using bound
      exact (Nat.not_succ_le_self 2 ((wide r hr).trans ((Finset.card_le_card packed).trans few))).elim
  · intro eq
    have same : p = q := beq_iff_eq.mp eq
    subst q
    have byId := (initial_read_mem pIn).mpr (show p = p from rfl)
    simp [derives,byId]

theorem ternary_diagonal {f : CNF Nat} (wide : ∀ r ∈ f,3 ≤ r.toFinset.card) :
    close (setup f) = initial (vertices f) := close_of_fixed (n := 0) (Nat.zero_le _) (ternary_diagonal_step wide)

theorem ternary_balanced_fixed {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    (balanced : ∀ p : Lit,p.1 ∈ f.vars → ∃ r ∈ f,p.negate ∈ r) : step f = f := by
  have wide : ∀ r ∈ f,3 ≤ r.toFinset.card := by
    intro r hr
    obtain ⟨size,uniq⟩ := shape r hr
    rw [List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst uniq),size]
  have noNames : domain f = [] := by
    by_contra! nonempty
    obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨p,pIn,_,_,settles⟩ := domain_exact.mp used
    obtain ⟨r,hr,op⟩ := balanced p ((vertices_mem ..).mp pIn)
    have off : p ∉ r := by
      intro found
      have same : p.negate = p := List.inj_on_of_nodup_map (shape r hr).2 op found rfl
      exact no_mirror p same
    have one (q : Lit) : q ∈ result f p ↔ q = p := by
      unfold result table
      rw [ternary_diagonal wide]
      exact initial_read_mem pIn
    have hit := trigger_exact.mpr ⟨p.negate,op,(one _).mpr (negate_negate _)⟩
    have data := List.all_eq_true.mp settles r hr
    have paid : pays (result f p) r = true := by simpa [hit] using data
    obtain ⟨q,hq,valid⟩ := List.any_eq_true.mp paid
    exact off (((one _).mp (List.contains_iff_mem.mp valid)) ▸ hq)
  simp [step,noNames,UniformAutarky.erase,UniformAutarky.touches]

def hardInput (f : CNF Nat) : CNF Nat := (WitnessParityScaffold.compileThree f).2

theorem hardInput_fixes (f : CNF Nat) : step (hardInput f) = hardInput f := by
  have shape : (hardInput f).IsExactThreeDistinct := (WitnessParityScaffold.compile_three_rigid_stall f).1.1
  apply ternary_balanced_fixed shape
  intro p live
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
  by_cases sign : p.2 = b
  · have eq : (p.1,b) = p := Prod.ext rfl sign.symm
    have used : p ∈ (hardInput f).flatten := List.mem_flatten.mpr ⟨r,hr,eq ▸ hb⟩
    have hosts := WitnessParityScaffold.expanded_hosts used
    obtain ⟨u,hu,_,_,_,_,hit,_,_,_,_,_⟩ := hosts
    exact ⟨u,hu,hit⟩
  · have eq : (p.1,b) = p.negate := by
      rcases p with ⟨v,s⟩
      cases b <;> cases s <;> simp_all [Std.Sat.Literal.negate]
    exact ⟨r,hr,eq ▸ hb⟩

theorem hardInput_exact (f : CNF Nat) : (hardInput f).Satisfiable ↔ f ∈ ThreeSAT :=
  (WitnessPureWide.cover_iff_sat _).symm.trans (WitnessParityScaffold.compile_three_exact f)

theorem hardInput_poly : ComputableInPolyTime hardInput encCNF encCNF :=
  (snd _ _).comp WitnessParityScaffold.compile_three_poly

def FixedSAT : Set (CNF Nat) := {f | step f = f ∧ f.Satisfiable}

theorem fixed_npHard : NPHard encCNF FixedSAT :=
  ThreeSAT_npHard.trans ⟨hardInput,hardInput_poly,fun f =>
    ⟨fun h => ⟨hardInput_fixes f,(hardInput_exact f).mpr h⟩,fun h => (hardInput_exact f).mp h.2⟩⟩

theorem P_eq_NP_if_fixed_decided (answer : CNF Nat → Bool)
    (poly : ComputableInPolyTime answer encCNF encBool)
    (correct : ∀ f,step f = f → (answer f = true ↔ f.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨answer ∘ hardInput,poly.comp hardInput_poly,fun f =>
    ((correct (hardInput f) (hardInput_fixes f)).trans (hardInput_exact f)).symm⟩

end CanonicalResidual.SeedAutarky.Consensus
