import ResidualBinaryAutarkyHardness
import ResidualPairEraseSemanticHardnessNative
import ResidualSplitPathBranchAgreementSound

/-! A known binary autarky need not tell us which other names can enter the seeded region. -/
namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BoundaryNecessity

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names mem_local)
open AutarkyWidth (Autarky)
open Hardness (construct domain flags)

def SeedRegion (f : CNF Nat) (d : Names) : Prop :=
  0 ∈ d ∧ d ⊆ f.distinctVars ∧ passes f d = true

def target : Nat := flags 2 false
def staying : Nat := flags 2 true

def CanEnter (f : CNF Nat) : Prop :=
  ∃ d, SeedRegion f d ∧ target ∈ d

def ForcedOutside (f : CNF Nat) : Prop := ∀ d, SeedRegion f d → target ∉ d

theorem forced_iff_no_entry (f : CNF Nat) : ForcedOutside f ↔ ¬ CanEnter f := by
  exact ⟨fun h ⟨d,valid,hit⟩ => h d valid hit,fun h d valid hit => h ⟨d,valid,hit⟩⟩

def guardRow : Clause Nat := [(2,true),(2,false)]
def guarded (f : CNF Nat) : CNF Nat := guardRow :: CanonicalResidual.PairEraseSemantic.guarded f

def normalized (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then f else CanonicalResidual.PairEraseSemantic.emptyCube

def source (f : CNF Nat) : CNF Nat := guarded (normalized f)
def image (f : CNF Nat) : CNF Nat := construct (source f)
def given (f : CNF Nat) : Names := domain (source f) (fun v => v == 2)

private theorem guarded_eval (f : CNF Nat) (a : Nat → Bool) :
    (guarded f).eval a = (CanonicalResidual.PairEraseSemantic.guarded f).eval a := by
  cases h : a 2 <;> simp [guarded,guardRow,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]

private theorem guard_live (f : CNF Nat) : 2 ∈ (guarded f).distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨guardRow,List.mem_cons_self,true,List.mem_cons_self⟩)

private theorem normalized_shape (f : CNF Nat) : (normalized f).IsExactThreeDistinct := by
  by_cases h : EUThreeSAT.syntaxCheck f = true
  · simpa [normalized,h] using (EUThreeSAT.syntaxCheck_iff f).mp h
  · simpa [normalized,h] using CanonicalResidual.PairEraseSemantic.emptyCube_width

private theorem normalized_sat (f : CNF Nat) : (normalized f).Satisfiable ↔ f ∈ EUThreeSAT := by
  change (normalized f).Satisfiable ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  by_cases h : EUThreeSAT.syntaxCheck f = true
  · simp [normalized,h,(EUThreeSAT.syntaxCheck_iff f).mp h]
  · have no : ¬ f.IsExactThreeDistinct := fun good => h ((EUThreeSAT.syntaxCheck_iff f).mpr good)
    simp [normalized,h,no,CanonicalResidual.PairEraseSemantic.emptyCube_unsat]

private theorem guarded_width {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    ∀ r ∈ guarded f, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | tail
  · decide
  · obtain ⟨l,m,n,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp
      (CanonicalResidual.PairEraseSemantic.raw_width well r (List.mem_append_right _ tail))
    simp

private theorem source_width (f : CNF Nat) : ∀ r ∈ source f,r.length ≤ 3 :=
  guarded_width (normalized_shape f)

private theorem source_guard (f : CNF Nat) : 2 ∈ (source f).distinctVars :=
  guard_live (normalized f)

private theorem source_off_exact (f : CNF Nat) :
    (∃ a : Nat → Bool, a 2 = false ∧ (source f).eval a = true) ↔ f ∈ EUThreeSAT := by
  rw [← normalized_sat]
  constructor
  · rintro ⟨a,off,model⟩
    have guardModel := (guarded_eval (normalized f) a).symm.trans model
    exact ⟨_,(CanonicalResidual.PairEraseSemantic.guarded_at_zero
      (normalized_shape f) (a ∘ CanonicalResidual.PairEraseSemantic.home)).mp ⟨a,off,rfl,guardModel⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,off,_,valid⟩ := (CanonicalResidual.PairEraseSemantic.guarded_at_zero
      (normalized_shape f) a).mpr model
    exact ⟨b,off,(guarded_eval (normalized f) b).trans valid⟩

theorem image_promise (f : CNF Nat) : Hardness.Promise (image f) :=
  ⟨Hardness.construct_width (source_width f),Hardness.construct_distinct_names _,
    Hardness.construct_dual_horn _,Hardness.construct_all_true _⟩

theorem image_unit (f : CNF Nat) : [(0,true)] ∈ image f := Hardness.construct_root_unit _

theorem given_valid (f : CNF Nat) :
    SeedRegion (image f) (given f) ∧ staying ∈ given f ∧ target ∉ given f := by
  have model : (source f).eval (fun v => v == 2) = true :=
    (guarded_eval (normalized f) _).trans (CanonicalResidual.PairEraseSemantic.guarded_sat_when_on _)
  obtain ⟨root,live,works,read⟩ := Hardness.construct_certificate (source_width f) model
  exact ⟨⟨root,live,works⟩,(read 2 true).mpr ⟨source_guard f,rfl⟩,
    fun h => Bool.noConfusion ((read 2 false).mp h).2⟩

private theorem image_reads {f : CNF Nat} {d : Names} (valid : SeedRegion (image f) d) :
    let a := fun v => d.contains (flags v true)
    (source f).eval a = true ∧ ∀ b, flags 2 b ∈ d ↔ a 2 = b := by
  have nonempty : d ≠ [] := fun h => List.not_mem_nil (h ▸ valid.1)
  have out := Hardness.construct_reads (source_width f) nonempty valid.2.1 valid.2.2
  exact ⟨out.2.1,out.2.2 2 (source_guard f)⟩

theorem entry_exact (f : CNF Nat) : CanEnter (image f) ↔ f ∈ EUThreeSAT := by
  rw [← source_off_exact]
  constructor
  · rintro ⟨d,valid,hit⟩
    exact ⟨_,((image_reads valid).2 false).mp hit,(image_reads valid).1⟩
  · rintro ⟨a,off,model⟩
    obtain ⟨root,live,works,read⟩ := Hardness.construct_certificate (source_width f) model
    exact ⟨domain (source f) a,⟨root,live,works⟩,(read 2 false).mpr ⟨source_guard f,off⟩⟩

theorem forced_exact (f : CNF Nat) : ForcedOutside (image f) ↔ f ∉ EUThreeSAT :=
  (forced_iff_no_entry _).trans (not_congr (entry_exact f))

theorem forced_iff_staying (f : CNF Nat) :
    ForcedOutside (image f) ↔ ∀ d, SeedRegion (image f) d → staying ∈ d := by
  constructor
  · intro forced d valid
    have read := (image_reads valid).2
    cases h : d.contains (flags 2 true)
    · exact (forced d valid ((read false).mpr h)).elim
    · exact (read true).mpr h
  · intro fixed d valid off
    have read := (image_reads valid).2
    exact Bool.false_ne_true (((read false).mp off).symm.trans ((read true).mp (fixed d valid)))

abbrev Input := {p : CNF Nat × Names //
  Hardness.Promise p.1 ∧ [(0,true)] ∈ p.1 ∧ SeedRegion p.1 p.2}

def build (f : CNF Nat) : Input := ⟨(image f,given f),image_promise f,image_unit f,(given_valid f).1⟩
def Language : Set Input := {p | ForcedOutside p.val.1}

theorem build_exact (f : CNF Nat) : build f ∈ Language ↔ f ∉ EUThreeSAT := forced_exact f

theorem seed_signed {f : CNF Nat} {d : Names} (unit : [(0,true)] ∈ f)
    (valid : SeedRegion f d) :
    ∃ a, BinaryBody f d ∧ Autarky f d.toFinset a ∧ a 0 = true := by
  obtain ⟨width,a,pays⟩ := passes_iff.mp valid.2.2
  have used : [(0,true)] ∈ TwoTerminal.localRows f d := mem_local.mpr
    ⟨unit,(0,true),List.mem_cons_self,valid.1⟩
  obtain ⟨l,hl,_,value⟩ := pays _ used
  rw [List.mem_singleton.mp hl] at value
  refine ⟨a,width,?_,value⟩
  intro r hr touched
  obtain ⟨l,hl,h⟩ := touched
  obtain ⟨w,hw,placed,yes⟩ := pays r (mem_local.mpr ⟨hr,l,hl,List.mem_toFinset.mp h⟩)
  exact ⟨w,hw,List.mem_toFinset.mpr placed,yes⟩

theorem agreement_ban_sound (p : Input)
    (hit : BranchAgreement.ban target ∈ BranchAgreement.close (SeedBoundary.setup p.val.1) (0,true)) :
    p ∈ Language := by
  intro d valid
  obtain ⟨a,width,autarky,sign⟩ := seed_signed p.property.2.1 valid
  exact BranchAgreement.close_sound width autarky (p := (0,true)) valid.1 sign _ hit

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BoundaryNecessity
