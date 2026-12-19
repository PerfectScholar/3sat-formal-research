import ResidualChoiceAffinePhaseClosure
import ResidualSemanticSupportBinaryQuotient

/-! A failed pair of pins supplies a binary clause to the shared implication
graph. The first cofactor is reused across all partners of a signed literal. -/
namespace CanonicalResidual.ProjectionWidth.AffinePairClosure

open Cslib.Logic.PL Cslib.Complexity
open AffinePhaseClosure (Lit cofactor failed)
open BinaryAffine (boundary binaryCore)
open CanonicalResidual.SemanticSupport

abbrev Context := CNF Nat × List Lit

def denial (l m : Lit) : Clause Nat := [Unate.flip l,Unate.flip m]

def inspect (ctx : Context) (first : Lit) : CNF Nat :=
  let child := cofactor ctx.1 first
  (ctx.2.filter (fun second => decide (first.1 < second.1) && failed child second)).map
    (denial first)

def learned (f : CNF Nat) : CNF Nat :=
  let signs := boundary f
  signs.flatMap (inspect (f,signs))

theorem learned_exact {f : CNF Nat} {r : Clause Nat} :
    r ∈ learned f ↔ ∃ l ∈ boundary f, ∃ m ∈ boundary f,
      l.1 < m.1 ∧ failed (cofactor f l) m = true ∧ denial l m = r := by
  simp only [learned,List.mem_flatMap,inspect,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,hl,m,⟨hm,order,bad⟩,rfl⟩
    exact ⟨l,hl,m,hm,order,bad,rfl⟩
  · rintro ⟨l,hl,m,hm,order,bad,rfl⟩
    exact ⟨l,hl,m,⟨hm,order,bad⟩,rfl⟩

theorem denial_sound {f : CNF Nat} {l m : Lit} (bad : failed (cofactor f l) m = true)
    {a : Nat → Bool} (model : f.eval a = true) : (denial l m).eval a = true := by
  have witness (p : Lit) (different : a p.1 ≠ p.2) : (Unate.flip p).eval a = true := by
    rcases p with ⟨v,b⟩
    cases h : a v <;> cases b <;> simp_all [Unate.flip,Literal.eval]
  by_cases fits : a l.1 = l.2
  · have child : (cofactor f l).eval a = true := (CNF.eval_restrict_of_eq fits).trans model
    have sign := AffinePhaseClosure.forced bad child
    have opposite : a m.1 ≠ m.2 := by rw [sign]; cases m.2 <;> decide
    simp [denial,Clause.eval_cons,witness m opposite]
  · simp [denial,Clause.eval_cons,witness l fits]

def strengthen (f : CNF Nat) : CNF Nat := f ++ learned f

theorem strengthen_exact (f : CNF Nat) (a : Nat → Bool) :
    (strengthen f).eval a = true ↔ f.eval a = true := by
  rw [strengthen,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
  intro r hr
  obtain ⟨l,_,m,_,_,bad,rfl⟩ := learned_exact.mp hr
  exact denial_sound bad model

theorem learned_width {f : CNF Nat} {r : Clause Nat} (seen : r ∈ learned f) : r.length = 2 := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := learned_exact.mp seen
  rfl

private theorem inspect_count (ctx : Context) (first : Lit) :
    (inspect ctx first).length ≤ ctx.2.length := by
  simp only [inspect,List.length_map]
  exact List.length_filter_le _ _

theorem learned_count (f : CNF Nat) : (learned f).length ≤ (boundary f).length ^ 2 := by
  have sum_le {α : Type} (xs : List α) (g : α → Nat) (n : Nat) (h : ∀ x ∈ xs, g x ≤ n) :
      (xs.map g).sum ≤ xs.length * n := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))) |>.trans_eq (by omega)
  rw [learned,List.length_flatMap,pow_two]
  exact sum_le _ _ _ (fun first _ => inspect_count _ first)

theorem strengthen_names (f : CNF Nat) : (strengthen f).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with original | added
  · exact CNF.mem_vars.mpr ⟨r,original,b,hl⟩
  · obtain ⟨l,hl',m,hm',_,_,rfl⟩ := learned_exact.mp added
    have fromSign {p : Lit} (h : p ∈ boundary f) : p.1 ∈ f.vars := by
      rcases p with ⟨x,s⟩
      exact CNF.mem_distinctVars.mp (ConsequenceClosure.signedNames_mem.mp h)
    have sameName (p : Lit) : (Unate.flip p).1 = p.1 := by cases p; rfl
    simp only [denial,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with eq | eq
    · have name : v = l.1 := (congrArg Prod.fst eq).trans (sameName l)
      rw [name]
      exact fromSign hl'
    · have name : v = m.1 := (congrArg Prod.fst eq).trans (sameName m)
      rw [name]
      exact fromSign hm'

def contract (f : CNF Nat) : CNF Nat := BinaryQuotient.prepare (strengthen f)

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable :=
  (BinaryQuotient.prepare_sat _).trans (exists_congr fun a => strengthen_exact f a)

theorem contract_strict {f : CNF Nat} (edges : BinaryQuotient.edges (strengthen f) ≠ []) :
    (contract f).numVars < f.numVars := by
  exact (BinaryQuotient.prepare_strict edges).trans_le
    (Finset.card_le_card (fun _ seen => List.mem_toFinset.mpr (strengthen_names f (List.mem_toFinset.mp seen))))


abbrev representative (f : CNF Nat) : Nat → Nat :=
  HornPair.representative (strengthen f) (BinaryQuotient.edges (strengthen f))

theorem contract_reuses {f : CNF Nat} {removed : Finset Nat}
    (listed : removed ⊆ f.vars.toFinset)
    (same : ∀ v ∈ removed, ∃ w ∈ f.vars.toFinset \ removed, representative f v = representative f w) :
    (contract f).numVars + removed.card ≤ f.numVars := by
  let g := strengthen f
  let es := BinaryQuotient.edges g
  have within : (contract f).vars ⊆ (HornPair.quotientWith g es).vars :=
    fun _ h => HornPair.clean_names _ (SignedSaturation.dedup_names _ h)
  have included : (contract f).vars.toFinset ⊆ (f.vars.toFinset \ removed).image (representative f) := by
    intro v hv
    have im := HornPair.quotientWith_vars g es (List.mem_toFinset.mpr (within (List.mem_toFinset.mp hv)))
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp im
    by_cases dropped : w ∈ removed
    · obtain ⟨x,hx,eq⟩ := same w dropped
      exact Finset.mem_image.mpr ⟨x,hx,eq.symm⟩
    · exact Finset.mem_image.mpr ⟨w,Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr (strengthen_names f (List.mem_toFinset.mp hw)),dropped⟩,rfl⟩
  exact (Nat.add_le_add_right ((Finset.card_le_card included).trans Finset.card_image_le) _).trans_eq
    (Finset.card_sdiff_add_card_eq_card listed)

theorem learned_in_core {f : CNF Nat} {r : Clause Nat} (seen : r ∈ learned f) :
    r ∈ binaryCore (strengthen f) :=
  List.mem_filter.mpr ⟨List.mem_append_right _ seen,decide_eq_true (Nat.le_of_eq (learned_width seen))⟩

theorem learned_in_smallRows {f : CNF Nat} {r : Clause Nat} (seen : r ∈ learned f) :
    r ∈ CanonicalResidual.SemanticSupport.SignedSaturation.smallRows (strengthen f) :=
  learned_in_core seen

def binaryReject (f : CNF Nat) : Bool := !TwoSAT.solve (binaryCore f)

theorem binaryReject_exact (f : CNF Nat) : binaryReject f = true ↔ ¬ (binaryCore f).Satisfiable := by
  rw [binaryReject,Bool.not_eq_true',Bool.eq_false_iff]
  apply not_congr
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right (BinaryAffine.binaryCore_width f)]

theorem binaryReject_sound {f : CNF Nat} (no : binaryReject f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,model⟩
  apply (binaryReject_exact f).mp no
  exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1)⟩

def finish (f : CNF Nat) : Bool :=
  if binaryReject f then true else AffinePhaseClosure.reject (BinaryQuotient.prepare f)

theorem finish_sound {f : CNF Nat} (no : finish f = true) : ¬ f.Satisfiable := by
  unfold finish at no
  split at no
  · exact binaryReject_sound (by assumption)
  · exact fun model => AffinePhaseClosure.reject_sound no ((BinaryQuotient.prepare_sat f).mpr model)

def reject (f : CNF Nat) : Bool :=
  let g := AffinePhaseClosure.close f
  if AffinePhaseClosure.refutes g then true else finish (strengthen g)

theorem reject_sound {f : CNF Nat} (no : reject f = true) : ¬ f.Satisfiable := by
  intro model
  have kept := (AffinePhaseClosure.close_sat f).mpr model
  unfold reject at no
  dsimp only at no
  split at no
  · exact AffinePhaseClosure.refutes_sound (by assumption) kept
  · exact finish_sound no ((exists_congr fun a => strengthen_exact _ a).mpr kept)

theorem retains_unary {f : CNF Nat} (no : AffinePhaseClosure.reject f = true) : reject f = true := by
  simp [reject,AffinePhaseClosure.reject] at no ⊢
  simp [no]

end CanonicalResidual.ProjectionWidth.AffinePairClosure
