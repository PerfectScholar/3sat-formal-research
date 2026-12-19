
import ResidualPrivateWireCopyBinary
import ResidualSemanticSupportBinaryQuotientNative

/-! Contract the entire binary background after the relay sweep. The copy-link clauses
then disappear syntactically, and the result has only source clauses rewritten by signed aliases. -/
namespace CanonicalResidual.PrivateWireContraction.CopyFold

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (signedValue tautology)
open PropagationRepair (opposite)
open CanonicalResidual.SemanticSupport
open Image (projectedHard)

set_option maxHeartbeats 1100000
attribute [local irreducible] ComputableInPolyTime projectedHard

def labels (g : CNF Nat) : Nat → Nat × Bool := HornPair.assignmentAt g (BinaryQuotient.edges g)

def fold (g : CNF Nat) : CNF Nat :=
  if TwoSAT.solve (short g) then HornPair.quotientWith g (BinaryQuotient.edges g) else [[]]

private theorem short_width {g : CNF Nat} : ∀ r ∈ short g, (r : Clause Nat).length ≤ 2 :=
  fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

theorem binary_check (g : CNF Nat) : TwoSAT.solve (short g) = true ↔ (short g).Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  exact and_iff_right short_width

private theorem short_model {g : CNF Nat} {a : Nat → Bool} (yes : g.eval a = true) :
    (short g).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun _ hr => (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_filter.mp hr).1)

theorem fold_sat (g : CNF Nat) : (fold g).Satisfiable ↔ g.Satisfiable := by
  by_cases h : TwoSAT.solve (short g) = true
  · rw [fold,ite_eq_left h]
    exact HornPair.quotientWith_sat (fun a model _ used => BinaryQuotient.edge_core_sound a (short_model model) used)
  · rw [fold,ite_eq_right h]
    constructor
    · rintro ⟨a,bad⟩
      simp [CNF.eval_cons,Clause.eval_nil] at bad
    · rintro ⟨a,model⟩
      exact (h ((binary_check g).mpr ⟨a,short_model model⟩)).elim

theorem fold_width {g : CNF Nat} {w : Nat} (width : ∀ r ∈ g, (r : Clause Nat).length ≤ w) :
    ∀ r ∈ fold g, (r : Clause Nat).length ≤ w := by
  intro r hr
  unfold fold at hr
  split at hr
  · exact HornPair.quotientWith_width _ _ _ width _ hr
  · obtain rfl := List.mem_singleton.mp hr
    exact Nat.zero_le _

private theorem short_poly : ComputableInPolyTime (short (V := Nat)) encCNF encCNF := by
  change ComputableInPolyTime (List.filter (fun r : Clause Nat => decide (r.length ≤ 2)))
    (encList BatchBinary.encRow) (encList BatchBinary.encRow)
  exact filter (unary_le' (length_list BatchBinary.encLit) (const 2))

set_option maxHeartbeats 350000 in
attribute [local irreducible] short BinaryQuotient.edges TwoSAT.solve HornPair.assignmentAt
    SignedPropagationSubstitution.rewrite in
theorem fold_poly : ComputableInPolyTime fold encCNF encCNF := by
  unfold fold
  let package := (id' (encIn := encCNF)).prod BinaryQuotient.edges_poly
  let branch := HornPair.quotientWith_poly.comp package
  have run : ComputableInPolyTime (fun g => HornPair.quotientWith g (BinaryQuotient.edges g)) encCNF encCNF :=
    branch.of_enc_eq (fun g => by unfold HornPair.quotientWith; rfl)
  exact (TwoSAT.computableInPolyTime_solve.comp short_poly).ite run (const ([[]] : CNF Nat))

private theorem sign_xor (b p q : Bool) : signedValue (signedValue b p) q = signedValue b (p ^^ q) := by
  cases b <;> cases p <;> cases q <;> rfl

private theorem sign_injective (b p q : Bool) : signedValue b p = signedValue b q → p = q := by
  cases b <;> cases p <;> cases q <;> decide

def compose {V : Type} (s : V → Nat × Bool) (t : Nat → Nat × Bool) (x : V) : Nat × Bool :=
  ((t (s x).1).1,(t (s x).1).2 ^^ (s x).2)

theorem unpack_compose {V : Type} (s : V → Nat × Bool) (t : Nat → Nat × Bool) (a : Nat → Bool) (x : V) :
    unpack (compose s t) a x = unpack s (unpack t a) x := by
  simp [compose,unpack,sign_xor]

private theorem paint_compose {V : Type} (s : V → Nat × Bool) (t : Nat → Nat × Bool) (f : CNF V) :
    paint t (paint s f) = paint (compose s t) f := by
  simp only [paint,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r _
  apply List.map_congr_left
  intro l _
  unfold mark compose
  rw [sign_xor,Bool.xor_comm]

noncomputable def copyKey (f : CNF Nat) : Copy → Nat × Bool :=
  compose (copyMark f) (labels (projectedHard f))

private theorem short_live {g : CNF Nat} {n : Nat} (used : n ∈ (short g).vars) : n ∈ g.vars := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,lit⟩

private theorem alias_agrees {g : CNF Nat} {a : Nat → Bool} (basis : (short g).eval a = true)
    {n : Nat} (live : n ∈ (short g).vars) : unpack (labels g) a n = a n :=
  HornPair.assignmentAt_forced (short_live live) (fun _ used => BinaryQuotient.edge_core_sound a basis used)

private theorem unpack_original {f : CNF Nat}
    (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) (nonempty : [] ∉ f)
    {a : Nat → Bool} (basis : (short (projectedHard f)).eval a = true)
    {x : Copy} (used : x ∈ f.occurrenceClauses.vars) :
    unpack (copyKey f) a x = unpack (copyMark f) a x := by
  rw [copyKey,unpack_compose]
  change signedValue (unpack (labels (projectedHard f)) a (copyMark f x).1) (copyMark f x).2 =
    signedValue (a (copyMark f x).1) (copyMark f x).2
  rw [alias_agrees basis (actual_binary_copy_live width nonempty used)]

theorem source_alias_exact {f : CNF Nat}
    (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) (nonempty : [] ∉ f)
    {x y : Copy} (hx : x ∈ f.occurrenceClauses.vars) (hy : y ∈ f.occurrenceClauses.vars) :
    (copyKey f x).1 = (copyKey f y).1 ↔
      ∃ flip : Bool, ∀ σ : Nat → Bool, (short f).eval σ = true → σ x.1 = signedValue (σ y.1) flip := by
  constructor
  · intro shared
    refine ⟨(copyKey f y).2 ^^ (copyKey f x).2,fun σ model => ?_⟩
    obtain ⟨a,basis,agrees⟩ := actual_binary_lift width nonempty model
    rw [agrees x hx,agrees y hy,← unpack_original width nonempty basis hx,← unpack_original width nonempty basis hy]
    unfold unpack
    rw [shared]
    cases a (copyKey f y).1 <;> cases (copyKey f x).2 <;> cases (copyKey f y).2 <;> rfl
  · rintro ⟨flip,rule⟩
    change HornPair.representative (projectedHard f) (BinaryQuotient.edges (projectedHard f)) (copyMark f x).1 =
      HornPair.representative (projectedHard f) (BinaryQuotient.edges (projectedHard f)) (copyMark f y).1
    apply BinaryQuotient.shared_representative (b := ((copyMark f y).2 ^^ flip) ^^ (copyMark f x).2)
      (actual_binary_copy_live width nonempty hx) (actual_binary_copy_live width nonempty hy)
    intro a basis
    obtain ⟨σ,model,agrees⟩ := (actual_binary_models width nonempty a).mp basis
    have law := rule σ model
    rw [agrees x hx,agrees y hy] at law
    unfold unpack at law
    have written := congrArg (fun b => signedValue b (copyMark f x).2) law
    rw [sign_xor,sign_xor,sign_xor] at written
    simp at written
    simpa only [signedValue,Bool.false_eq_true,ite_false,Bool.xor_assoc] using written

theorem same_copy_key {f : CNF Nat}
    (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) (nonempty : [] ∉ f)
    (consistent : (short (projectedHard f)).Satisfiable)
    {x y : Copy} (hx : x ∈ f.occurrenceClauses.vars) (hy : y ∈ f.occurrenceClauses.vars)
    (same : x.1 = y.1) : copyKey f x = copyKey f y := by
  have common := (source_alias_exact width nonempty hx hy).mpr ⟨false,fun σ _ => congrArg σ same⟩
  obtain ⟨a,basis⟩ := consistent
  obtain ⟨σ,_,reads⟩ := (actual_binary_models width nonempty a).mp basis
  have equal : unpack (copyKey f) a x = unpack (copyKey f) a y := by
    rw [unpack_original width nonempty basis hx,unpack_original width nonempty basis hy,
      ← reads x hx,← reads y hy,same]
  refine Prod.ext common ?_
  unfold unpack at equal
  rw [common] at equal
  exact sign_injective _ _ _ equal

private theorem cycle_row {vs : List Copy} {row : Clause Copy} (seen : row ∈ CNF.implicationCycle vs) :
    ∃ x ∈ vs, ∃ y ∈ vs, row = [(x,false),(y,true)] := by
  cases vs with
  | nil => simp [CNF.implicationCycle] at seen
  | cons first rest =>
    have go (v : Copy) (tail : List Copy) (hv : v ∈ first :: rest)
        (part : tail ⊆ first :: rest) (whereRow : row ∈ CNF.implicationPath first v tail) :
        ∃ x ∈ first :: rest, ∃ y ∈ first :: rest, row = [(x,false),(y,true)] := by
      induction tail generalizing v with
      | nil =>
        exact ⟨v,hv,first,List.mem_cons_self,List.mem_singleton.mp whereRow⟩
      | cons next tail ih =>
        rcases List.mem_cons.mp whereRow with h | h
        · exact ⟨v,hv,next,part List.mem_cons_self,h⟩
        · exact ih next (part List.mem_cons_self) (fun _ ht => part (List.mem_cons_of_mem _ ht)) h
    exact go first rest List.mem_cons_self (fun _ h => List.mem_cons_of_mem _ h) seen

private theorem painted_links_taut {f : CNF Nat}
    (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3) (nonempty : [] ∉ f)
    (consistent : (short (projectedHard f)).Satisfiable) :
    ∀ row ∈ paint (copyKey f) (links f), tautology row = true := by
  intro row seen
  obtain ⟨old,used,rfl⟩ := List.mem_map.mp seen
  obtain ⟨v,_,on⟩ := List.mem_flatMap.mp used
  obtain ⟨x,hx,y,hy,rfl⟩ := cycle_row on
  obtain ⟨xLive,xName⟩ := List.mem_filter.mp hx
  obtain ⟨yLive,yName⟩ := List.mem_filter.mp hy
  have key := same_copy_key width nonempty consistent xLive yLive
    ((beq_iff_eq.mp xName).trans (beq_iff_eq.mp yName).symm)
  change tautology ([(x,false),(y,true)].map (mark (copyKey f))) = true
  simp only [List.map_cons,List.map_nil,mark,key]
  cases (copyKey f y).2 <;> simp [tautology,opposite,signedValue]

private theorem payload_paint {f : CNF Nat} {p : Copy → Nat × Bool} {q : Nat → Nat × Bool}
    (same : ∀ x ∈ f.occurrenceClauses.vars, p x = q x.1) :
    paint p f.occurrenceClauses = paint q f := by
  conv_rhs => rw [← CNF.relabel_occurrenceClauses f]
  simp only [paint,CNF.relabel,Clause.relabel,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro r hr
  apply List.map_congr_left
  intro l lit
  have on : l.1 ∈ f.occurrenceClauses.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,lit⟩
  simp [mark,same _ on,Prod.map]

theorem actual_fold_source {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) (consistent : (short f).Satisfiable) :
    ∃ s : Nat → Nat × Bool, (fold (projectedHard f)).Perm (SignedPropagationSubstitution.rewrite s f) ∧
      ∀ x ∈ f.occurrenceClauses.vars, copyKey f x = s x.1 := by
  classical
  have model := (actual_binary_existence width nonempty).mpr consistent
  have check := (binary_check (projectedHard f)).mpr model
  let s (v : Nat) := if h : ∃ x ∈ f.occurrenceClauses.vars, (x : Copy).1 = v then
    copyKey f (Classical.choose h) else (v,false)
  have markSame (x : Copy) (hx : x ∈ f.occurrenceClauses.vars) : copyKey f x = s x.1 := by
    have h : ∃ y ∈ f.occurrenceClauses.vars, (y : Copy).1 = x.1 := ⟨x,hx,rfl⟩
    simp only [s,dite_eq_left h]
    exact same_copy_key width nonempty model hx (Classical.choose_spec h).1 (Classical.choose_spec h).2.symm
  have p := ((recovered_paint width nonempty).map (List.map (mark (labels (projectedHard f))))).filter
    (fun row => !tautology row)
  change ((paint (labels (projectedHard f)) (projectedHard f)).filter (fun row => !tautology row)).Perm
    ((paint (labels (projectedHard f)) (paint (copyMark f) f.toThreeOccurrence)).filter (fun row => !tautology row)) at p
  rw [paint_compose] at p
  change (HornPair.quotientWith (projectedHard f) (BinaryQuotient.edges (projectedHard f))).Perm
    ((paint (copyKey f) f.toThreeOccurrence).filter (fun row => !tautology row)) at p
  have onlyData : (paint (copyKey f) f.toThreeOccurrence).filter (fun row => !tautology row) =
      SignedPropagationSubstitution.rewrite s f := by
    have data :
        paint (copyKey f) f.toThreeOccurrence =
          paint (copyKey f) f.occurrenceClauses ++ paint (copyKey f) (links f) := by
      change paint (copyKey f) (f.occurrenceClauses ++ links f) = _
      simp [paint]
    have vanish : (paint (copyKey f) (links f)).filter (fun row => !tautology row) = [] :=
      List.filter_eq_nil_iff.mpr (fun r hr => by simp [painted_links_taut width nonempty model r hr])
    rw [data,List.filter_append,vanish,List.append_nil,payload_paint markSame]
    rfl
  rw [fold,ite_eq_left check]
  exact ⟨s,onlyData ▸ p,markSame⟩

theorem actual_fold_rows {f : CNF Nat} (width : ∀ r ∈ f, (r : Clause Nat).length ≤ 3)
    (nonempty : [] ∉ f) : (fold (projectedHard f)).length ≤ f.length := by
  by_cases consistent : (short f).Satisfiable
  · obtain ⟨s,shape,_⟩ := actual_fold_source width nonempty consistent
    exact shape.length_eq.le.trans (SignedPropagationSubstitution.rewrite_length s f)
  · have no : TwoSAT.solve (short (projectedHard f)) ≠ true := fun check =>
      consistent ((actual_binary_existence width nonempty).mp ((binary_check _).mp check))
    have positive : 1 ≤ f.length := by
      cases f with
      | nil => exact (consistent ⟨fun _ => false,rfl⟩).elim
      | cons _ _ => simp
    simpa [fold,no] using positive

#print axioms fold_sat
#print axioms fold_poly
#print axioms source_alias_exact
#print axioms actual_fold_source
#print axioms actual_fold_rows

end CanonicalResidual.PrivateWireContraction.CopyFold
