import ResidualSeedAutarkyCompactPaired
import ResidualHornPairSaturation
import SignedPropagationSubstitution

namespace CanonicalResidual.SeedAutarky.Compact.RailAlias

open Cslib.Logic.PL
open AutarkyWidth (rail rail_injective)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain 

set_option maxRecDepth 13000
set_option maxHeartbeats 3200000

abbrev Image := Nat × Bool
abbrev Moves := List (Nat × Nat)

def readBinary (g : CNF Nat) : Oracle := GuardImplicationTable.build (ImplicationCover.base g)

def equalRails (o : Oracle) (i j : Nat) : Bool :=
  GuardImplicationTable.precedes o (i,true) (j,true) &&
  GuardImplicationTable.precedes o (j,true) (i,true)

def testPair (o : Oracle) (u v : Nat) (flip : Bool) : Bool :=
  equalRails o (rail (u,true)) (rail (v,true ^^ flip)) &&
  equalRails o (rail (u,false)) (rail (v,false ^^ flip))

def Alias (g : CNF Nat) (u v : Nat) (flip : Bool) : Prop :=
  ∀ a : Nat → Bool,(ImplicationCover.base g).eval a = true →
    ∀ s : Bool,a (rail (u,s)) = a (rail (v,s ^^ flip))

theorem equal_exact (g : CNF Nat) (i j : Nat) :
    equalRails (readBinary g) i j = true ↔
      ∀ a : Nat → Bool,(ImplicationCover.base g).eval a = true → a i = a j := by
  simp only [equalRails,readBinary,Bool.and_eq_true,
    GuardImplicationTable.precedes_exact (ImplicationCover.base_width g),
    GuardAnchorOrder.Precedes,Literal.eval,beq_iff_eq]
  constructor
  · rintro ⟨forward,back⟩ a model
    cases u : a i <;> cases v : a j
    · rfl
    · have h := back a model v
      simp [u] at h
    · have h := forward a model u
      simp [v] at h
    · rfl
  · intro agrees
    exact ⟨fun a model hi => (agrees a model).symm.trans hi,fun a model hj => (agrees a model).trans hj⟩

theorem testPair_exact (g : CNF Nat) (u v : Nat) (flip : Bool) :
    testPair (readBinary g) u v flip = true ↔ Alias g u v flip := by
  simp only [testPair,Bool.and_eq_true,equal_exact,Alias]
  constructor
  · rintro ⟨yes,no⟩ a model s
    cases s
    · exact no a model
    · exact yes a model
  · exact fun h => ⟨fun a model => h a model true,fun a model => h a model false⟩

private theorem self_alias (g : CNF Nat) (u : Nat) : Alias g u u false := by
  intro a model s
  cases s <;> rfl

private theorem swap_alias {g : CNF Nat} {u v : Nat} {b : Bool} (h : Alias g u v b) :
    Alias g v u b := by
  intro a model s
  cases b <;> cases s
  all_goals first | exact (h a model false).symm | exact (h a model true).symm

private theorem trans_alias {g : CNF Nat} {u v w : Nat} {b c : Bool}
    (h : Alias g u v b) (k : Alias g v w c) : Alias g u w (b ^^ c) := by
  intro a model s
  cases b <;> cases c <;> cases s
  all_goals first
    | exact (h a model false).trans (k a model false)
    | exact (h a model false).trans (k a model true)
    | exact (h a model true).trans (k a model false)
    | exact (h a model true).trans (k a model true)

def related (o : Oracle) (u v : Nat) : Bool := testPair o u v false || testPair o u v true

theorem related_exact (g : CNF Nat) (u v : Nat) :
    related (readBinary g) u v = true ↔ ∃ flip : Bool,Alias g u v flip := by
  rw [related,Bool.or_eq_true,testPair_exact,testPair_exact]
  constructor
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rintro ⟨flip,h⟩
    cases flip
    · exact Or.inl h
    · exact Or.inr h

def choose (o : Oracle) (names : List Nat) (u : Nat) : Image :=
  match names.find? (related o u) with
  | none => (u,false)
  | some v => (v,!(testPair o u v false))

theorem choose_valid (g : CNF Nat) (names : List Nat) (u : Nat) :
    Alias g u (choose (readBinary g) names u).1 (choose (readBinary g) names u).2 := by
  unfold choose
  cases chosen : names.find? (related (readBinary g) u) with
  | none => exact self_alias g u
  | some v =>
    have found := List.find?_some (p := related (readBinary g) u) chosen
    cases direct : testPair (readBinary g) u v false with
    | false =>
      have inverted : testPair (readBinary g) u v true = true := by simpa [related,direct] using found
      simpa only [direct,Bool.not_false] using (testPair_exact g u v true).mp inverted
    | true => simpa only [direct,Bool.not_true] using (testPair_exact g u v false).mp direct

theorem chosen_representative_eq {g : CNF Nat} {names : List Nat} {u v : Nat} {flip : Bool}
    (hu : u ∈ names) (h : Alias g u v flip) :
    (choose (readBinary g) names u).1 = (choose (readBinary g) names v).1 := by
  have preds : related (readBinary g) u = related (readBinary g) v := by
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [related_exact,related_exact]
    exact ⟨fun ⟨_,k⟩ => ⟨_,trans_alias (swap_alias h) k⟩,
      fun ⟨_,k⟩ => ⟨_,trans_alias h k⟩⟩
  cases hw : names.find? (related (readBinary g) u) with
  | none =>
    exact ((List.find?_eq_none.mp hw u hu) ((related_exact g u u).mpr ⟨false,self_alias g u⟩)).elim
  | some w => simp [choose,← preds,hw]

def pairRows (u : Nat) (image : Image) : Moves :=
  [(rail (u,true),rail (image.1,true ^^ image.2)),
   (rail (u,false),rail (image.1,false ^^ image.2))]

def moves (names : List Nat) (g : CNF Nat) : Moves :=
  let o := readBinary g
  names.flatMap fun u => pairRows u (choose o names u)

def rename (rows : Moves) (v : Nat) : Nat :=
  ((rows.find? (fun p => p.1 == v)).map Prod.snd).getD v

theorem rename_rail {names : List Nat} {u : Nat} (hu : u ∈ names) (g : CNF Nat) (b : Bool) :
    rename (moves names g) (rail (u,b)) =
      rail ((choose (readBinary g) names u).1,b ^^ (choose (readBinary g) names u).2) := by
  let o := readBinary g
  let atRail := rail (u,b)
  let target := rail ((choose o names u).1,b ^^ (choose o names u).2)
  have row (w : Nat) (s : Bool) :
      (rail (w,s),rail ((choose o names w).1,s ^^ (choose o names w).2)) ∈
        pairRows w (choose o names w) := by cases s <;> simp [pairRows]
  have there : (atRail,target) ∈ moves names g := List.mem_flatMap.mpr ⟨u,hu,row u b⟩
  change ((List.find? (fun p : Nat × Nat => p.1 == atRail) (moves names g)).map Prod.snd).getD atRail = target
  cases found : (moves names g).find? (fun p => p.1 == atRail) with
  | none => exact ((List.find?_eq_none.mp found _ there) (beq_iff_eq.mpr rfl)).elim
  | some pair =>
    obtain ⟨w,_,picked⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    have key : pair.1 = atRail := beq_iff_eq.mp
      (List.find?_some (p := fun p : Nat × Nat => p.1 == atRail) found)
    simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at picked
    rcases picked with h | h
    · cases h
      change rail (w,true) = rail (u,b) at key
      have aliases := rail_injective key
      have same := congrArg Prod.fst aliases
      have sign := congrArg Prod.snd aliases
      simp only at same sign
      subst w; subst b
      rfl
    · cases h
      change rail (w,false) = rail (u,b) at key
      have aliases := rail_injective key
      have same := congrArg Prod.fst aliases
      have sign := congrArg Prod.snd aliases
      simp only at same sign
      subst w; subst b
      rfl

theorem rename_preserves (g : CNF Nat) (names : List Nat) {a : Nat → Bool} (model : g.eval a = true)
    (v : Nat) : a (rename (moves names g) v) = a v := by
  have low : (ImplicationCover.base g).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1
  unfold rename
  cases found : (moves names g).find? (fun p => p.1 == v) with
  | none => rfl
  | some p =>
    obtain ⟨u,_,seen⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
    have key : p.1 = v := beq_iff_eq.mp (List.find?_some (p := fun p : Nat × Nat => p.1 == v) found)
    simp only [pairRows,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact (((choose_valid g names u) a low true).symm.trans (congrArg a key))
    · exact (((choose_valid g names u) a low false).symm.trans (congrArg a key))

def changed (rows : Moves) : Bool := rows.any fun p => !(p.1 == p.2)

/-- Literal deduplication and tautology removal are done only after the aliases are applied. -/
def quotient (g : CNF Nat) (rows : Moves) : CNF Nat :=
  ((HornPair.clean (g.relabel (rename rows))).filter
    (fun r => !SignedPropagationSubstitution.tautology r)).dedup

theorem quotient_eval (g : CNF Nat) (rows : Moves) (a : Nat → Bool) :
    (quotient g rows).eval a = g.eval (a ∘ rename rows) := by
  rw [← CNF.eval_relabel]
  have clean : (HornPair.clean (g.relabel (rename rows))).eval a = (g.relabel (rename rows)).eval a :=
    HornPair.clean_eval _ _
  rw [← clean,Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr
    cases taut : SignedPropagationSubstitution.tautology r with
    | true => exact SignedPropagationSubstitution.tautology_true r a taut
    | false => exact yes r (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hr,by simp [taut]⟩))
  · exact fun yes r hr => yes r (List.mem_filter.mp (List.mem_dedup.mp hr)).1

theorem quotient_width {g : CNF Nat} {n : Nat} (width : ∀ r ∈ g,r.length ≤ n) (rows : Moves) :
    ∀ r ∈ quotient g rows,r.length ≤ n := by
  intro r hr
  have present := (List.mem_filter.mp (List.mem_dedup.mp hr)).1
  apply HornPair.clean_width _ n _ r present
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  exact (List.length_map ..).le.trans (width q hq)

theorem quotient_models {g : CNF Nat} {names : List Nat} (a : Nat → Bool) (model : g.eval a = true) :
    (quotient g (moves names g)).eval a = true := by
  have same : a ∘ rename (moves names g) = a := funext (rename_preserves g names model)
  rw [quotient_eval,same,model]

def reduced (g : CNF Nat) (rows : Moves) : CNF Nat :=
  ClauseMinimum.normalize (quotient g rows)

theorem reduced_eval (g : CNF Nat) (rows : Moves) (a : Nat → Bool) :
    (reduced g rows).eval a = g.eval (a ∘ rename rows) :=
  (ClauseMinimum.normalize_model _ _).trans (quotient_eval g rows a)

theorem reduced_width {g : CNF Nat} {n : Nat} (width : ∀ r ∈ g, r.length ≤ n) (rows : Moves) :
    ∀ r ∈ reduced g rows,r.length ≤ n := by
  have stage_width (f : CNF Nat) (inside : ∀ r ∈ f,r.length ≤ n) :
      ∀ r ∈ ClauseMinimum.stage f,r.length ≤ n := by
    intro r hr
    unfold ClauseMinimum.stage at hr
    split at hr
    · exact inside r hr
    · obtain ⟨q,hq,reached⟩ := List.mem_filterMap.mp hr
      exact (ClauseMinimum.reached_sublist reached).length_le.trans (inside q hq)
  let f := quotient g rows
  change ∀ r ∈ ClauseMinimum.normalize f,r.length ≤ n
  rw [ClauseMinimum.normalize_iterate]
  have iterate (k : Nat) : ∀ r ∈ ClauseMinimum.stage^[k] f,r.length ≤ n := by
    induction k with
    | zero => exact quotient_width width rows
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact stage_width _ ih
  exact iterate _

/-- The quotient preserves the feasibility of every single activation query. -/
theorem reduced_live_iff (g : CNF Nat) (names : List Nat) (v : Nat) :
    (∃ a : Nat → Bool,(reduced g (moves names g)).eval a = true ∧ a (rename (moves names g) v) = true) ↔
      ∃ a : Nat → Bool,g.eval a = true ∧ a v = true := by
  constructor
  · rintro ⟨a,model,on⟩
    exact ⟨a ∘ rename (moves names g), (reduced_eval _ _ _).symm.trans model,on⟩
  · rintro ⟨a,model,on⟩
    exact ⟨a,(ClauseMinimum.normalize_model _ _).trans (quotient_models a model),
      (rename_preserves g names model v).trans on⟩

#print axioms testPair_exact
#print axioms related_exact
#print axioms choose_valid
#print axioms chosen_representative_eq
#print axioms rename_rail
#print axioms rename_preserves
#print axioms quotient_eval
#print axioms quotient_width
#print axioms quotient_models
#print axioms reduced_width
#print axioms reduced_live_iff

end CanonicalResidual.SeedAutarky.Compact.RailAlias
