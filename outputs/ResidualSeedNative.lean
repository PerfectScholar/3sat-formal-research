import ResidualSeedBarrier
import ResidualHubNative

/-! Native reinforcement of the shared-anchor reduction. -/
namespace CanonicalResidual.Obligation

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM
open ComputableInPolyTime DistinctSupports

private def negRow (v : Nat) : Clause Nat := [(0,true),(9,true),(v,false)]

def guardRow (a r : Nat) : Clause Nat := [(a,false),(shift r 4,true),(shift r 5,true)]

def rootList (f : CNF Nat) : List Nat :=
  2 :: f.distinctVars.map Separator.offsetRoot

def nativeReinforced (f : CNF Nat) : CNF Nat :=
  let source := Separator.nativeAnchored f
  let roots := rootList f
  source ++ (source.distinctVars.map negRow ++ (roots.map (guardRow 0) ++ roots.map (guardRow 9)))

private theorem toFinset_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (xs : List A) (f : A → B) : (xs.map f).toFinset = xs.toFinset.image f := by
  ext x
  simp [List.mem_map, Finset.mem_image]

theorem map_encode (build : Nat → Clause Nat) (ds : List Nat) :
    encode (ds.map build) =
      (ds.toFinset.image (fun v => (build v).toFinset)).filter fun r => ¬ Tautological r := by
  simp [encode, toFinset_map, Finset.image_image, Function.comp_def]

private theorem negRow_set (v : Nat) : (negRow v).toFinset = negativeLink v := by
  simp [negRow,negativeLink]

private theorem guardRow_set (a r : Nat) : (guardRow a r).toFinset = guard a r := by
  simp [guardRow,guard]

private theorem neg_taut (v : Nat) : Tautological (negativeLink v) ↔ v = 0 ∨ v = 9 := by
  constructor
  · rintro ⟨⟨w,s⟩,first,second⟩
    cases s
    · have f : w = v := by simpa [negativeLink] using first
      have t : w = 0 ∨ w = 9 := by simpa [negativeLink] using second
      exact f ▸ t
    · have f : w = v := by simpa [negativeLink] using second
      have t : w = 0 ∨ w = 9 := by simpa [negativeLink] using first
      exact f ▸ t
  · rintro (rfl | rfl) <;> decide

theorem guard_clean {a r : Nat} (low : a < 18) (high : 2 ≤ r) :
    ¬ Tautological (guard a r) := by
  have ne4 : a ≠ shift r 4 := by intro eq; change a = 9*r+4 at eq; omega
  have ne5 : a ≠ shift r 5 := by intro eq; change a = 9*r+5 at eq; omega
  rintro ⟨⟨v,s⟩,first,second⟩
  cases s
  · have eq : v = a := by simpa [guard] using first
    subst v
    simp [guard,ne4,ne5] at second
  · have eq : v = a := by simpa [guard] using second
    subst v
    simp [guard,ne4,ne5] at first

theorem rootList_set (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    (rootList f).toFinset = sourceRoots (encode f) := by
  rw [rootList,List.toFinset_cons,toFinset_map,CNF.distinctVars_toFinset,
    ← vars_encode_no_taut f clean]
  simp [sourceRoots, Finset.map_eq_image]

private theorem neg_encoding (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode ((Separator.nativeAnchored f).distinctVars.map negRow) = negativeLinks (encode f) := by
  rw [map_encode,CNF.distinctVars_toFinset, ← vars_encode_no_taut _ (Separator.nativeAnchored_clean f clean),
    Separator.nativeAnchored_encoding f clean,Separator.anchored_vars]
  simp only [negRow_set]
  ext row
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨v,used,rfl⟩,allowed⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨used,
      fun h => allowed ((neg_taut v).mpr (Or.inl h)),
      fun h => allowed ((neg_taut v).mpr (Or.inr h))⟩,rfl⟩
  · intro member
    obtain ⟨v,used,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨used,v0,v9⟩ := Finset.mem_filter.mp used
    exact ⟨⟨v,used,rfl⟩,fun h => ((neg_taut v).mp h).elim v0 v9⟩

theorem guard_encoding (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset)
    (a : Nat) (small : a < 18) :
    encode ((rootList f).map (guardRow a)) = (sourceRoots (encode f)).image (guard a) := by
  rw [map_encode,rootList_set f clean]
  simp only [guardRow_set]
  apply Finset.filter_true_of_mem
  intro c present
  obtain ⟨r,used,rfl⟩ := Finset.mem_image.mp present
  exact guard_clean small (sourceRoots_ge used)

theorem nativeReinforced_encode (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode (nativeReinforced f) = reinforced (encode f) := by
  unfold nativeReinforced
  rw [encode_append,encode_append,encode_append,Separator.nativeAnchored_encoding f clean,
    neg_encoding f clean,guard_encoding f clean 0 (by decide),guard_encoding f clean 9 (by decide)]
  congr 2
  ext c
  simp only [guards,Finset.mem_union,Finset.mem_image,Finset.mem_biUnion,Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩)
    · exact ⟨r,hr,Or.inl rfl⟩
    · exact ⟨r,hr,Or.inr rfl⟩
  · rintro ⟨r,hr,rfl | rfl⟩
    · exact Or.inl ⟨r,hr,rfl⟩
    · exact Or.inr ⟨r,hr,rfl⟩

private abbrev encCl := encList (encPair encNat encBool)

private theorem negRow_poly : ComputableInPolyTime negRow encNat encCl :=
  consMap (const ((0 : Nat),true)) (consMap (const ((9 : Nat),true))
    (consMap (id'.prod (const false)) (const ([] : Clause Nat))))

theorem guardRow_poly (a : Nat) : ComputableInPolyTime (guardRow a) encNat encCl := by
  have times : ComputableInPolyTime (fun r : Nat => 9*r) encNat encNat :=
    binary_mul.comp ((const (9 : Nat)).prod id')
  have point (n : Nat) : ComputableInPolyTime (fun r : Nat => (9*r+n,true)) encNat (encPair encNat encBool) :=
    (binary_add' times (const n)).prod (const true)
  exact consMap (const (a,false)) (consMap (point 4) (consMap (point 5) (const ([] : Clause Nat))))

theorem rootList_poly : ComputableInPolyTime rootList encCNF (encList encNat) :=
  consMap (const (2 : Nat)) ((ComputableInPolyTime.map Separator.offsetRoot_poly).comp
    (CNF.computableInPolyTime_distinctVars encNat))

theorem nativeReinforced_poly : ComputableInPolyTime nativeReinforced encCNF encCNF := by
  have vars : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have negative := (ComputableInPolyTime.map negRow_poly).comp (vars.comp Separator.nativeAnchored_poly)
  have low := (ComputableInPolyTime.map (guardRow_poly 0)).comp rootList_poly
  have high := (ComputableInPolyTime.map (guardRow_poly 9)).comp rootList_poly
  exact listAppend' Separator.nativeAnchored_poly (listAppend' negative (listAppend' low high))

private theorem nativeReinforced_width (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    ∀ c ∈ nativeReinforced f, c.length = 3 := by
  intro c present
  rcases List.mem_append.mp present with base | rest
  · exact Separator.nativeAnchored_width f width c base
  · rcases List.mem_append.mp rest with neg | guard
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp neg
      rfl
    · rcases List.mem_append.mp guard with left | right
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp left
        rfl
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp right
        rfl

theorem normalized_six (f : CNF Nat) :
    6 ≤ (vars (encode (SupportBlindReduction.reduceThreeSAT f))).card := by
  have original (q : CNF Nat) : 6 ≤ (vars (encode (SupportBlindReduction.native q))).card := by
    have shape := SupportBlindReduction.native_shape q
    rw [vars_encode_no_taut _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)]
    let pins := DistinctSupportPins.pins.relabel Fin.val
    have six : 6 ≤ (pins.vars.toFinset).card := by decide
    apply six.trans (Finset.card_le_card ?_)
    intro v present
    obtain ⟨r,hr,s,lit⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp present)
    exact List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨r,List.mem_append_right _ hr,s,lit⟩)
  unfold SupportBlindReduction.reduceThreeSAT
  split <;> exact original _

def ReinforcedFixed (cap : Nat) (f : CNF Nat) : Prop :=
  Separator.AnchoredFixed cap f ∧
    findRepair (cleanRows f) (logCap (cleanRows f)) = none

def query (f : CNF Nat) : CNF Nat := nativeReinforced (SupportBlindReduction.reduceThreeSAT f)

theorem query_poly : ComputableInPolyTime query encCNF encCNF :=
  nativeReinforced_poly.comp SupportBlindReduction.reduceThreeSAT_poly

private theorem query_encode (f : CNF Nat) :
    encode (query f) = reinforced (encode (SupportBlindReduction.reduceThreeSAT f)) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact nativeReinforced_encode _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)

theorem query_fixed (cap : Nat) (small : cap < 17) (f : CNF Nat) : ReinforcedFixed cap (query f) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  refine ⟨⟨⟨fun c hc => (nativeReinforced_width _ (fun r hr => (shape.1 r hr).1) c hc).le,
    ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [query_encode]
    exact reinforced_eliminate_fixed _ (encoded_source_width _ shape)
  · rw [query_encode]
    exact reinforced_no_matching _
  · rw [query_encode]
    exact fun _ _ one => reinforced_cut_fixed _ small one
  · apply reinforced_log_fixed (encode (SupportBlindReduction.reduceThreeSAT f))
    · rw [key_cleanRows,query_encode]
    · exact (normalized_six f).trans (sourceRoots_count _)

theorem query_sat (f : CNF Nat) : (query f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,query_encode,reinforced_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

theorem reinforcedFixed_npHard (cap : Nat) (small : cap < 17) :
    NPHard encCNF {f | ReinforcedFixed cap f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨query,query_poly,fun f =>
    ⟨fun yes => ⟨query_fixed cap small f,(query_sat f).mpr yes⟩,
      fun both => (query_sat f).mp both.2⟩⟩

theorem P_eq_NP_if_reinforced_solver (cap : Nat) (small : cap < 17) (solver : CNF Nat → Bool)
    (native : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f, ReinforcedFixed cap f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ query)
    (native.comp query_poly) (fun f => (correct (query f) (query_fixed cap small f)).trans (query_sat f)) enc

end CanonicalResidual.Obligation

#print axioms CanonicalResidual.Obligation.nativeReinforced_encode
#print axioms CanonicalResidual.Obligation.nativeReinforced_poly
#print axioms CanonicalResidual.Obligation.reinforcedFixed_npHard
#print axioms CanonicalResidual.Obligation.P_eq_NP_if_reinforced_solver
