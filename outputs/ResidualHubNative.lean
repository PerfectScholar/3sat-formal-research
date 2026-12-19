import ResidualHubObstruction
import ResidualSeparatorSearch
import BalancedGridNative

/-! The shared-anchor obstruction on the native binary-name CNF encoding. -/
namespace CanonicalResidual.Separator

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM
open ComputableInPolyTime DistinctSupports

private def nativeSeedRow : Clause Nat := [(0,true), (1,true), (2,true)]

private def nativeSeed (f : CNF Nat) : CNF Nat := f.relabel offsetRoot ++ [nativeSeedRow]

private def nativeLink (v : Nat) : Clause Nat := [(0,true), (9,true), (v,true)]

def nativeBase (f : CNF Nat) : CNF Nat := nativeBalancedPad (nativeSeed f)

def nativeAnchored (f : CNF Nat) : CNF Nat :=
  let core := nativeBase f
  core ++ core.distinctVars.map nativeLink

private theorem uniform_sign_no_taut {c : Clause Nat} {s : Bool}
    (uniform : ∀ l ∈ c, l.2 = s) : ¬ Tautological c.toFinset := by
  rintro ⟨⟨v,b⟩, pos, neg⟩
  have p : b = s := uniform (v,b) (List.mem_toFinset.mp pos)
  have n : (!b) = s := uniform (v,!b) (List.mem_toFinset.mp neg)
  cases b <;> simp_all

private theorem seed_encoding (f : CNF Nat) : encode (nativeSeed f) = seed (encode f) := by
  have seedKey : encode ([nativeSeedRow] : CNF Nat) = {seedRow} := by decide
  rw [nativeSeed, encode_append, encode_rename, seedKey, seed]

private theorem seed_clean (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    ∀ c ∈ nativeSeed f, ¬ Tautological c.toFinset := by
  intro c hc
  rcases List.mem_append.mp hc with old | marker
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
    rw [← row_map, tautological_map]
    exact clean r hr
  · obtain rfl := List.mem_singleton.mp marker
    decide

private theorem oriented_clean (phase : Bool) (v : Nat) :
    ∀ c ∈ orientedGrid phase v, ¬ Tautological c.toFinset := by
  intro c present
  rw [orientedGrid_relabel] at present
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp present
  rw [← row_map, tautological_map]
  cases phase
  · exact (show ∀ c ∈ orientedGrid false 0, ¬ Tautological c.toFinset by decide) q hq
  · exact (show ∀ c ∈ orientedGrid true 0, ¬ Tautological c.toFinset by decide) q hq

theorem base_clean (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    ∀ c ∈ nativeBase f, ¬ Tautological c.toFinset := by
  intro c present
  rcases List.mem_append.mp present with old | new
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
    rw [← row_map, tautological_map]
    exact seed_clean f clean r hr
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp new
    exact (List.mem_append.mp hv).elim (oriented_clean true v c) (oriented_clean false v c)

private theorem link_encoding (v : Nat) : encode ([nativeLink v] : CNF Nat) = {link v} := by
  have clean : ¬ Tautological (nativeLink v).toFinset := uniform_sign_no_taut (s := true) (by simp [nativeLink])
  simp [nativeLink] at clean
  simp [encode, nativeLink, link, clean]

private theorem links_encoding (names : List Nat) :
    encode (names.map nativeLink) = names.toFinset.image link := by
  induction names with
  | nil => simp [encode]
  | cons v names ih =>
    change encode ([nativeLink v] ++ names.map nativeLink) = (v :: names).toFinset.image link
    rw [encode_append, link_encoding, ih, List.toFinset_cons, Finset.image_insert, Finset.singleton_union]

theorem nativeBase_encoding (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode (nativeBase f) = base (encode f) := by
  unfold nativeBase base
  rw [nativePadWith_encode_no_taut nativeBalancedGrid balancedShape encode_balancedGrid _ (seed_clean f clean),
    seed_encoding]

theorem nativeAnchored_encoding (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode (nativeAnchored f) = anchored (encode f) := by
  change encode (nativeBase f ++ (nativeBase f).distinctVars.map nativeLink) = _
  rw [encode_append, links_encoding, CNF.distinctVars_toFinset,
    ← vars_encode_no_taut _ (base_clean f clean), nativeBase_encoding f clean]
  rfl

theorem base_width (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    ∀ c ∈ nativeBase f, c.length = 3 := by
  intro c present
  rcases List.mem_append.mp present with old | gadget
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
    rw [Clause.length_relabel]
    rcases List.mem_append.mp hr with renamed | marker
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp renamed
      simpa only [Clause.length_relabel] using width s hs
    · obtain rfl := List.mem_singleton.mp marker
      rfl
  · obtain ⟨v, _, row⟩ := List.mem_flatMap.mp gadget
    exact nativeBalancedGrid_width v c row

theorem nativeAnchored_width (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    ∀ r ∈ nativeAnchored f, r.length = 3 := by
  intro c present
  rcases List.mem_append.mp present with old | linkRow
  · exact base_width f width c old
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp linkRow
    rfl

theorem nativeAnchored_clean (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    ∀ c ∈ nativeAnchored f, ¬ Tautological c.toFinset := by
  intro c present
  rcases List.mem_append.mp present with source | linkRow
  · exact base_clean f clean c source
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp linkRow
    exact uniform_sign_no_taut (s := true) (by simp [nativeLink])

theorem offsetRoot_poly : ComputableInPolyTime (fun v : Nat => offsetRoot v) encNat encNat := by
  exact binary_add' id' (const (2 : Nat))

private theorem nativeSeed_poly : ComputableInPolyTime nativeSeed encCNF encCNF :=
  listAppend' (CNF.computableInPolyTime_relabel offsetRoot_poly) (const ([nativeSeedRow] : CNF Nat))

private abbrev encCl := encList (encPair encNat encBool)

private theorem nativeLink_poly : ComputableInPolyTime nativeLink encNat encCl :=
  consMap (const ((0 : Nat), true)) (consMap (const ((9 : Nat), true))
    (consMap (id'.prod (const true)) (const ([] : Clause Nat))))

theorem nativeBase_poly : ComputableInPolyTime nativeBase encCNF encCNF :=
  nativeBalancedPad_poly.comp nativeSeed_poly

theorem nativeAnchored_poly : ComputableInPolyTime nativeAnchored encCNF encCNF := by
  have names : ComputableInPolyTime (fun f : CNF Nat => f.distinctVars) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  exact listAppend' nativeBase_poly (((ComputableInPolyTime.map nativeLink_poly).comp names).comp nativeBase_poly)

def AnchoredFixed (cap : Nat) (f : CNF Nat) : Prop :=
  JointFixed f ∧ ∀ fence inside : Finset Nat, fence.card ≤ 1 →
    cutCheck cap (encode f) fence inside = false

def anchoredImage (f : CNF Nat) : CNF Nat := nativeAnchored (SupportBlindReduction.reduceThreeSAT f)

theorem anchoredImage_poly : ComputableInPolyTime anchoredImage encCNF encCNF :=
  nativeAnchored_poly.comp SupportBlindReduction.reduceThreeSAT_poly

private theorem anchoredImage_encode (f : CNF Nat) :
    encode (anchoredImage f) = anchored (encode (SupportBlindReduction.reduceThreeSAT f)) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact nativeAnchored_encoding _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)

theorem anchoredImage_fixed (cap : Nat) (small : cap < 17) (f : CNF Nat) :
    AnchoredFixed cap (anchoredImage f) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have width := encoded_source_width _ shape
  refine ⟨⟨fun c hc => (nativeAnchored_width _ (fun r hr => (shape.1 r hr).1) c hc).le,
    ?_, ?_⟩, ?_⟩
  · rw [anchoredImage_encode]
    exact anchored_elimination_fixed _ width
  · rw [anchoredImage_encode]
    exact anchored_no_matching _
  · rw [anchoredImage_encode]
    exact fun fence inside one => anchored_cutCheck_false _ cap small one

theorem anchoredImage_search_fixed (cap : Nat) (small : cap < 17) (f : CNF Nat) :
    firstCut cap (encode (anchoredImage f)) = none :=
  firstCut_none_of_checks (anchoredImage_fixed cap small f).2

theorem anchoredImage_sat (f : CNF Nat) : (anchoredImage f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode, anchoredImage_encode, anchored_sat, sat_encode, SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun model => ⟨SupportBlindReduction.reduceThreeSAT_shape f, model⟩, And.right⟩

theorem anchoredFixedSAT_npHard (cap : Nat) (small : cap < 17) :
    NPHard encCNF {f | AnchoredFixed cap f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨anchoredImage, anchoredImage_poly, fun f =>
    ⟨fun yes => ⟨anchoredImage_fixed cap small f, (anchoredImage_sat f).mpr yes⟩,
      fun result => (anchoredImage_sat f).mp result.2⟩⟩

theorem P_eq_NP_if_anchored_solver (cap : Nat) (small : cap < 17) (solver : CNF Nat → Bool)
    (native : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f, AnchoredFixed cap f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ anchoredImage)
    (native.comp anchoredImage_poly)
    (fun f => (correct (anchoredImage f) (anchoredImage_fixed cap small f)).trans (anchoredImage_sat f)) enc

end CanonicalResidual.Separator

#print axioms CanonicalResidual.Separator.nativeAnchored_poly
#print axioms CanonicalResidual.Separator.anchoredImage_fixed
#print axioms CanonicalResidual.Separator.anchoredFixedSAT_npHard
#print axioms CanonicalResidual.Separator.P_eq_NP_if_anchored_solver
