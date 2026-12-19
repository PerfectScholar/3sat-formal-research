import ResidualSparePairs
import ResidualSeedNative

/-! Compile the three spare broadcast pairs on binary-name CNF. -/
namespace CanonicalResidual.Phase.Spares

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Turing.MultiTapeTM
open ComputableInPolyTime

private def wire (i : Fin 3) (v : Nat) : CNF Nat :=
  if v = lo i ∨ v = hi i then [] else
    [[(lo i,true),(hi i,true),(v,true)],[(lo i,true),(hi i,true),(v,false)]]

private def namesList (f : CNF Nat) : List Nat :=
  (Separator.nativeAnchored f).distinctVars

private def nativeExtra (f : CNF Nat) (i : Fin 3) : CNF Nat := (namesList f).flatMap (wire i)

def nativeSpare (f : CNF Nat) : CNF Nat :=
  Obligation.nativeReinforced f ++ (nativeExtra f 0 ++ (nativeExtra f 1 ++ nativeExtra f 2))

theorem wire_taut_free {a b v : Nat} (va : v ≠ a) (vb : v ≠ b) (s : Bool) :
    ¬ Tautological (busRow a b v s) := by
  cases s
  · rintro ⟨⟨w,negative⟩,hit,opposite⟩
    cases negative
    · have wv : w = v := by simpa [busRow] using hit
      have pair : w = a ∨ w = b := by simpa [busRow] using opposite
      exact (wv ▸ pair).elim va vb
    · have wv : w = v := by simpa [busRow] using opposite
      have pair : w = a ∨ w = b := by simpa [busRow] using hit
      exact (wv ▸ pair).elim va vb
  · rintro ⟨⟨w,s⟩,hit,opposite⟩
    cases s
    · simp [busRow] at hit
    · simp [busRow] at opposite

private theorem wire_set (i : Fin 3) (v : Nat) :
    encode (wire i v) =
      if v = lo i ∨ v = hi i then ∅ else {busRow (lo i) (hi i) v true,busRow (lo i) (hi i) v false} := by
  by_cases onPair : v = lo i ∨ v = hi i
  · simp [wire,onPair,encode]
  · have va : v ≠ lo i := fun h => onPair (Or.inl h)
    have vb : v ≠ hi i := fun h => onPair (Or.inr h)
    have f0 := wire_taut_free va vb false
    have f1 := wire_taut_free va vb true
    simp only [busRow] at f0 f1
    simp only [wire,onPair,encode,busRow]
    simp [f0,f1]

theorem encode_flat {A : Type} [DecidableEq A] (vs : List A) (f : A → CNF Nat) :
    encode (vs.flatMap f) = vs.toFinset.biUnion fun v => encode (f v) := by
  induction vs with
  | nil => simp [encode]
  | cons v vs ih =>
    simp only [List.flatMap_cons,encode_append,ih,List.toFinset_cons,Finset.biUnion_insert]

private theorem extra_encoding (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset)
    (i : Fin 3) : encode (nativeExtra f i) = extraFor (encode f) i := by
  unfold nativeExtra
  rw [encode_flat]
  have names : (namesList f).toFinset = vars (Obligation.reinforced (encode f)) := by
    unfold namesList
    rw [CNF.distinctVars_toFinset, ← vars_encode_no_taut _ (Separator.nativeAnchored_clean f clean),
      Separator.nativeAnchored_encoding f clean,Separator.anchored_vars,Obligation.reinforced_vars]
  rw [names]
  ext row
  constructor
  · intro here
    obtain ⟨v,hv,used⟩ := Finset.mem_biUnion.mp here
    rw [wire_set] at used
    split at used
    · simp at used
    · rename_i separate
      have va : v ≠ lo i := fun h => separate (Or.inl h)
      have vb : v ≠ hi i := fun h => separate (Or.inr h)
      exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,va,vb⟩,used⟩
  · intro here
    obtain ⟨v,hv,used⟩ := Finset.mem_biUnion.mp here
    obtain ⟨hv,va,vb⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_biUnion.mpr ⟨v,hv,?_⟩
    rw [wire_set,ite_eq_right (show ¬ (v = lo i ∨ v = hi i) from fun h => h.elim va vb)]
    exact used

theorem nativeSpare_encoding (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode (nativeSpare f) = sparePairs (encode f) := by
  unfold nativeSpare sparePairs
  rw [encode_append,encode_append,encode_append,Obligation.nativeReinforced_encode _ clean,
    extra_encoding f clean 0,extra_encoding f clean 1,extra_encoding f clean 2]
  have all : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [all]
  simp [Finset.biUnion_insert]

private abbrev encCl := encList (encPair encNat encBool)

private theorem wire_poly (i : Fin 3) : ComputableInPolyTime (wire i) encNat encCNF := by
  have single (s : Bool) : ComputableInPolyTime
      (fun v : Nat => ([(lo i,true),(hi i,true),(v,s)] : Clause Nat)) encNat encCl :=
    consMap (const (lo i,true)) (consMap (const (hi i,true))
      (consMap (id'.prod (const s)) (const ([] : Clause Nat))))
  unfold wire
  exact ite_decide (decide_or (decide_eq' id' (const (lo i))) (decide_eq' id' (const (hi i))))
    (const ([] : CNF Nat)) (consMap (single true) (consMap (single false) (const ([] : CNF Nat))))

private theorem nativeExtra_poly (i : Fin 3) :
    ComputableInPolyTime (fun f => nativeExtra f i) encCNF encCNF := by
  have names : ComputableInPolyTime namesList encCNF (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).comp Separator.nativeAnchored_poly
  have combine := (flatten encCl).comp ((ComputableInPolyTime.map (wire_poly i)).comp names)
  change ComputableInPolyTime _ _ (encList encCl)
  simpa only [Function.comp_def,nativeExtra,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using combine

theorem nativeSpare_poly : ComputableInPolyTime nativeSpare encCNF encCNF :=
  listAppend' Obligation.nativeReinforced_poly
    (listAppend' (nativeExtra_poly 0) (listAppend' (nativeExtra_poly 1) (nativeExtra_poly 2)))

def spareQuery (f : CNF Nat) : CNF Nat := nativeSpare (SupportBlindReduction.reduceThreeSAT f)

theorem spareQuery_poly : ComputableInPolyTime spareQuery encCNF encCNF :=
  nativeSpare_poly.comp SupportBlindReduction.reduceThreeSAT_poly

private theorem spareQuery_encode (f : CNF Nat) :
    encode (spareQuery f) = sparePairs (encode (SupportBlindReduction.reduceThreeSAT f)) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact nativeSpare_encoding _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)

theorem spareQuery_sat (f : CNF Nat) : (spareQuery f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,spareQuery_encode,sparePairs_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

theorem spareQuery_no_phase (cap : Nat) (small : cap < 15) (f : CNF Nat) :
    first cap (encode (spareQuery f)) = none := by
  rw [spareQuery_encode]
  exact sparePairs_fixed _ (encoded_source_width _ (SupportBlindReduction.reduceThreeSAT_shape f)) small

private theorem spareQuery_width (f : CNF Nat) : ∀ c ∈ spareQuery f, c.length ≤ 3 := by
  have extraWidth (g : CNF Nat) (i : Fin 3) : ∀ c ∈ nativeExtra g i, c.length ≤ 3 := by
    intro c needed
    obtain ⟨v,_,fromWire⟩ := List.mem_flatMap.mp needed
    unfold wire at fromWire
    split at fromWire
    · simp at fromWire
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fromWire
      rcases fromWire with rfl | rfl <;> exact le_rfl
  intro c present
  rcases List.mem_append.mp present with old | extra
  · exact (Obligation.query_fixed 8 (by decide) f).1.1.1 c old
  · rcases List.mem_append.mp extra with first | rest
    · exact extraWidth _ 0 c first
    · rcases List.mem_append.mp rest with middle | last
      · exact extraWidth _ 1 c middle
      · exact extraWidth _ 2 c last

private theorem spareQuery_no_repair (f : CNF Nat) :
    Obligation.findRepair (Obligation.cleanRows (spareQuery f))
      (Obligation.logCap (Obligation.cleanRows (spareQuery f))) = none := by
  let seed := encode (SupportBlindReduction.reduceThreeSAT f)
  let old := Obligation.cleanRows (Obligation.query f)
  let new := Obligation.cleanRows (spareQuery f)
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have oldKey : Obligation.keyOf old = Obligation.reinforced seed := by
    change Obligation.keyOf (Obligation.cleanRows (Obligation.query f)) = _
    rw [Obligation.key_cleanRows,Obligation.query,Obligation.nativeReinforced_encode]
    exact fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2
  have newKey : Obligation.keyOf new = sparePairs seed := by
    change Obligation.keyOf (Obligation.cleanRows (spareQuery f)) = _
    rw [Obligation.key_cleanRows,spareQuery_encode]
  have cap : Obligation.logCap old = Obligation.logCap new := by
    unfold Obligation.logCap
    rw [oldKey,newKey,same_names]
  change Obligation.findRepair new (Obligation.logCap new) = none
  cases found : Obligation.findRepair new (Obligation.logCap new) with
  | none => rfl
  | some plan =>
    obtain ⟨nonempty,consistent,safe,active,count⟩ := Obligation.findRepair_sound found
    rw [newKey] at safe active
    rw [same_names,← oldKey] at active
    have valid : Obligation.Safe (Obligation.keyOf old) plan := by
      rw [oldKey]; exact safe_reinforced safe
    obtain ⟨r,existsPlan⟩ := Obligation.findRepair_complete nonempty consistent valid active (cap.symm ▸ count)
    have fixed : Obligation.findRepair old (Obligation.logCap old) = none :=
      (Obligation.query_fixed 8 (by decide) f).2
    rw [fixed] at existsPlan
    exact (Option.some_ne_none r existsPlan.symm).elim

def SpareFixed (cap : Nat) (f : CNF Nat) : Prop :=
  Obligation.ReinforcedFixed cap f ∧ first cap (encode f) = none

theorem spareQuery_fixed (cap : Nat) (small : cap < 15) (f : CNF Nat) : SpareFixed cap (spareQuery f) := by
  refine ⟨⟨⟨⟨spareQuery_width f,?_,?_⟩,?_⟩,spareQuery_no_repair f⟩,spareQuery_no_phase cap small f⟩
  · rw [spareQuery_encode]
    exact sparePairs_eliminate_fixed _ (encoded_source_width _ (SupportBlindReduction.reduceThreeSAT_shape f))
  · rw [spareQuery_encode]
    exact sparePairs_no_matching _
  · rw [spareQuery_encode]
    exact fun _ _ one => sparePairs_cut_fixed _ (by omega) one

theorem spareFixed_npHard (cap : Nat) (small : cap < 15) :
    NPHard encCNF {f | SpareFixed cap f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨spareQuery,spareQuery_poly,fun f =>
    ⟨fun yes => ⟨spareQuery_fixed cap small f,(spareQuery_sat f).mpr yes⟩,
      fun mem => (spareQuery_sat f).mp mem.2⟩⟩

theorem P_eq_NP_if_spare_solver (cap : Nat) (small : cap < 15) (solver : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f, SpareFixed cap f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ spareQuery)
    (runtime.comp spareQuery_poly) (fun f => (correct (spareQuery f) (spareQuery_fixed cap small f)).trans
      (spareQuery_sat f)) enc

end CanonicalResidual.Phase.Spares

#print axioms CanonicalResidual.Phase.Spares.nativeSpare_encoding
#print axioms CanonicalResidual.Phase.Spares.nativeSpare_poly
#print axioms CanonicalResidual.Phase.Spares.spareFixed_npHard
#print axioms CanonicalResidual.Phase.Spares.P_eq_NP_if_spare_solver
