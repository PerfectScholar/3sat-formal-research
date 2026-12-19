import ResidualSplitShape
import ResidualSpareNative
import ResidualTwinFixedNative

/-! Transfer arbitrary native 3-SAT into the joint fixed points. -/
namespace CanonicalResidual.SplitSigns

open Cslib Cslib.Complexity Cslib.Logic.PL Finset GridBarrier Phase Turing.MultiTapeTM
open ComputableInPolyTime

private def signList : List Bool := [false,true]
private def pairList : List (Fin 3) := [0,1,2]
private def endpointList : List Nat := [0,2,3,4,7,8,9,11,12,13,16,17]

private def wire (s : Bool) (i : Fin 3) (v : Nat) : CNF Nat :=
  if v = lo s i ∨ v = hi s i then [] else [[(lo s i,true),(hi s i,true),(v,s)]]

private def nativeLinksFor (s : Bool) (i : Fin 3) (f : CNF Nat) : CNF Nat :=
  (Separator.nativeBase f).distinctVars.flatMap (wire s i)

private def nativeLinks (f : CNF Nat) : CNF Nat :=
  signList.flatMap fun s => pairList.flatMap fun i => nativeLinksFor s i f

private def nativeGuards (f : CNF Nat) : CNF Nat :=
  endpointList.flatMap fun a => (Obligation.rootList f).map (Obligation.guardRow a)

def nativeSplit (f : CNF Nat) : CNF Nat :=
  Separator.nativeBase f ++ (nativeLinks f ++ nativeGuards f)

private theorem wire_set (s : Bool) (i : Fin 3) (v : Nat) :
    encode (wire s i v) =
      if v = lo s i ∨ v = hi s i then ∅ else {busRow (lo s i) (hi s i) v s} := by
  by_cases seen : v = lo s i ∨ v = hi s i
  · simp [wire,seen,encode]
  · have clean := Spares.wire_taut_free (fun h => seen (Or.inl h)) (fun h => seen (Or.inr h)) s
    simp only [busRow] at clean
    simp [wire,seen,encode,busRow,clean]

private theorem linksFor_encode (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset)
    (s : Bool) (i : Fin 3) : encode (nativeLinksFor s i f) = linksFor (encode f) s i := by
  unfold nativeLinksFor linksFor
  rw [Spares.encode_flat,CNF.distinctVars_toFinset,← vars_encode_no_taut _ (Separator.base_clean f clean),
    Separator.nativeBase_encoding f clean]
  ext row
  constructor
  · intro known
    obtain ⟨v,hv,one⟩ := Finset.mem_biUnion.mp known
    rw [wire_set] at one
    split at one
    · simp at one
    · rename_i separate
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr
        ⟨hv,fun h => separate (Or.inl h),fun h => separate (Or.inr h)⟩,Finset.mem_singleton.mp one |>.symm⟩
  · intro known
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp known
    obtain ⟨used,va,vb⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_biUnion.mpr ⟨v,used,by rw [wire_set,ite_eq_right (fun h => h.elim va vb)]; simp⟩

theorem nativeSplit_encode (f : CNF Nat) (clean : ∀ c ∈ f, ¬ Tautological c.toFinset) :
    encode (nativeSplit f) = split (encode f) := by
  unfold nativeSplit split
  rw [encode_append,encode_append,Separator.nativeBase_encoding f clean]
  have signs : signList.toFinset = (Finset.univ : Finset Bool) := by decide
  have pairs : pairList.toFinset = (Finset.univ : Finset (Fin 3)) := by decide
  have ends : endpointList.toFinset = endpoints := by decide
  have addedLinks : encode (nativeLinks f) = links (encode f) := by
    unfold nativeLinks links
    simp only [Spares.encode_flat,linksFor_encode f clean,signs,pairs]
  have addedGuards : encode (nativeGuards f) = guards (encode f) := by
    unfold nativeGuards guards
    rw [Spares.encode_flat,ends]
    refine Finset.biUnion_congr rfl ?_
    intro a used
    exact Obligation.guard_encoding f clean a (end_small a used)
  rw [addedLinks,addedGuards]

private abbrev encCl := encList (encPair encNat encBool)

private theorem wire_poly (s : Bool) (i : Fin 3) : ComputableInPolyTime (wire s i) encNat encCNF := by
  have one : ComputableInPolyTime
      (fun v : Nat => ([(lo s i,true),(hi s i,true),(v,s)] : Clause Nat)) encNat encCl :=
    consMap (const (lo s i,true)) (consMap (const (hi s i,true))
      (consMap (id'.prod (const s)) (const ([] : Clause Nat))))
  exact ite_decide (decide_or (decide_eq' id' (const (lo s i))) (decide_eq' id' (const (hi s i))))
    (const ([] : CNF Nat)) (consMap one (const ([] : CNF Nat)))

private theorem linksFor_poly (s : Bool) (i : Fin 3) :
    ComputableInPolyTime (nativeLinksFor s i) encCNF encCNF := by
  have names := (CNF.computableInPolyTime_distinctVars encNat).comp Separator.nativeBase_poly
  have combine := (flatten encCl).comp ((ComputableInPolyTime.map (wire_poly s i)).comp names)
  change ComputableInPolyTime (fun f => (Separator.nativeBase f).distinctVars.flatMap (wire s i))
    encCNF (encList encCl)
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using combine

private theorem combine_poly {A : Type} (indices : List A) (part : A → CNF Nat → CNF Nat)
    (each : ∀ a ∈ indices, ComputableInPolyTime (part a) encCNF encCNF) :
    ComputableInPolyTime (fun f => indices.flatMap (fun a => part a f)) encCNF encCNF := by
  induction indices with
  | nil => exact const ([] : CNF Nat)
  | cons a tail ih =>
    exact listAppend' (each a (List.mem_cons_self))
      (ih (fun i hi => each i (List.mem_cons_of_mem _ hi)))

theorem nativeSplit_poly : ComputableInPolyTime nativeSplit encCNF encCNF := by
  have linked : ComputableInPolyTime nativeLinks encCNF encCNF :=
    combine_poly signList (fun s f => pairList.flatMap (fun i => nativeLinksFor s i f))
      (fun s _ => combine_poly pairList (fun i => nativeLinksFor s i) (fun i _ => linksFor_poly s i))
  have guarded : ComputableInPolyTime nativeGuards encCNF encCNF :=
    combine_poly endpointList (fun a f => (Obligation.rootList f).map (Obligation.guardRow a))
      (fun a _ => (ComputableInPolyTime.map (Obligation.guardRow_poly a)).comp Obligation.rootList_poly)
  exact listAppend' Separator.nativeBase_poly (listAppend' linked guarded)

private theorem nativeSplit_width (f : CNF Nat) (width : ∀ c ∈ f, c.length = 3) :
    ∀ c ∈ nativeSplit f, c.length ≤ 3 := by
  intro c found
  rcases List.mem_append.mp found with base | extra
  · exact (Separator.base_width f width c base).le
  rcases List.mem_append.mp extra with link | guard
  · obtain ⟨s,_,stage⟩ := List.mem_flatMap.mp link
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp stage
    obtain ⟨v,_,rows⟩ := List.mem_flatMap.mp here
    unfold wire at rows
    split at rows
    · simp at rows
    · obtain rfl := List.mem_singleton.mp rows
      exact le_rfl
  · obtain ⟨a,_,rows⟩ := List.mem_flatMap.mp guard
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp rows
    exact le_rfl

def query (f : CNF Nat) : CNF Nat := nativeSplit (SupportBlindReduction.reduceThreeSAT f)

theorem query_clean (f : CNF Nat) : ∀ c ∈ query f, ¬ Tautological c.toFinset := by
  let g := SupportBlindReduction.reduceThreeSAT f
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have clean : ∀ c ∈ g, ¬ Tautological c.toFinset := fun c hc =>
    (source_row (shape.1 c hc).1 (shape.1 c hc).2).2
  intro c found
  change c ∈ Separator.nativeBase g ++ (nativeLinks g ++ nativeGuards g) at found
  rcases List.mem_append.mp found with base | extra
  · exact Separator.base_clean g clean c base
  rcases List.mem_append.mp extra with links | guards
  · obtain ⟨s,_,stage⟩ := List.mem_flatMap.mp links
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp stage
    obtain ⟨v,_,rows⟩ := List.mem_flatMap.mp here
    unfold wire at rows
    split at rows
    · simp at rows
    · rename_i away
      obtain rfl := List.mem_singleton.mp rows
      simpa [busRow] using Spares.wire_taut_free (fun h => away (Or.inl h)) (fun h => away (Or.inr h)) s
  · obtain ⟨a,aKnown,rows⟩ := List.mem_flatMap.mp guards
    obtain ⟨r,rKnown,rfl⟩ := List.mem_map.mp rows
    have ends : endpointList.toFinset = endpoints := by decide
    have named : a ∈ endpoints := ends ▸ List.mem_toFinset.mpr aKnown
    have root : r ∈ Obligation.sourceRoots (encode g) := Obligation.rootList_set g clean ▸ List.mem_toFinset.mpr rKnown
    simpa [Obligation.guardRow,Obligation.guard] using
      Obligation.guard_clean (end_small a named) (Obligation.sourceRoots_ge root)

theorem query_poly : ComputableInPolyTime query encCNF encCNF :=
  nativeSplit_poly.comp SupportBlindReduction.reduceThreeSAT_poly

theorem query_encode (f : CNF Nat) :
    encode (query f) = split (encode (SupportBlindReduction.reduceThreeSAT f)) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  exact nativeSplit_encode _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)

theorem query_sat (f : CNF Nat) : (query f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [← sat_encode,query_encode,split_sat,sat_encode,SupportBlindReduction.reduceThreeSAT_correct]
  exact ⟨fun yes => ⟨SupportBlindReduction.reduceThreeSAT_shape f,yes⟩,And.right⟩

def JointSplitFixed (cap : Nat) (f : CNF Nat) : Prop :=
  Obligation.ReinforcedFixed cap f ∧ first cap (encode f) = none ∧
    Paired.edges (encode f) = ∅ ∧ Twin.fold (encode f) = encode f

theorem query_fixed (cap : Nat) (small : cap < 15) (f : CNF Nat) :
    JointSplitFixed cap (query f) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have w := encoded_source_width _ shape
  have unique := Paired.distinct_unique shape
  have enough := (Obligation.normalized_six f).trans
    (Obligation.sourceRoots_count (encode (SupportBlindReduction.reduceThreeSAT f)))
  refine ⟨⟨⟨⟨nativeSplit_width _ (fun c hc => (shape.1 c hc).1),?_,?_⟩,?_⟩,?_⟩,?_,?_,?_⟩
  · rw [query_encode]; exact eliminate_fixed _ w
  · rw [query_encode]; exact no_matching _
  · rw [query_encode]; exact fun _ _ one => cut_fixed _ (by omega) one
  · exact log_fixed _ _ ((Obligation.key_cleanRows _).trans (query_encode f)) enough
  · rw [query_encode]; exact phase_fixed _ w small
  · rw [query_encode]; exact pair_fixed _ w unique
  · rw [query_encode]; exact fold_fixed _ w unique

theorem jointSplitFixed_npHard (cap : Nat) (small : cap < 15) :
    NPHard encCNF {f | JointSplitFixed cap f ∧ f.Satisfiable} :=
  ThreeSAT_npHard.trans ⟨query,query_poly,fun f =>
    ⟨fun yes => ⟨query_fixed cap small f,(query_sat f).mpr yes⟩,
      fun mem => (query_sat f).mp mem.2⟩⟩

theorem P_eq_NP_if_jointSplit_solver (cap : Nat) (small : cap < 15) (solver : CNF Nat → Bool)
    (runtime : ComputableInPolyTime solver encCNF encBool)
    (correct : ∀ f, JointSplitFixed cap f → (solver f = true ↔ f.Satisfiable))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ query)
    (runtime.comp query_poly) (fun f => (correct (query f) (query_fixed cap small f)).trans
      (query_sat f)) enc

end CanonicalResidual.SplitSigns

#print axioms CanonicalResidual.SplitSigns.nativeSplit_poly
#print axioms CanonicalResidual.SplitSigns.jointSplitFixed_npHard
