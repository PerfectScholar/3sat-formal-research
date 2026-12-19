import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredDenseObstruction
import SupportBlindNative
import ResidualPureSweepNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.Padding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Ends)
open DistinctSupports (support_triple)

set_option maxHeartbeats 1200000

def home (v : Nat) : Nat := v + 6

def row (x y z : Nat) (s : Bool) : Row := [(x,s),(y,true),(z,true)]

def pairs : List (Nat × Nat) :=
  (List.range 6).flatMap fun x => ((List.range 6).filter (· != x)).map fun y => (x,y)

def triples : List (Nat × Nat × Nat) :=
  pairs.flatMap fun p => ((List.range 6).filter fun z => (z != p.1) && (z != p.2)).map
    fun z => (p.1,p.2,z)

def hubRows : CNF Nat :=
  triples.flatMap fun p => [row p.1 p.2.1 p.2.2 true,row p.1 p.2.1 p.2.2 false]

def bridges (v : Nat) : CNF Nat :=
  pairs.flatMap fun p => [row (home v) p.1 p.2 true,row (home v) p.1 p.2 false]

def attachments (f : CNF Nat) : CNF Nat := hubRows ++ f.distinctVars.flatMap bridges

def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ attachments f

set_option maxRecDepth 4096 in
theorem pad_count (f : CNF Nat) : (pad f).length = f.length + 240 + 60 * f.numVars := by
  have count (vs : List Nat) : (vs.flatMap bridges).length = 60 * vs.length := by
    induction vs with
    | nil => rfl
    | cons v tail ih =>
      have block : (bridges v).length = 60 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,block,ih,Nat.mul_succ]
      omega
  have hub : hubRows.length = 240 := rfl
  have sourceLen : (f.relabel home).length = f.length := List.length_map _
  rw [pad,List.length_append,sourceLen,attachments,List.length_append,hub,count,CNF.length_distinctVars]
  omega

theorem pair_iff {x y : Nat} : (x,y) ∈ pairs ↔ x < 6 ∧ y < 6 ∧ y ≠ x := by
  constructor
  · intro listed
    obtain ⟨a,ha,other⟩ := List.mem_flatMap.mp listed
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp other
    cases eq
    simpa using And.intro ha hb
  · rintro ⟨hx,hy,hne⟩
    exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,
      List.mem_map.mpr ⟨y,by simp [hy,hne],rfl⟩⟩

theorem triple_iff {x y z : Nat} :
    (x,y,z) ∈ triples ↔ (x,y) ∈ pairs ∧ z < 6 ∧ z ≠ x ∧ z ≠ y := by
  constructor
  · intro listed
    obtain ⟨⟨a,b⟩,h,other⟩ := List.mem_flatMap.mp listed
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp other
    cases eq
    simpa using And.intro h hc
  · rintro ⟨h,hz,hx,hy⟩
    exact List.mem_flatMap.mpr ⟨(x,y),h,List.mem_map.mpr ⟨z,by simp [hz,hx,hy],rfl⟩⟩

theorem hub_row {x y z : Nat} (listed : (x,y,z) ∈ triples) (s : Bool) :
    row x y z s ∈ hubRows := by
  apply List.mem_flatMap.mpr
  exact ⟨(x,y,z),listed,by cases s <;> simp⟩

theorem bridge_row {v x y : Nat} (listed : (x,y) ∈ pairs) (s : Bool) :
    row (home v) x y s ∈ bridges v := by
  apply List.mem_flatMap.mpr
  exact ⟨(x,y),listed,by cases s <;> simp⟩

private theorem row_ternary {x y z : Nat} (yx : y ≠ x) (zx : z ≠ x) (zy : z ≠ y) (s : Bool) :
    (row x y z s).length = 3 ∧ (DistinctSupports.support (row x y z s)).card = 3 := by
  constructor
  · rfl
  · have xy := Ne.symm yx
    have xz := Ne.symm zx
    have yz := Ne.symm zy
    simp [row,support_triple,Finset.card_insert_of_notMem,xy,xz,yz]

theorem home_injective : Function.Injective home := by
  intro x y same
  unfold home at same
  omega

theorem source_lit {f : CNF Nat} {r : Row} (hr : r ∈ f.relabel home) {l : Lit} (hl : l ∈ r) :
    ∃ v ∈ f.distinctVars,l.1 = home v := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  exact ⟨j.1,active hc hj,rfl⟩

theorem attachment_row {f : CNF Nat} {r : Row} (hr : r ∈ attachments f) :
    ∃ x y z s,r = row x y z s ∧ y < 6 ∧ z < 6 ∧ y ≠ x ∧ z ≠ x ∧ z ≠ y ∧
      (x < 6 ∨ ∃ v ∈ f.distinctVars,x = home v) := by
  rcases List.mem_append.mp hr with hs | hs
  · obtain ⟨⟨x,y,z⟩,used,which⟩ := List.mem_flatMap.mp hs
    obtain ⟨p,hz,zx,zy⟩ := triple_iff.mp used
    obtain ⟨hx,hy,yx⟩ := pair_iff.mp p
    rcases List.mem_cons.mp which with eq | last
    · exact ⟨x,y,z,true,eq,hy,hz,yx,zx,zy,.inl hx⟩
    · exact ⟨x,y,z,false,List.mem_singleton.mp last,hy,hz,yx,zx,zy,.inl hx⟩
  · obtain ⟨v,hv,block⟩ := List.mem_flatMap.mp hs
    obtain ⟨⟨y,z⟩,used,which⟩ := List.mem_flatMap.mp block
    obtain ⟨hy,hz,zy⟩ := pair_iff.mp used
    have yx : y ≠ home v := by unfold home; omega
    have zx : z ≠ home v := by unfold home; omega
    rcases List.mem_cons.mp which with eq | last
    · exact ⟨home v,y,z,true,eq,hy,hz,yx,zx,zy,.inr ⟨v,hv,rfl⟩⟩
    · exact ⟨home v,y,z,false,List.mem_singleton.mp last,hy,hz,yx,zx,zy,.inr ⟨v,hv,rfl⟩⟩

theorem pad_shape {f : CNF Nat} (shape : Ternary f) : Ternary (pad f) := by
  intro r hr
  rcases List.mem_append.mp hr with core | other
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp core
    obtain ⟨len,card⟩ := shape c hc
    refine ⟨by simpa [Clause.relabel] using len,?_⟩
    rw [SupportBlindReduction.support_relabel,Finset.card_image_of_injective _ home_injective,card]
  · obtain ⟨x,y,z,s,rfl,_,_,yx,zx,zy,_⟩ := attachment_row other
    exact row_ternary yx zx zy s

theorem names_cases {f : CNF Nat} {v : Nat} (hv : v ∈ (pad f).distinctVars) :
    v < 6 ∨ ∃ u ∈ f.distinctVars,v = home u := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  rcases List.mem_append.mp hr with core | other
  · exact .inr (source_lit core hl)
  · obtain ⟨x,y,z,s,rfl,hy,hz,_,_,_,which⟩ := attachment_row other
    simp only [row,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
    rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact which
    · exact .inl hy
    · exact .inl hz

private theorem fresh (blocked : List Nat) (cap : blocked.length < 6) :
    ∃ x,x < 6 ∧ x ∉ blocked := by
  by_contra! h
  have sub : Finset.range 6 ⊆ blocked.toFinset :=
    fun x hx => List.mem_toFinset.mpr (h x (Finset.mem_range.mp hx))
  have lower := (Finset.card_le_card sub).trans (List.toFinset_card_le blocked)
  simp only [Finset.card_range] at lower
  omega

private theorem hub_used {f : CNF Nat} {x y z : Nat} (listed : (x,y,z) ∈ triples) (s : Bool) :
    row x y z s ∈ pad f :=
  List.mem_append_right _ (List.mem_append_left _ (hub_row listed s))

private theorem bridge_used {f : CNF Nat} {v x y : Nat} (hv : v ∈ f.distinctVars)
    (listed : (x,y) ∈ pairs) (s : Bool) : row (home v) x y s ∈ pad f :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,bridge_row listed s⟩))

theorem pad_robust (f : CNF Nat) (e : Ends) :
    ∃ h,Away e h ∧ Spans (pad f) e h ∧ Misses (pad f) e := by
  obtain ⟨h,h6,off⟩ := fresh [e.1,e.2] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at off
  refine ⟨h,off,?_,?_⟩
  · intro v live vOff apart
    rcases names_cases live with v6 | ⟨u,hu,rfl⟩
    · obtain ⟨z,z6,zOff⟩ := fresh [e.1,e.2,h,v] (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at zOff
      have triple := triple_iff.mpr ⟨pair_iff.mpr ⟨h6,v6,apart⟩,z6,zOff.2.2.1,zOff.2.2.2⟩
      refine ⟨_,hub_used triple true,(h,true),by simp [row],(v,true),by simp [row],rfl,rfl,?_⟩
      intro t ht
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact off
      · exact vOff
      · exact ⟨zOff.1,zOff.2.1⟩
    · obtain ⟨z,z6,zOff⟩ := fresh [e.1,e.2,h] (by simp)
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at zOff
      refine ⟨_,bridge_used hu (pair_iff.mpr ⟨h6,z6,zOff.2.2⟩) true,
        (h,true),by simp [row],(home u,true),by simp [row],rfl,rfl,?_⟩
      intro t ht
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact vOff
      · exact off
      · exact ⟨zOff.1,zOff.2.1⟩
  · intro p
    obtain ⟨x,x6,offX⟩ := fresh [e.1,e.2,p] (by simp)
    obtain ⟨y,y6,offY⟩ := fresh [e.1,e.2,p,x] (by simp)
    obtain ⟨z,z6,offZ⟩ := fresh [e.1,e.2,p,x,y] (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at offX offY offZ
    have triple := triple_iff.mpr ⟨pair_iff.mpr ⟨x6,y6,offY.2.2.2⟩,z6,offZ.2.2.2.1,offZ.2.2.2.2⟩
    refine ⟨row x y z true,hub_used triple true,?_,?_⟩
    · simpa only [row,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] using
        And.intro (Ne.symm offX.2.2) (And.intro (Ne.symm offY.2.2.1) (Ne.symm offZ.2.2.1))
    · intro t ht
      simp only [row,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨offX.1,offX.2.1⟩
      · exact ⟨offY.1,offY.2.1⟩
      · exact ⟨offZ.1,offZ.2.1⟩

theorem both_signs (f : CNF Nat) : PureSweep.BothSigns (pad f) := by
  intro v live s
  rcases names_cases (CNF.mem_distinctVars.mpr live) with small | ⟨u,hu,rfl⟩
  · obtain ⟨x,x6,hx⟩ := fresh [v] (by simp)
    obtain ⟨y,y6,hy⟩ := fresh [v,x] (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hx hy
    have triple := triple_iff.mpr ⟨pair_iff.mpr ⟨small,x6,hx⟩,y6,hy.1,hy.2⟩
    exact ⟨_,hub_used triple s,by simp [row]⟩
  · exact ⟨_,bridge_used hu (pair_iff.mpr (by decide : 0 < 6 ∧ 1 < 6 ∧ 1 ≠ 0)) s,by simp [row]⟩

theorem pure_stable (f : CNF Nat) : PureSweep.prepare (pad f) = pad f :=
  PureSweep.prepare_of_both (both_signs f)

def lift (a : Nat → Bool) (v : Nat) : Bool := if v < 6 then true else a (v - 6)

theorem attachment_paid {f : CNF Nat} {r : Row} (hr : r ∈ attachments f) :
    ∃ l ∈ r,l.1 < 6 ∧ l.2 = true := by
  obtain ⟨_,y,_,_,rfl,hy,_⟩ := attachment_row hr
  exact ⟨(y,true),by simp [row],hy,rfl⟩

theorem extension_exact (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool,(∀ v,b (home v) = a v) ∧ (pad f).eval b = true := by
  constructor
  · intro src
    have agrees : lift a ∘ home = a := funext fun v => by simp [lift,home]
    have padded : (attachments f).eval (lift a) = true := (CNF.eval_eq_true_iff ..).mpr (by
      intro r hr
      obtain ⟨l,hl,small,sign⟩ := attachment_paid hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [lift,small,sign]⟩)
    refine ⟨lift a,congrFun agrees,?_⟩
    simp [pad,CNF.eval_append,CNF.eval_relabel,agrees,src,padded]
  · rintro ⟨b,agrees,holds⟩
    have src : (f.relabel home).eval b = true := by
      rw [pad,CNF.eval_append,Bool.and_eq_true] at holds
      exact holds.1
    rw [CNF.eval_relabel,show b ∘ home = a from funext agrees] at src
    exact src

theorem sat_exact (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b ∘ home,(extension_exact f (b ∘ home)).mpr ⟨b,fun _ => rfl,h⟩⟩
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (extension_exact f a).mp h
    exact ⟨b,yes⟩

theorem pad_select_none {f : CNF Nat} (shape : Ternary f) : select (pad f) = none :=
  select_none (pad_shape shape) (pad_robust f)

theorem pad_run_fixed {f : CNF Nat} (shape : Ternary f) : run (pad f) = pad f := by
  have fixed : Regions.step (pad f) = pad f := by simp [Regions.step,pad_select_none shape]
  exact Function.iterate_fixed fixed _

theorem pad_binary_none {f : CNF Nat} (shape : Ternary f) :
    TwoTerminal.finishBinary (run (pad f)) = none := by
  rw [pad_run_fixed shape]
  have sample : row 0 1 2 true ∈ pad f := hub_used (triple_iff.mpr
    ⟨pair_iff.mpr (by decide : 0 < 6 ∧ 1 < 6 ∧ 1 ≠ 0),by decide⟩) true
  have bad : narrow (pad f) ≠ true := fun h => by
    have bound := (narrow_iff _).mp h _ sample
    exact (by decide : ¬ 3 ≤ 2) bound
  unfold TwoTerminal.finishBinary
  change (if narrow (pad f) then _ else _) = _
  simp [bad]

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow

private theorem home_poly : ComputableInPolyTime home encNat encNat := binary_add' id' (const 6)

private theorem bridges_poly : ComputableInPolyTime bridges encNat C := by
  have blocks : ComputableInPolyTime (fun v : Nat => pairs.map fun (x,y) =>
      [row (home v) x y true,row (home v) x y false]) encNat (encList C) := by
    apply mapConst
    rintro ⟨x,y⟩ _
    have tail : ComputableInPolyTime (fun _ : Nat => [(x,true),(y,true)]) encNat R := const _
    have signed (s : Bool) : ComputableInPolyTime (fun v => row (home v) x y s) encNat R :=
      cons' (home_poly.prod (const (encOut := encBool) s)) tail
    exact cons' (signed true) (cons' (signed false) (const []))
  exact ((flatten R).comp blocks).of_enc_eq (fun _ => by
    simp only [bridges,Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl)

theorem pad_poly : ComputableInPolyTime pad C C := by
  have core := CNF.computableInPolyTime_relabel (encV := encNat) home_poly
  have extra := flatMapWithInput
    (f := fun (_ : CNF Nat) v => bridges v) (CNF.computableInPolyTime_distinctVars encNat)
    (bridges_poly.comp (snd C encNat))
  exact listAppend' core (listAppend' (const hubRows) extra)

def image (f : CNF Nat) : CNF Nat := pad (SupportBlindReduction.reduceThreeSAT f)

theorem image_exact (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ ThreeSAT :=
  (sat_exact _).trans ((and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f)).symm.trans
    (SupportBlindReduction.reduceThreeSAT_correct f).symm)

theorem image_poly : ComputableInPolyTime image C C :=
  pad_poly.comp SupportBlindReduction.reduceThreeSAT_poly

def Stalled (f : CNF Nat) : Prop :=
  Ternary f ∧ PureSweep.prepare f = f ∧ select f = none ∧ TwoTerminal.finishBinary (run f) = none

theorem image_stalled (f : CNF Nat) : Stalled (image f) := by
  have shape := (SupportBlindReduction.reduceThreeSAT_shape f).1
  exact ⟨pad_shape shape,pure_stable _,pad_select_none shape,pad_binary_none shape⟩

def StalledSAT : Set (CNF Nat) := {f | Stalled f ∧ f.Satisfiable}

theorem stalled_npHard : NPHard C StalledSAT := ThreeSAT_npHard.trans
  ⟨image,image_poly,fun f => ⟨fun h => ⟨image_stalled f,(image_exact f).mpr h⟩,fun h => (image_exact f).mp h.2⟩⟩

abbrev StalledInput := {f : CNF Nat // Stalled f}
def encStalled : StalledInput ↪ List Bool := (Function.Embedding.subtype Stalled).trans C

theorem P_eq_NP_of_stalled_solver (solver : StalledInput → Bool)
    (time : ComputableInPolyTime solver encStalled encBool)
    (correct : ∀ f, solver f = true ↔ f.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let pack (f : CNF Nat) : StalledInput := ⟨image f,image_stalled f⟩
  have machine : ComputableInPolyTime pack C encStalled := image_poly.of_enc_eq (fun _ => rfl)
  exact PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ pack) (time.comp machine)
    (fun f => (correct (pack f)).trans (image_exact f)) enc

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.Padding

