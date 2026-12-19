import ResidualColourPaletteBoundaryBinaryRelaxation
import ResidualBinaryTorsoCenterSaturationNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.RailQuotient

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open Finset
open PalettePaths (AdjacencyImage)
open SAT (paletteVertex literalVertex)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)
open CanonicalResidual.BinaryTorsoPath.TwoCut (Pins Query candidates mem_candidates candidates_poly)
open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector (assign output output_width flatMap_output_eval)
open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation
  (merge merge_names merge_exact merge_width merge_decreases merge_bits merge_poly)
open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.BinaryGuard
  (Prepared prepare excludesEqual excludes_equal_iff excludes_equal_sound prepare_poly excludes_equal_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso
  (binaryPart binary_width)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryTorsoPath.TwoCut.Guards (screen screen_exact)
open ClosedComponentSqueeze (assignments assignments_of_fits)
open SameScopeTrim (value)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def certified (d : Prepared) (p : Pins) : Bool := decide (p.1 < p.2) && excludesEqual d.2 p

def pick (f : CNF Nat) : Option Pins := (candidates f).find? (certified (prepare f))

theorem certified_iff (f : CNF Nat) (p : Pins) :
    certified (prepare f) p = true ↔ p.1 < p.2 ∧ ∀ a,(binaryPart f).eval a = true → a p.1 ≠ a p.2 := by
  simp [certified,prepare,excludes_equal_iff,Bool.and_eq_true]

private theorem picked {f : CNF Nat} {p : Pins} (h : pick f = some p) :
    p.1 ∈ f.vars ∧ p.2 ∈ f.vars ∧ p.1 < p.2 ∧ ∀ a,f.eval a = true → a p.1 ≠ a p.2 := by
  have searched : (candidates f).find? (certified (prepare f)) = some p := h
  obtain ⟨x,y⟩ := mem_candidates.mp (List.mem_of_find?_eq_some searched)
  have found : certified (prepare f) p = true := List.find?_some (p := certified (prepare f)) searched
  obtain ⟨order,binary⟩ := Bool.and_eq_true_iff.mp found
  exact ⟨CNF.mem_distinctVars.mp x,CNF.mem_distinctVars.mp y,of_decide_eq_true order,excludes_equal_sound binary⟩

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (fun p => merge (f,p))

private theorem step_vars (f : CNF Nat) : (step f).vars ⊆ f.vars := by
  cases h : pick f with
  | none => simp [step,h]
  | some p =>
    obtain ⟨live,_,order,_⟩ := picked h
    rw [step,h,Option.elim_some]
    exact fun _ seen => (merge_names (f,p) live (Nat.ne_of_lt order) seen).1

theorem step_exact (f : CNF Nat) (a : Nat → Bool) :
    (step f).eval a = true ↔ GuardedCoreProjection.Projects f (step f).vars a := by
  cases h : pick f with
  | none =>
    rw [step,h,Option.elim_none]
    exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,
      fun ⟨b,yes,same⟩ => (CNF.eval_congr same).symm.trans yes⟩
  | some p =>
    obtain ⟨live,_,order,forces⟩ := picked h
    simpa only [step,h,Option.elim_some,GuardedCoreProjection.Projects,GuardedCoreProjection.Agree,and_comm]
      using merge_exact (f,p) live (Nat.ne_of_lt order) forces a

private theorem step_width {f : CNF Nat} {k : Nat} (width : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ step f,r.length ≤ k := by
  cases h : pick f with
  | none => simpa [step,h] using width
  | some p => simpa [step,h] using merge_width (f,p) width

theorem step_binary_pull (f : CNF Nat) (a : Nat → Bool) (model : (binaryPart (step f)).eval a = true) :
    GuardedCoreProjection.Projects (binaryPart f) (step f).vars a := by
  cases h : pick f with
  | none => exact ⟨a,by simpa [step,h] using model,fun _ _ => rfl⟩
  | some p =>
    obtain ⟨live,_,order,_⟩ := picked h
    have keep : merge (binaryPart f,p) ⊆ binaryPart (step f) := by
      intro row hr
      obtain ⟨c,hc,emit⟩ := List.mem_flatMap.mp hr
      have len := (output_width _ _ emit).trans (binary_width f c hc)
      exact List.mem_filter.mpr ⟨by
        rw [step,h,Option.elim_some]
        exact List.mem_flatMap.mpr ⟨c,(List.mem_filter.mp hc).1,emit⟩,
        decide_eq_true len⟩
    have satisfied : (merge (binaryPart f,p)).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (keep hr))
    have before := flatMap_output_eval (binaryPart f,p) p.1 (Nat.ne_of_lt order) a
    refine ⟨assign p (a p.1) a,before.symm.trans satisfied,?_⟩
    intro v hv
    have after : v ∈ (merge (f,p)).vars := by simpa [step,h] using hv
    have keepName := (merge_names (f,p) live (Nat.ne_of_lt order) after).2
    by_cases r : v = p.1 <;> simp [assign,r,keepName]

def run (f : CNF Nat) : CNF Nat := step^[f.distinctVars.length] f

private theorem iterate_vars (f : CNF Nat) (n : Nat) : (step^[n] f).vars ⊆ f.vars := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => ih (step_vars _ h)

theorem run_vars (f : CNF Nat) : (run f).vars ⊆ f.vars := iterate_vars f _

theorem run_width {f : CNF Nat} {k : Nat} (width : ∀ r ∈ f,r.length ≤ k) :
    ∀ r ∈ run f,r.length ≤ k := by
  unfold run
  generalize f.distinctVars.length = n
  induction n with
  | zero => exact width
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_width ih

theorem run_exact (f : CNF Nat) (a : Nat → Bool) :
    (run f).eval a = true ↔ GuardedCoreProjection.Projects f (run f).vars a := by
  unfold run
  generalize f.distinctVars.length = n
  induction n generalizing a with
  | zero => exact ⟨fun yes => ⟨a,yes,fun _ _ => rfl⟩,
      fun ⟨b,yes,same⟩ => (CNF.eval_congr same).symm.trans yes⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro yes
      obtain ⟨b,hb,agree⟩ := (step_exact _ a).mp yes
      obtain ⟨c,hc,old⟩ := (ih b).mp hb
      exact ⟨c,hc,fun x hx => (old x (step_vars _ hx)).trans (agree x hx)⟩
    · rintro ⟨b,hb,agrees⟩
      exact (step_exact _ a).mpr ⟨b,(ih b).mpr ⟨b,hb,fun _ _ => rfl⟩,agrees⟩

theorem run_sat (f : CNF Nat) : (run f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,ha⟩ => let ⟨b,hb,_⟩ := (run_exact f a).mp ha; ⟨b,hb⟩,
    fun ⟨a,ha⟩ => ⟨a,(run_exact f a).mpr ⟨a,ha,fun _ _ => rfl⟩⟩⟩

theorem run_binary_pull (f : CNF Nat) (a : Nat → Bool) (model : (binaryPart (run f)).eval a = true) :
    GuardedCoreProjection.Projects (binaryPart f) (run f).vars a := by
  unfold run at model ⊢
  generalize f.distinctVars.length = n at model ⊢
  induction n generalizing a with
  | zero => exact ⟨a,model,fun _ _ => rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at model ⊢
    obtain ⟨b,hb,ab⟩ := step_binary_pull _ a model
    obtain ⟨c,hc,bc⟩ := ih b hb
    exact ⟨c,hc,fun x hx => (bc x (step_vars _ hx)).trans (ab x hx)⟩

theorem run_fixed (f : CNF Nat) : pick (run f) = none := by
  have bound (n : Nat) (g : CNF Nat) (budget : g.numVars ≤ n) : pick (step^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      cases h : pick g with
      | none => exact h
      | some p =>
        obtain ⟨a,b,order,_⟩ := picked h
        have less : (merge (g,p)).numVars < g.numVars := merge_decreases (g,p) a b (Nat.ne_of_lt order)
        exact (by omega : False).elim
    | succ k ih =>
      cases h : pick g with
      | none =>
        have same : step g = g := by simp [step,h]
        simpa only [Function.iterate_fixed same] using h
      | some p =>
        obtain ⟨a,b,order,_⟩ := picked h
        have less : (merge (g,p)).numVars < g.numVars := merge_decreases (g,p) a b (Nat.ne_of_lt order)
        rw [Function.iterate_succ_apply,step,h,Option.elim_some]
        exact ih (merge (g,p)) (by omega)
  exact bound _ f (by rw [CNF.length_distinctVars])

theorem at_most_one_kept {f : CNF Nat} {x y : Nat} (distinct : x ≠ y)
    (cert : ∀ a,(binaryPart f).eval a = true → a x ≠ a y) :
    ¬ (x ∈ (run f).vars ∧ y ∈ (run f).vars) := by
  rintro ⟨hx,hy⟩
  have oppose (a : Nat → Bool) (model : (binaryPart (run f)).eval a = true) : a x ≠ a y := by
    obtain ⟨b,yes,agree⟩ := run_binary_pull f a model
    rw [← agree x hx,← agree y hy]
    exact cert b yes
  have contradiction_of_order (p : Pins) (seen : p ∈ candidates (run f))
      (order : p.1 < p.2) (exactness : ∀ a,(binaryPart (run f)).eval a = true → a p.1 ≠ a p.2) : False := by
    have none := List.find?_eq_none.mp (show
      (candidates (run f)).find? (certified (prepare (run f))) = none from run_fixed f) p seen
    exact none ((certified_iff (run f) p).mpr ⟨order,exactness⟩)
  rcases lt_or_gt_of_ne distinct with order | order
  · exact contradiction_of_order (x,y) (mem_candidates.mpr
      ⟨CNF.mem_distinctVars.mpr hx,CNF.mem_distinctVars.mpr hy⟩) order oppose
  · exact contradiction_of_order (y,x) (mem_candidates.mpr
      ⟨CNF.mem_distinctVars.mpr hy,CNF.mem_distinctVars.mpr hx⟩) order (fun a ok => (oppose a ok).symm)

private abbrev Table := GuardImplicationTable.encOracle
private abbrev PinBits := encPair encNat encNat

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem pick_poly : ComputableInPolyTime pick encCNF (encOption PinBits) := by
  let D := encPair encCNF Table
  let d := fst D PinBits
  let p := snd D PinBits
  have test : ComputableInPolyTime (fun q : Prepared × Pins => certified q.1 q.2)
      (encPair D PinBits) encBool := bool_and' (binary_lt.comp p) (excludes_equal_poly.comp (d.snd'.prod p))
  exact (findWithInput (test := certified) (candidates_poly.comp (fst encCNF Table)) test).comp prepare_poly

attribute [local irreducible] ComputableInPolyTime encPair encList pick merge in
theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  exact (optionElimWithInput (body := fun (f : CNF Nat) p => merge (f,p)) pick_poly id' merge_poly).of_enc_eq
    (fun f => by cases h : pick f <;> simp [step,h])

theorem run_poly : ComputableInPolyTime run encCNF encCNF := by
  have bits (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length + 0 := by
    rw [Nat.add_zero]
    cases h : pick f with
    | none => simp [step,h]
    | some p =>
      rw [step,h,Option.elim_some]
      exact merge_bits (f,p) (picked h).2.2.1.le
  exact iterate_of_bounded_growth ((length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat))
    id' step_poly (growth := 0) bits

theorem edge_rows_screen {p : Input} {x y : Nat} (distinct : x ≠ y)
    (hx : pinned p x = none) (hy : pinned p y = none) :
    screen (x,y) true ⊆ edgeRows p (x,y) := by
  have clean : ([x,y] : List Nat).dedup = [x,y] := by
    rw [List.dedup_cons_of_notMem (by simp [distinct])]
    simp
  have freeNames : free p [x,y] = [x,y] := by simp [free,clean,hx,hy]
  have both (b : Bool) : [(x,!b),(y,!b)] ∈ edgeRows p (x,y) := by
    have left : value [x,y] [b,b] x = b := by simp [value]
    have right : value [x,y] [b,b] y = b := by simp [value,List.idxOf_cons_ne _ distinct]
    unfold edgeRows
    rw [freeNames]
    apply List.mem_map.mpr
    refine ⟨[b,b],List.mem_filter.mpr ⟨?_,?_⟩,?_⟩
    · rw [assignments_of_fits (show ([x,y] : List Nat).length ≤ 2 from le_rfl),mem_bitWords]
      rfl
    · simp [edgeGood,colourNumber,left,right,hx,hy]
    · simp [block,left,right]
  intro c hc
  rcases List.mem_pair.mp hc with rfl | rfl
  · exact both false
  · exact both true

private theorem free_link_emits {p : Input} {e : Edge} (he : e ∈ p.1.2)
    (ends : e.1 ∈ outer p ∧ e.2 ∈ outer p) (distinct : e.1 ≠ e.2)
    (pinU : pinned p e.1 = none) (pinV : pinned p e.2 = none) {m k : Nat} :
    screen e true ⊆ compiled m k p := by
  intro c hc
  have used : e ∈ (induce p.1 (outer p)).2 :=
    List.mem_filter.mpr ⟨he,by simp [ends.1,ends.2]⟩
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,used,edge_rows_screen distinct pinU pinV hc⟩)

private theorem literal_pair_edge {f : CNF Nat} {v : Nat} (hv : v ∈ f.vars) :
    adjacent (compactAttack f) (literalVertex f (v,true)) (literalVertex f (v,false)) = true :=
  CompactGeometry.compact_adjacency.mpr (.inl (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,by simp [SAT.variableEdges]⟩))))

private theorem literal_pair_distinct (f : CNF Nat) (v : Nat) :
    literalVertex f (v,true) ≠ literalVertex f (v,false) := by simp [literalVertex,Nat.pair_eq_pair]

attribute [local irreducible] compactAttack in
theorem recovered_pair_screen {f s : CNF Nat} {h : Graph} {t : PalettePaths.Trio} {code : Nat → Nat} {flip : Bool}
    (img : AdjacencyImage (compactInput f).1 h code) (hit : compile 8 3 (h,t) = some s)
    (order : t = (if flip then (code (paletteVertex 1),code (paletteVertex 0),code (paletteVertex 2))
      else (code (paletteVertex 0),code (paletteVertex 1),code (paletteVertex 2)))) {v : Nat} (hv : v ∈ f.vars) :
    let x := code (literalVertex f (v,true))
    let y := code (literalVertex f (v,false))
    screen (x,y) true ⊆ s ∨ screen (y,x) true ⊆ s := by
  let p := compactInput f
  let q := if flip then AnchorRigidity.swapped p else p
  have qGraph : q.1 = p.1 := by cases flip <;> rfl
  have align : AdjacencyImage q.1 h code := by rwa [qGraph]
  have tri : Triangle p := CompactGeometry.compact_triangle f
  have qTri : Triangle q := by
    cases flip
    · exact tri
    · exact AnchorRigidity.swapped_triangle tri
  have sameOuter : outer q = outer p := by
    have fenceEq : fence q = fence p := by
      cases flip
      · rfl
      · exact AnchorRigidity.same_base_fence qTri tri rfl
    simp only [outer,qGraph,fenceEq]
  have labelEq : moved q h code = (h,t) := by
    have equal := congrArg (fun u : PalettePaths.Trio => (h,u)) order.symm
    cases flip <;> exact equal
  have ports (b : Bool) :
      code (literalVertex f (v,b)) ∈ outer (h,t) ∧ pinned (h,t) (code (literalVertex f (v,b))) = none := by
    have old : literalVertex f (v,b) ∈ outer p := CompactGeometry.literal_outer (l := (v,b)) hv
    have new : literalVertex f (v,b) ∈ outer q := sameOuter.symm ▸ old
    have pin : pinned q (literalVertex f (v,b)) = none := by
      have original := CompactGeometry.literal_unpinned f (v,b)
      cases flip
      · exact original
      · exact (BinaryRelaxation.unpinned_swap _).mpr original
    rw [← labelEq]
    exact ⟨(outer_image align qTri).lower new,(pin_image align qTri (mem_outer.mp new).1).trans pin⟩
  have live (b : Bool) : literalVertex f (v,b) ∈ p.1.1 :=
    (mem_outer.mp (CompactGeometry.literal_outer (l := (v,b)) hv)).1
  have edge := (img.edges _ (live true) _ (live false)).trans (literal_pair_edge hv)
  have apart : code (literalVertex f (v,true)) ≠ code (literalVertex f (v,false)) :=
    fun eq => literal_pair_distinct f v (img.injective eq)
  obtain ⟨left,lp⟩ := ports true
  obtain ⟨right,rp⟩ := ports false
  rw [AnchorRigidity.compile_output hit]
  exact (adjacent_iff.mp edge).elim (fun forward => .inl (free_link_emits forward ⟨left,right⟩ apart lp rp))
    (fun back => .inr (free_link_emits back ⟨right,left⟩ apart.symm rp lp))

private theorem screen_vars {f : CNF Nat} {x y : Nat} (inc : screen (x,y) true ⊆ f) :
    x ∈ f.vars ∧ y ∈ f.vars :=
  ⟨CNF.mem_vars.mpr ⟨_,inc List.mem_cons_self,true,List.mem_cons_self⟩,
   CNF.mem_vars.mpr ⟨_,inc List.mem_cons_self,true,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

private theorem screen_opposes {f : CNF Nat} {x y : Nat} (inc : screen (x,y) true ⊆ f)
    (a : Nat → Bool) (yes : (binaryPart f).eval a = true) : a x ≠ a y := by
  have check : (screen (x,y) true).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    have size : c.length ≤ 2 := by
      rcases List.mem_pair.mp hc with rfl | rfl <;> simp
    exact (CNF.eval_eq_true_iff ..).mp yes c (List.mem_filter.mpr ⟨inc hc,decide_eq_true size⟩)
  have difference := (screen_exact (x,y) true a).mp check
  intro equal
  simp [equal] at difference

theorem observed_railing {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    ∃ code : Nat → Nat,Function.Injective code ∧
      (∀ l : Literal Nat,l.1 ∈ (AnchorRigidity.pad f).vars → code (literalVertex (AnchorRigidity.pad f) l) ∈ s.vars) ∧
      (∀ x ∈ s.vars,∃ l : Literal Nat,l.1 ∈ (AnchorRigidity.pad f).vars ∧ x = code (literalVertex (AnchorRigidity.pad f) l)) ∧
      ∀ v ∈ (AnchorRigidity.pad f).vars,∀ a,(binaryPart s).eval a = true →
        a (code (literalVertex (AnchorRigidity.pad f) (v,true))) ≠ a (code (literalVertex (AnchorRigidity.pad f) (v,false))) := by
  obtain ⟨h,code,t,flip,_,img,chosen,palette,_⟩ := AnchorRigidity.actual_padded_palette_semantics width hit
  refine ⟨code,img.injective,?_,fun _ hx => BinaryRelaxation.actual_support img chosen palette hx,?_⟩
  · intro l hl
    have pair := recovered_pair_screen img chosen palette hl
    have wings := pair.elim screen_vars (fun other => (screen_vars other).symm)
    rcases l with ⟨v,b⟩
    cases b
    · exact wings.2
    · exact wings.1
  · intro v hv a good
    exact (recovered_pair_screen img chosen palette hv).elim
      (fun primary => screen_opposes primary a good) (fun other => (screen_opposes other a good).symm)

private def railName (f : CNF Nat) (code : Nat → Nat) (l : Literal Nat) : Nat :=
  code (literalVertex f l)

private theorem rail_name_inj {f : CNF Nat} {code : Nat → Nat} (inj : Function.Injective code)
    {l r : Literal Nat} (live : l.1 ∈ f.vars) (same : railName f code l = railName f code r) : l = r := by
  have eq := inj same
  rcases l with ⟨v,a⟩
  rcases r with ⟨w,b⟩
  simp only [literalVertex,Nat.pair_eq_pair,true_and] at eq
  have label : v = w := (List.idxOf_inj live).mp eq.1
  have sign : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext label sign

private theorem raw_names_count {f s : CNF Nat} {code : Nat → Nat} (injective : Function.Injective code)
    (all : ∀ l : Literal Nat,l.1 ∈ f.vars → railName f code l ∈ s.vars)
    (scope : ∀ x ∈ s.vars,∃ l : Literal Nat,l.1 ∈ f.vars ∧ x = railName f code l) :
    s.numVars = 2 * f.numVars := by
  classical
  let L := f.vars.toFinset ×ˢ (Finset.univ : Finset Bool)
  have exactNames : s.vars.toFinset = L.image (railName f code) := by
    ext x
    constructor
    · intro appear
      obtain ⟨l,live,eq⟩ := scope x (List.mem_toFinset.mp appear)
      exact Finset.mem_image.mpr ⟨l,Finset.mem_product.mpr ⟨List.mem_toFinset.mpr live,Finset.mem_univ _⟩,eq.symm⟩
    · intro appear
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp appear
      exact List.mem_toFinset.mpr (all l (List.mem_toFinset.mp (Finset.mem_product.mp hl).1))
  have same l (hl : l ∈ L) r (_ : r ∈ L) (eq : railName f code l = railName f code r) : l = r :=
    rail_name_inj injective (List.mem_toFinset.mp (Finset.mem_product.mp hl).1) eq
  have size : L.card = 2 * f.numVars := by
    simp [L,Finset.card_product,CNF.numVars,Nat.mul_comm]
  change s.vars.toFinset.card = _
  rw [exactNames,Finset.card_image_of_injOn same,size]

private theorem quotient_names_count {f s : CNF Nat} {code : Nat → Nat} (injective : Function.Injective code)
    (scope : ∀ x ∈ s.vars,∃ l : Literal Nat,l.1 ∈ f.vars ∧ x = railName f code l)
    (opposes : ∀ v ∈ f.vars,∀ a,(binaryPart s).eval a = true →
      a (railName f code (v,true)) ≠ a (railName f code (v,false))) :
    (run s).numVars ≤ f.numVars := by
  classical
  let decode (x : Nat) := (f.vars[(Function.invFun code x).unpair.2.unpair.1]?).getD 0
  have inverse (x : Nat) : Function.invFun code (code x) = x := Function.leftInverse_invFun injective x
  have reads {l : Literal Nat} (seen : l.1 ∈ f.vars) : decode (railName f code l) = l.1 := by
    simp [decode,railName,inverse,literalVertex,List.getElem?_idxOf seen]
  change (run s).vars.toFinset.card ≤ f.vars.toFinset.card
  apply Finset.card_le_card_of_injOn decode
  · intro x hx
    obtain ⟨l,seen,rfl⟩ := scope x (run_vars s (List.mem_toFinset.mp hx))
    exact List.mem_toFinset.mpr ((reads seen).symm ▸ seen)
  · intro x hx y hy equal
    have xLive := List.mem_toFinset.mp hx
    have yLive := List.mem_toFinset.mp hy
    obtain ⟨⟨v,b⟩,hv,rfl⟩ := scope x (run_vars s xLive)
    obtain ⟨⟨w,c⟩,hw,rfl⟩ := scope y (run_vars s yLive)
    have eqName : v = w := (reads hv).symm.trans (equal.trans (reads hw))
    subst w
    have noBoth : ¬ (railName f code (v,true) ∈ (run s).vars ∧ railName f code (v,false) ∈ (run s).vars) :=
      at_most_one_kept (fun eq => literal_pair_distinct f v (injective eq)) (opposes v hv)
    cases b <;> cases c
    · rfl
    · exact (noBoth ⟨yLive,xLive⟩).elim
    · exact (noBoth ⟨xLive,yLive⟩).elim
    · rfl

theorem observed_variable_savings {f s : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    (hit : observedSummary (AnchorRigidity.pad f) = some s) :
    s.numVars = 2 * (AnchorRigidity.pad f).numVars ∧
      (run s).numVars ≤ (AnchorRigidity.pad f).numVars ∧ 2 * (run s).numVars ≤ s.numVars := by
  obtain ⟨code,injective,all,scope,opposes⟩ := observed_railing width hit
  have before := raw_names_count injective all scope
  have after := quotient_names_count injective scope opposes
  exact ⟨before,after,(Nat.mul_le_mul_left 2 after).trans_eq before.symm⟩

def summaryOf (f : CNF Nat) : CNF Nat := (observedSummary (AnchorRigidity.pad (toThreeSAT f))).getD [[]]

private theorem normalized_width (f : CNF Nat) : ∀ c ∈ toThreeSAT f,c.length ≤ 3 := by
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  simpa using CNF.length_le_three_of_mem_to3CNF hr

theorem summary_observed (f : CNF Nat) :
    observedSummary (AnchorRigidity.pad (toThreeSAT f)) = some (summaryOf f) := by
  obtain ⟨s,hit⟩ := AnchorRigidity.padded_observation_total (normalized_width f)
  simp [summaryOf,hit]

def quotientOf (f : CNF Nat) : CNF Nat := run (summaryOf f)

theorem quotient_saves_variables (f : CNF Nat) : 2 * (quotientOf f).numVars ≤ (summaryOf f).numVars :=
  (observed_variable_savings (normalized_width f) (summary_observed f)).2.2

theorem quotient_sat (f : CNF Nat) : (quotientOf f).Satisfiable ↔ f.Satisfiable := by
  have padSame : (AnchorRigidity.pad (toThreeSAT f)).Satisfiable ↔ (toThreeSAT f).Satisfiable := by
    simp only [CNF.Satisfiable,AnchorRigidity.pad_eval]
  have normal : (toThreeSAT f).Satisfiable ↔ f.Satisfiable :=
    ((and_iff_right (normalized_width f)).symm.trans (mem_ThreeSAT_toThreeSAT_iff f))
  exact (run_sat _).trans ((observed_summary_exact (summary_observed f)).trans (padSame.trans normal))

theorem quotient_width (f : CNF Nat) : ∀ c ∈ quotientOf f,c.length ≤ 3 :=
  run_width (observed_summary_width (summary_observed f))

attribute [local irreducible] ComputableInPolyTime encOption observedSummary toThreeSAT AnchorRigidity.pad run in
theorem quotient_poly : ComputableInPolyTime quotientOf encCNF encCNF := by
  have emitted := AnchorRigidity.padded_observation_poly.comp computableInPolyTime_toThreeSAT
  exact run_poly.comp (optionGetDWithInput emitted (const (encOut := encCNF) [[]]))

def QuotientSAT : Set (CNF Nat) := {s | (∃ f,quotientOf f = s) ∧ s.Satisfiable}

theorem quotient_np_hard : NPHard encCNF QuotientSAT := by
  refine CookLevin.SAT_npComplete.2.trans ⟨quotientOf,quotient_poly,?_⟩
  intro f
  exact mem_SAT.trans ((and_iff_right ⟨f,rfl⟩).trans (quotient_sat f)).symm

def solveQuotient (f : CNF Nat) : Option Bool :=
  (solveSummary (run f)).orElse fun _ => solveSummary f

theorem solve_quotient_exact {f : CNF Nat} {b : Bool} (hit : solveQuotient f = some b) :
    b = true ↔ f.Satisfiable := by
  cases front : solveSummary (run f) with
  | none => exact solve_summary_exact (by simpa [solveQuotient,front] using hit)
  | some a =>
    have eq : a = b := by simpa [solveQuotient,front] using hit
    exact (solve_summary_exact (eq ▸ front)).trans (run_sat f)

theorem solve_quotient_retains {f : CNF Nat} {b : Bool} (old : solveSummary f = some b) :
    solveQuotient f = some b := by
  cases front : solveSummary (run f) with
  | none => simpa [solveQuotient,front] using old
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr
      ((solve_summary_exact front).trans ((run_sat f).trans (solve_summary_exact old).symm))
    simp [solveQuotient,front,eq]

attribute [local irreducible] ComputableInPolyTime encOption run solveSummary in
theorem solve_quotient_poly : ComputableInPolyTime solveQuotient encCNF (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) (solve_summary_poly.comp run_poly)
    solve_summary_poly ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq
    (fun f => by cases h : solveSummary (run f) <;> simp [solveQuotient,h])

def solvePadded (f : CNF Nat) : Option Bool :=
  (observedSummary (AnchorRigidity.pad f)).bind solveQuotient

theorem solve_padded_exact {f : CNF Nat} {b : Bool} (hit : solvePadded f = some b) :
    b = true ↔ f.Satisfiable := by
  cases front : observedSummary (AnchorRigidity.pad f) with
  | none => simp [solvePadded,front] at hit
  | some s =>
    have backend : solveQuotient s = some b := by simpa [solvePadded,front] using hit
    have same : (AnchorRigidity.pad f).Satisfiable ↔ f.Satisfiable := by
      simp only [CNF.Satisfiable,AnchorRigidity.pad_eval]
    exact (solve_quotient_exact backend).trans ((observed_summary_exact front).trans same)

attribute [local irreducible] ComputableInPolyTime encOption observedSummary AnchorRigidity.pad solveQuotient in
theorem solve_padded_poly : ComputableInPolyTime solvePadded encCNF (encOption encBool) :=
  (optionElimWithInput (body := fun (_ : CNF Nat) s => solveQuotient s) AnchorRigidity.padded_observation_poly
    (const (encOut := encOption encBool) none) (solve_quotient_poly.comp (snd encCNF encCNF))).of_enc_eq
    (fun f => by cases h : observedSummary (AnchorRigidity.pad f) <;> simp [solvePadded,h])

private def signPair (b : Bool) : CNF Nat := [[(0,true),(1,true)],[(0,false),(1,b)]]

theorem opposite_pair_disappears : run (signPair false) = [] := by decide +kernel

theorem single_sign_change_keeps_names : run (signPair true) = signPair true := by decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.RailQuotient
