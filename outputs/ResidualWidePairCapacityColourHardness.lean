import ResidualWidePairCapacityColourHall
import ResidualAffineBoundarySyndromeGuardPathChoiceColourHardness
import ResidualWidePairCapacityNative

namespace CanonicalResidual.WidePairSupport.Capacity.ColourImages

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport.ChoiceMatching (read_zip)
open CanonicalResidual.SemanticSupport.ChoiceMatching.Relations (Edge conflict)
open CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity (WedgeClosed run_returns_iff)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame
  (raw rows row lit Standard stableBase encode_poly encode_exact raw_width)
open ColourApexFold (adjacent adjacent_iff adjacent_symm ShortCycleFree)
open ColourApexFold.SquareParityPadding (Loopless Scoped)
open ColourApexFold.TwoPortProjection.Discovery (neighbours mem_neighbours)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (wideRows)

set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

private abbrev ColourGraph := ColourApexFold.Graph
private abbrev colourEncode := PhaseJoin.GuardPathProjection.ChoiceColourFrame.encode

/-- An induced two-edge path on three visible vertices. -/
def MissingWedge (g : ColourGraph) : Prop :=
  ∃ u ∈ g.1,∃ v ∈ g.1,∃ w ∈ g.1,u ≠ w ∧
    adjacent g u v = true ∧ adjacent g v w = true ∧ adjacent g u w = false

theorem index_of_vertex {g : ColourGraph} {u : Nat} (hu : u ∈ g.1) :
    ∃ i : Index g,vertexAt g i = u := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (List.mem_dedup.mpr hu)
  exact ⟨⟨i,hi⟩,eq⟩

theorem option_as_colour {g : ColourGraph} {a : ChoicePair.Choice} (used : a ∈ ChoicePair.options (rows g).zipIdx) :
    ∃ (i : Index g) (c : Color),a = boardOffer g i c := by
  obtain ⟨d,hd,options⟩ := List.mem_flatMap.mp used
  obtain ⟨hi,atRow⟩ := read_zip hd
  let i : Index g := ⟨d.2,by simpa [rows] using hi⟩
  have same : d.1 = row (vertexAt g i) := by
    rw [← atRow]
    simp [rows,vertexAt,i]
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp options
  rw [same] at hl
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨i,c,rfl⟩

private theorem clash {g : ColourGraph} (free : Loopless g) (i j : Index g) (c d : Color) :
    Edge (compat (seed g)) (boardOffer g i c) (boardOffer g j d) ↔
      i ≠ j ∧ adjacent g (vertexAt g i) (vertexAt g j) = true ∧ c = d := by
  change (i.val != j.val && !compat (seed g) (boardOffer g i c) (boardOffer g j d)) = true ↔ _
  rw [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true']
  have apart : i.val ≠ j.val ↔ i ≠ j :=
    ⟨fun h eq => h (congrArg Fin.val eq),fun h eq => h (Fin.ext eq)⟩
  rw [apart,Bool.eq_false_iff]
  have shape := compat_colours free i j c d
  constructor
  · rintro ⟨different,denied⟩
    have edge := Bool.eq_true_of_not_eq_false fun absent => denied (shape.mpr (.inl absent))
    have colour : c = d := Classical.byContradiction fun different => denied (shape.mpr (.inr different))
    exact ⟨different,edge,colour⟩
  · rintro ⟨different,edge,colour⟩
    exact ⟨different,fun h => (shape.mp h).elim (fun absent => Bool.false_ne_true (absent.symm.trans edge))
      (fun unequal => unequal colour)⟩

theorem wedge_exact {g : ColourGraph} (free : Loopless g) :
    WedgeClosed (compat (seed g)) (ChoicePair.options (rows g).zipIdx) ↔ ¬ MissingWedge g := by
  classical
  constructor
  · intro closed
    rintro ⟨u,hu,v,hv,w,hw,ap,uv,vw,uw⟩
    obtain ⟨i,eqI⟩ := index_of_vertex hu
    obtain ⟨j,eqJ⟩ := index_of_vertex hv
    obtain ⟨k,eqK⟩ := index_of_vertex hw
    have ij : i ≠ j := by
      intro same
      have names := eqI.symm.trans ((congrArg (vertexAt g) same).trans eqJ)
      have loop : adjacent g u u = true := by simpa only [← names] using uv
      exact free _ ((adjacent_iff.mp loop).elim id id) rfl
    have jk : j ≠ k := by
      intro same
      have names := eqJ.symm.trans ((congrArg (vertexAt g) same).trans eqK)
      have loop : adjacent g v v = true := by simpa only [← names] using vw
      exact free _ ((adjacent_iff.mp loop).elim id id) rfl
    have apart : i.val ≠ k.val := fun same => ap
      (eqI.symm.trans ((congrArg (vertexAt g) (Fin.ext same)).trans eqK))
    have first := (clash free i j 0 0).mpr ⟨ij,by simpa [eqI,eqJ] using uv,rfl⟩
    have second := (clash free j k 0 0).mpr ⟨jk,by simpa [eqJ,eqK] using vw,rfl⟩
    have endLink := closed (boardOffer_mem g i 0) (boardOffer_mem g j 0) (boardOffer_mem g k 0) first second apart
    have edge := (clash free i k 0 0).mp endLink
    exact Bool.false_ne_true (uw.symm.trans (by simpa [eqI,eqK] using edge.2.1))
  · intro none a b c ha hb hc ab bc h
    obtain ⟨i,x,rfl⟩ := option_as_colour ha
    obtain ⟨j,y,rfl⟩ := option_as_colour hb
    obtain ⟨k,z,rfl⟩ := option_as_colour hc
    have first := (clash free i j x y).mp ab
    have second := (clash free j k y z).mp bc
    have different : i ≠ k := fun eq => h (congrArg Fin.val eq)
    have edge : adjacent g (vertexAt g i) (vertexAt g k) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro absent
      exact none ⟨_,vertexAt_mem g i,_,vertexAt_mem g j,_,vertexAt_mem g k,
        fun eq => different (vertexAt_inj g eq),first.2.1,second.2.1,absent⟩
    exact (clash free i k x z).mpr ⟨different,edge,first.2.2.trans second.2.2⟩

theorem exact_declines_iff {g : ColourGraph} (free : Loopless g) :
    allocation (compat (seed g)) (rows g) = none ↔ MissingWedge g := by
  classical
  have shape : (allocation (compat (seed g)) (rows g)).isSome = true ↔ ¬ MissingWedge g :=
    (run_returns_iff (rows := rows g) (compat_symm (seed g))).trans (wedge_exact free)
  constructor
  · intro none
    by_contra wedge
    have yes := shape.mpr wedge
    simp [none] at yes
  · intro wedge
    cases result : allocation (compat (seed g)) (rows g) with
    | none => rfl
    | some _ => exact ((shape.mp (by rw [result]; rfl)) wedge).elim

theorem direct_declines {g : ColourGraph} (free : Loopless g) (small : SmallCliques g) (wedge : MissingWedge g) :
    inspect (raw g) = none := by
  change (if (prepare (raw g)).1 then some false else
    if misses (wideRows (raw g)) (close (prepare (raw g)).2.1 (seed g)) then some false else
      tryAlloc (wideRows (raw g)) (close (prepare (raw g)).2.1 (seed g))) = _
  have no := (exact_declines_iff free).mpr wedge
  have pass : relaxation (lift (seed g) (rows g)) = false := relaxation_passes free small
  simp [seed_alive,closed_eq_seed free,(binary_parts g).2,misses_false free,tryAlloc,rows_survive free,no,pass]

theorem small_of_triangleFree {g : ColourGraph} (free : ShortCycleFree g) : SmallCliques g := by
  intro s _ clique
  by_contra larger
  have enough : 2 < s.card := by omega
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp enough
  exact free.noTriangle (clique ha hb ab) (clique hb hc bc) (clique hc ha ac.symm)

theorem wedge_of_degree {g : ColourGraph} (free : ShortCycleFree g) {v : Nat} (hv : v ∈ g.1)
    (large : 2 ≤ (neighbours g v).length) : MissingWedge g := by
  let ns := neighbours g v
  have size : 2 ≤ ns.length := large
  have h0 : 0 < ns.length := by omega
  have h1 : 1 < ns.length := by omega
  let u := ns[0]
  let w := ns[1]
  have hu := mem_neighbours.mp (show u ∈ neighbours g v from List.getElem_mem h0)
  have hw := mem_neighbours.mp (show w ∈ neighbours g v from List.getElem_mem h1)
  have unique : ns.Nodup := (List.nodup_dedup g.1).filter _
  have distinct : u ≠ w := fun eq =>
    Nat.zero_ne_one ((List.Nodup.getElem_inj_iff unique (hi := h0) (hj := h1)).mp eq)
  have uv : adjacent g u v = true := (adjacent_symm g u v).trans hu.2.2
  have uw : adjacent g u w = false := Bool.eq_false_iff.mpr fun link =>
    free.noTriangle uv hw.2.2 ((adjacent_symm g w u).trans link)
  exact ⟨u,hu.1,v,hv,w,hw.1,distinct,uv,hw.2.2,uw⟩

private theorem stable_properties (g : Standard) :
    Scoped (stableBase g) ∧ ShortCycleFree (stableBase g) ∧ (stableBase g).1 ≠ [] := by
  unfold stableBase
  dsimp only
  split
  · refine ⟨fun _ he => by simp at he,⟨fun _ he => by simp at he,?_,?_⟩,by simp⟩
    · intro a b c ab bc ca
      simp [adjacent] at ab
    · intro a b c d ac bd ab bc cd da
      simp [adjacent] at ab
  · rename_i live
    exact ⟨ColourApexFold.DegreeAttachment.base_scoped g,ColourApexFold.DegreeAttachment.base_short_cycle_free g,
      fun nil => live (List.isEmpty_iff.mpr nil)⟩

theorem hard_image_declines (g : Standard) : inspect (colourEncode g) = none := by
  let h := ColourApexFold.DegreeAttachment.attach 4 (stableBase g)
  obtain ⟨scope,free,nonempty⟩ := stable_properties g
  have sparse : ShortCycleFree h := ColourApexFold.DegreeAttachment.attach_short_cycle_free scope free
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
  have stays : v ∈ h.1 := List.mem_append_left _ hv
  have enough := ColourApexFold.DegreeAttachment.attach_min_degree 4 (stableBase g) v stays
  exact direct_declines sparse.noLoop (small_of_triangleFree sparse)
    (wedge_of_degree sparse stays ((by decide : 2 ≤ 4).trans enough))

def Language : Set (CNF Nat) :=
  {f | (∀ r ∈ f,r.length ≤ 3) ∧ inspect f = none ∧ f.Satisfiable}

theorem reduction : PolyTimeReducible encGraph encCNF ThreeColoring Language :=
  ⟨colourEncode,encode_poly,fun g => ⟨fun yes => ⟨raw_width _,hard_image_declines g,(encode_exact g).mpr yes⟩,
    fun yes => (encode_exact g).mp yes.2.2⟩⟩

theorem language_hard : NPHard encCNF Language := ThreeColoring_npHard.trans reduction

def recover (f : CNF Nat) : CNF Nat := if (inspect f).isSome then [[]] else f

theorem recover_poly : ComputableInPolyTime recover encCNF encCNF :=
  (optionIsSome inspect_poly).ite (const [[]]) id'

theorem recover_exact (f : CNF Nat) : recover f ∈ ThreeSAT ↔ f ∈ Language := by
  change ((∀ r ∈ recover f,r.length ≤ 3) ∧ (recover f).Satisfiable) ↔
    (∀ r ∈ f,r.length ≤ 3) ∧ inspect f = none ∧ f.Satisfiable
  cases reply : inspect f with
  | none => simp [recover,reply]
  | some x => simp [recover,reply,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]

theorem language_complete : NPComplete encCNF Language := by
  have back : PolyTimeReducible encCNF encCNF Language ThreeSAT :=
    ⟨recover,recover_poly,fun f => (recover_exact f).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem P_eq_NP_of_solver (solve : CNF Nat → Bool)
    (time : ComputableInPolyTime solve encCNF encBool)
    (exactOnOpen : ∀ f,(∀ r ∈ f,r.length ≤ 3) → inspect f = none →
      (solve f = true ↔ f.Satisfiable)) {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply ThreeColoring_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨solve ∘ colourEncode,time.comp encode_poly,fun g =>
    ((exactOnOpen (colourEncode g) (raw_width _) (hard_image_declines g)).trans (encode_exact g)).symm⟩

end CanonicalResidual.WidePairSupport.Capacity.ColourImages
