import ResidualWidePairQuietCapacity
import ResidualWidePairCapacityBareScan
import ResidualScopeGuardStarTriangleFreeRecognition

/-! Safe early abstention for unit-free two-pin residuals with an
opposite-polarity witness in their surviving ternary rows. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Lit letters letters_mem)
open OneRowAbsorption (seed_model_iff)
open ChoiceMatching.Relations (Edge)
open ChoiceMatching.Relations.Capacity (WedgeClosed)
open PooledUnits.QuietFrame (Layout)
open PooledUnits.TriangleFree.Encoding (shapeCheck shapeCheck_exact shapeCheck_poly)

set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

theorem pure_wide_of_layout {g : CNF Nat} (layout : Layout g) (width : ∀ r ∈ g,r.length ≤ 3) :
    Bare.Pure (wideRows g) := by
  have menus := wide_menus_of_layout layout width
  refine ⟨menus.width,fun r hr => ?_⟩
  have between := menus.separated r hr
  change (r.map Prod.fst).Nodup
  change (r.map (classOf g ∘ Prod.fst)).Nodup at between
  rw [← List.map_map] at between
  exact List.Nodup.of_map (classOf g) between

private theorem option_letter {rows : CNF Nat} {a : ChoicePair.Choice}
    (used : a ∈ ChoicePair.options rows.zipIdx) : a.2 ∈ letters rows := by
  obtain ⟨q,hq,pick⟩ := List.mem_flatMap.mp used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pick
  obtain ⟨sz,whereAt⟩ := ChoiceMatching.read_zip hq
  exact letters_mem.mpr ⟨q.1,whereAt ▸ List.getElem_mem sz,hl⟩

private theorem opposite_conflict {g : CNF Nat} {l r : Lit} (op : l = r.negate) :
    (l,r) ∉ (prepare g).2.2 := by
  rintro edge
  obtain ⟨names,bits⟩ := (MatchingFrame.opposite_exact l r).mp op
  obtain ⟨_,_,a,_,ha,hb⟩ := seed_model_iff.mp edge
  exact bits (ha.symm.trans ((congrArg a names).trans hb))

private theorem incompatible_edge {g : CNF Nat} {a b : ChoicePair.Choice} (rows : a.1 ≠ b.1)
    (no : (a.2,b.2) ∉ (prepare g).2.2) : Edge (compat (prepare g).2.2) a b := by
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,r⟩
  change (i != j && !compat (prepare g).2.2 (i,l) (j,r)) = true
  refine Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr rows,?_⟩
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun yes => no ((seed_compat_iff l r i j).mp yes)

theorem inspect_declines_of_opposite_wedge {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    (width : ∀ r ∈ g,r.length ≤ 3) (witness : Bare.OppositeWedge (wideRows g)) : inspect g = none := by
  rw [inspect_declines_iff_quiet layout noUnit width]
  intro closed
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ac,opposite,same⟩ := witness
  have reverse : b.2 = c.2.negate := by rw [← same,opposite]; simp
  have hAB := incompatible_edge (g := g) ab (opposite_conflict opposite)
  have hBC := incompatible_edge (g := g) bc (opposite_conflict reverse)
  have hAC := closed ha hb hc hAB hBC ac
  have pick := seed_diagonal layout noUnit a.2 (option_letter ha)
  have pairs : (a.2,c.2) ∈ (prepare g).2.2 := by rw [← same]; exact pick
  have yes : compat (prepare g).2.2 a c = true := by
    rcases a with ⟨i,l⟩
    rcases c with ⟨j,r⟩
    exact (seed_compat_iff l r i j).mpr pairs
  change (a.1 != c.1 && !compat (prepare g).2.2 a c) = true at hAC
  simp [yes] at hAC

theorem no_units_of_empty_sourceUnits {g : CNF Nat} (none : sourceUnits g = []) : UnitFree g := by
  rintro v ⟨b,present⟩
  have row : [(v,b)] ∈ g := (List.mem_filter.mp present).1
  have unit : (v,b) ∈ sourceUnits g := List.mem_map.mpr
    ⟨[(v,b)],List.mem_filter.mpr ⟨row,rfl⟩,rfl⟩
  rw [none] at unit
  exact List.not_mem_nil unit

theorem two_denial_declines {f : CNF Nat}
    (linear : HornPair.LinearThree f) (triangle : PooledUnits.TriangleFree.NoTriangle f)
    {l r : Lit} (different : l.1 ≠ r.1)
    (empty : sourceUnits (f.restrictList (denial [l,r])) = [])
    (repeated : Bare.polarityWedge (wideRows (f.restrictList (denial [l,r]))) = true) :
    inspect (ConditionalCapacity.residual f [l,r]) = none := by
  let g := f.restrictList (denial [l,r])
  have layout : Layout g :=
    PooledUnits.TriangleFree.cofactor_layout linear triangle l.1 r.1 different (!l.2) (!r.2)
  have width : ∀ q ∈ g,q.length ≤ 3 := by
    intro q used
    have length := LinearTwoPinMinimum.support_length_of_residual linear used
    exact length ▸ LinearTwoPinMinimum.residual_at_most_three linear used
  have wedge := (Bare.polarityWedge_exact (pure_wide_of_layout layout width)).mp repeated
  have pass := inspect_declines_of_opposite_wedge layout (no_units_of_empty_sourceUnits empty) width wedge
  simpa only [ConditionalCapacity.residual,unitPrep,empty,CNF.restrictList_nil] using pass

def distinctBinary (q : Clause Nat) : Bool :=
  q.length == 2 && (q.getD 0 (0,false)).1 != (q.getD 1 (0,false)).1

private theorem distinctBinary_exact {q : Clause Nat} (shape : distinctBinary q = true) :
    ∃ l r : Lit,q = [l,r] ∧ l.1 ≠ r.1 := by
  have ⟨length,apart⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨l,r,rfl⟩ := List.length_eq_two.mp (beq_iff_eq.mp length)
  exact ⟨l,r,rfl,by simpa using bne_iff_ne.mp apart⟩

def mayDecline (eligible : Bool) (key : Clause Nat) (raw : CNF Nat) : Bool :=
  eligible && distinctBinary key && (sourceUnits raw).isEmpty && Bare.polarityWedge (wideRows raw)

def declineCheck (p : CNF Nat × Clause Nat) : Bool :=
  mayDecline (shapeCheck p.1) p.2 (p.1.restrictList (denial p.2))

theorem declineCheck_sound {p : CNF Nat × Clause Nat} (skip : declineCheck p = true) :
    inspect (ConditionalCapacity.residual p.1 p.2) = none := by
  simp only [declineCheck,mayDecline,Bool.and_eq_true] at skip
  obtain ⟨⟨⟨raw,two⟩,empty⟩,wedge⟩ := skip
  obtain ⟨⟨linear,triangle⟩,_⟩ := (shapeCheck_exact p.1).mp raw
  obtain ⟨l,r,eq,distinct⟩ := distinctBinary_exact two
  rw [eq] at empty wedge ⊢
  exact two_denial_declines linear triangle distinct (List.isEmpty_iff.mp empty) wedge

theorem declineCheck_not_fresh {p : ConditionalCapacity.Feedback.Problem} {old : CNF Nat}
    {q : Clause Nat} (skip : declineCheck (ConditionalCapacity.Feedback.augmented p old,q) = true) :
    q ∉ ConditionalCapacity.Feedback.fresh p old := by
  intro recorded
  have reject := (ConditionalCapacity.Feedback.fresh_exact.mp recorded).2.2.2
  have abstains := declineCheck_sound skip
  simp [ConditionalCapacity.refutes,abstains] at reject

def inspectDenial (p : CNF Nat × Clause Nat) : Option Bool :=
  let raw := p.1.restrictList (denial p.2)
  if mayDecline (shapeCheck p.1) p.2 raw then none else inspect (unitPrep raw)

theorem inspectDenial_exact (p : CNF Nat × Clause Nat) :
    inspectDenial p = inspect (ConditionalCapacity.residual p.1 p.2) := by
  change (if declineCheck p then none else inspect (ConditionalCapacity.residual p.1 p.2)) = _
  split
  · rename_i hit
    exact (declineCheck_sound hit).symm
  · rfl

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C R

private theorem raw_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat =>
    p.1.restrictList (denial p.2)) P C := by
  have flip : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  exact FloodClosure.restrictList_poly.comp ((fst C R).prod ((map flip).comp (snd C R)))

private theorem distinctBinary_poly : ComputableInPolyTime distinctBinary R encBool := by
  have a (i : Nat) : ComputableInPolyTime (fun q : Clause Nat => q.getD i (0,false)) R L := by
    simpa only [List.getD_eq_getElem?_getD] using
      listGetDWithInput (id' (encIn := R)) (const i) ((0,false) : Lit)
  exact bool_and' (beq (length_list L) (const 2)) (bool_not.comp (beq (a 0).fst' (a 1).fst'))

theorem declineCheck_poly : ComputableInPolyTime declineCheck P encBool := by
  have wide : ComputableInPolyTime wideRows C C := filter (unary_lt' (const 2) (length_list L))
  let empty := (listIsEmpty (encA := L)).comp (sourceUnits_poly.comp raw_poly)
  let wedge := Bare.polarityWedge_poly.comp (wide.comp raw_poly)
  exact bool_and' (bool_and' (bool_and' (shapeCheck_poly.comp (fst C R))
    (distinctBinary_poly.comp (snd C R))) empty) wedge

theorem inspectDenial_poly : ComputableInPolyTime inspectDenial P (encOption encBool) :=
  declineCheck_poly.ite (const none) (Capacity.inspect_poly.comp ConditionalCapacity.residual_poly)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

