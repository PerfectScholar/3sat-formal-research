import ResidualColourSignedPairHardness
import ResidualColourAnchoredRefinement
import ResidualColourTwoPortProjection

namespace CanonicalResidual.ColourApexFold.SignedPairs.Controls

open TileKeys (lookup)
open AnchoredRefinement (refine)

def clique : Graph := ([0,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])

theorem clique_not_three_coloured : ¬ Colourable clique 3 := by
  rintro ⟨paint,fit⟩
  have full : ∀ u v : Fin 4,u ≠ v → adjacent clique u.val v.val = true := by decide +kernel
  have vertices : ∀ u : Fin 4,u.val ∈ clique.1 := by decide +kernel
  have injective : Function.Injective (fun u : Fin 4 => paint u.val) := by
    intro u v same
    by_contra different
    exact fit _ (vertices u) _ (vertices v) (full u v different) same
  have bound := Fintype.card_le_of_injective _ injective
  simp only [Fintype.card_fin] at bound
  omega

theorem twist_changes_answer :
    ((uniform false clique).2.map fun e => (e.1,e.2.1)) =
      ((uniform true clique).2.map fun e => (e.1,e.2.1)) ∧
    ¬ Colourable (build (uniform false clique)) 3 ∧ Colourable (build (uniform true clique)) 3 :=
  ⟨rfl,fun fit => clique_not_three_coloured ((parallel_exact clique).mp fit),crossed_exact clique⟩

theorem independent_equality_flags_give_false_feasibility :
    (projection (uniform false clique) []).Holds (fun _ => false) ∧
      ¬ ∃ m,(projection (uniform false clique) []).Holds
        (valuation (stride (uniform false clique)) m (fun _ => false)) := by
  refine ⟨(PhaseJoin.AffineRows.test_exact (projection (uniform false clique) []) (fun _ => false)).mp
    (by decide +kernel),?_⟩
  intro impossible
  exact clique_not_three_coloured
    ((parallel_exact clique).mp ((palettes_exact (uniform false clique)).mpr impossible))

def decorated : Graph :=
  (List.range 14,clique.2 ++ [(0,4),(1,5),(1,6),(2,7),(2,8),(2,9),(3,10),(3,11),(3,12),(3,13)])

def control : Graph :=
  let g := withoutRungs (uniform true decorated)
  (28::29::g.1,g.2)

def ports : Edge := (28,29)

def flip (x : Nat) : Nat := if x < 28 then if x%2 == 0 then x+1 else x-1 else x

theorem port_fixing_symmetry : TileKeys.Renames control control flip := by
  have nameCheck : control.1.all (fun v => control.1.contains (flip v) && flip (flip v) == v) = true := by
    decide +kernel
  have inside (v : Nat) (hv : v ∈ control.1) : flip v ∈ control.1 ∧ flip (flip v) = v :=
    let verified := Bool.and_eq_true_iff.mp (List.all_eq_true.mp nameCheck v hv)
    ⟨List.contains_iff_mem.mp verified.1,beq_iff_eq.mp verified.2⟩
  have injective : ∀ x ∈ control.1,∀ y ∈ control.1,flip x = flip y → x = y :=
    fun x hx y hy eq => (inside x hx).2.symm.trans ((congrArg flip eq).trans (inside y hy).2)
  have unique : control.1.Nodup := by decide +kernel
  have uniqueImages := (List.nodup_map_iff_inj_on unique).mpr injective
  have preserved : (control.1.map flip).Perm control.1 := by
    apply (List.perm_ext_iff_of_nodup uniqueImages unique).mpr
    intro x
    constructor
    · intro listed
      obtain ⟨v,live,rfl⟩ := List.mem_map.mp listed
      exact (inside v live).1
    · intro listed
      exact List.mem_map.mpr ⟨flip x,(inside x listed).1,(inside x listed).2⟩
  have adjacency : control.1.all (fun x => control.1.all
        (fun y => adjacent control x y == adjacent control (flip x) (flip y))) = true := by
    decide +kernel
  exact ⟨preserved,injective,fun x hx y hy =>
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp adjacency x hx) y hy)⟩

def signature (n v : Nat) : Nat := lookup 0 (refine control ports n) v

theorem matched_ranks (n : Nat) {v : Nat} (inCore : v ∈ clique.1) :
    signature n (vertex v false) = signature n (vertex v true) := by
  have check : clique.1.all (fun v =>
    control.1.contains (vertex v false) && flip (vertex v false) == vertex v true) = true := by decide +kernel
  have ⟨visible,moves⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check v inCore)
  have same := AnchoredRefinement.automorphic_tie port_fixing_symmetry (p := ports)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    n (List.contains_iff_mem.mp visible)
  change signature n (vertex v false) = signature n (flip (vertex v false)) at same
  rw [beq_iff_eq.mp moves] at same
  exact same

theorem no_adjacent_equal_rank (n : Nat) :
    ∀ e ∈ control.2,signature (n+1) e.1 ≠ signature (n+1) e.2 := by
  have understood : control.2.all (fun e =>
    (control.1.contains e.1 && control.1.contains e.2) && signature 1 e.1 != signature 1 e.2) = true := by
    decide +kernel
  intro e edge
  have ⟨site,different⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp understood e edge)
  have ⟨x,y⟩ := Bool.and_eq_true_iff.mp site
  induction n with
  | zero => exact bne_iff_ne.mp different
  | succ n ih =>
    intro same
    exact ih (AnchoredRefinement.never_merges (p := ports) (n+1)
      (List.contains_iff_mem.mp x) (List.contains_iff_mem.mp y) same)

private def phasePaint (same : Bool) (v : Nat) : Fin 3 :=
  if v = 29 then TwoPortProjection.phaseColour same else if v%2 == 0 then 0 else 2

theorem both_control_phases (same : Bool) :
    ∃ f : Nat → Fin 3,Proper control f ∧ f 28 = 0 ∧ f 29 = TwoPortProjection.phaseColour same := by
  have colours : control.2.all (fun e => phasePaint same e.1 != phasePaint same e.2) = true := by
    cases same <;> decide +kernel
  have good (e : Edge) (present : e ∈ control.2) : phasePaint same e.1 ≠ phasePaint same e.2 :=
    bne_iff_ne.mp (List.all_eq_true.mp colours e present)
  exact ⟨phasePaint same,fun x _ y _ edge =>
    (adjacent_iff.mp edge).elim (good (x,y)) (fun h => (good (y,x) h).symm),rfl,by simp [phasePaint]⟩

theorem colour_by_rank_impossible (n : Nat) :
    ¬ ∃ c : Nat → Fin 3,Proper control (c ∘ signature n) := by
  rintro ⟨c,fit⟩
  have active : clique.1.all (fun x =>
      control.1.contains (vertex x false) && control.1.contains (vertex x true)) = true := by
    decide +kernel
  have active' (x : Nat) (used : x ∈ clique.1) :
      vertex x false ∈ control.1 ∧ vertex x true ∈ control.1 :=
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp active x used)).imp
      List.contains_iff_mem.mp List.contains_iff_mem.mp
  have cross : clique.2.all (fun e => adjacent control (vertex e.1 false) (vertex e.2 true)) = true := by
    decide +kernel
  let core (v : Nat) := c (signature n (vertex v false))
  refine clique_not_three_coloured ⟨core,?_⟩
  have direct (x y : Nat) (a : x ∈ clique.1) (b : y ∈ clique.1) (e : (x,y) ∈ clique.2) :
      core x ≠ core y := by
    have different := fit _ (active' x a).1 _ (active' y b).2 (List.all_eq_true.mp cross (x,y) e)
    simpa only [Function.comp_def,← matched_ranks n b,core] using different
  intro x hx y hy link
  exact (adjacent_iff.mp link).elim (direct x y hx hy) (fun h => (direct y x hy hx h).symm)

end CanonicalResidual.ColourApexFold.SignedPairs.Controls
