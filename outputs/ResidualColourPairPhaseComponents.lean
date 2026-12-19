import ResidualColourPairSharedParityNative

/-! Signed components can be solved with the same hub hue and independent local phases. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents

open Cslib.Logic.PL
open Erase (Pattern inspect erase)
open TwoPortProjection.Discovery (component mem_component)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

abbrev Region := Pattern × List Nat

def joint (p : Pattern) : Graph := ((erase p).1,(erase p).2 ++ table p)

def atVertex (p : Pattern) (x : Nat) : List Nat := component (joint p,x)

def regions (p : Pattern) : List (List Nat) := ((erase p).1.map (atVertex p)).dedup

def usesOnly (ns : List Nat) (r : Clause Nat) : Bool := r.all fun l => ns.contains l.1

def localFrame (q : Region) : CNF Nat := (frame q.1).filter (usesOnly q.2)

def localOff (ns : List Nat) (z : Nat → Bool) : List Nat := ns.filter fun v => !z v

def LocalModel (q : Region) (z d : Nat → Bool) : Prop :=
  (localFrame q).eval z = true ∧ (Feedback.system q.1 (localOff q.2 z)).Holds d

def LocalFeasible (q : Region) : Prop := ∃ z d : Nat → Bool,LocalModel q z d

theorem part_mem {p : Pattern} {v : Nat} (live : v ∈ (erase p).1) : atVertex p v ∈ regions p :=
  List.mem_dedup.mpr (List.mem_map_of_mem live)

theorem vertex_in_part {p : Pattern} {v : Nat} (live : v ∈ (erase p).1) : v ∈ atVertex p v :=
  mem_component.mpr ⟨live,.refl⟩

theorem same_part_of_edge {p : Pattern} {u v : Nat} (edge : (u,v) ∈ (joint p).2) :
    atVertex p u = atVertex p v :=
  TerminalCut.Ports.flood_same (Relation.ReflTransGen.single (.inl edge))

private theorem off_iff {ns : List Nat} {z : Nat → Bool} {v : Nat} :
    v ∈ localOff ns z ↔ v ∈ ns ∧ z v = false := by simp [localOff]

theorem local_frame_width (q : Region) : ∀ r ∈ localFrame q,r.length ≤ 2 :=
  fun r used => frame_width q.1 r (List.mem_filter.mp used).1

theorem off_restrict {p : Pattern} {z d : Nat → Bool} (base : (frame p).eval z = true)
    (signs : ResidualSigns p z d) (ns : List Nat) : LocalModel (p,ns) z d := by
  constructor
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    exact (CNF.eval_eq_true_iff ..).mp base c (List.mem_filter.mp used).1
  · exact (Feedback.system_exact ..).mpr ⟨fun e used u v => signs.1 e used (off_iff.mp u).2 (off_iff.mp v).2,
      fun e used u v => signs.2 e used (off_iff.mp u).2 (off_iff.mp v).2⟩

private theorem covered_row {p : Pattern} {bit : Bool} {e : Edge} (stored : row bit e ∈ frame p)
    (u : e.1 ∈ atVertex p e.1) (v : e.2 ∈ atVertex p e.1) :
    row bit e ∈ localFrame (p,atVertex p e.1) :=
  List.mem_filter.mpr ⟨stored,by simp [usesOnly,row,u,v]⟩

theorem combine {p : Pattern} (all : ∀ r ∈ regions p,LocalFeasible (p,r)) :
    ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  classical
  have witnesses (r : List Nat) (h : r ∈ regions p) :
      ∃ q : (Nat → Bool) × (Nat → Bool), LocalModel (p,r) q.1 q.2 := by
    obtain ⟨z,d,fit⟩ := all r h
    exact ⟨(z,d),fit⟩
  let models (r : List Nat) : (Nat → Bool) × (Nat → Bool) :=
    if h : r ∈ regions p then Classical.choose (witnesses r h) else (fun _ => false,fun _ => false)
  have good (r : List Nat) (used : r ∈ regions p) : LocalModel (p,r) (models r).1 (models r).2 := by
    simpa [models,used] using (Classical.choose_spec (witnesses r used))
  let z (v : Nat) := (models (atVertex p v)).1 v
  let d (v : Nat) := (models (atVertex p v)).2 v
  have join {e : Edge} (u : e.1 ∈ (erase p).1) (v : e.2 ∈ (erase p).1) (edge : e ∈ (joint p).2) :
      let r := atVertex p e.1
      LocalModel (p,r) (models r).1 (models r).2 ∧
        (e.1 ∈ r ∧ e.2 ∈ r) ∧
        (z e.1 = (models r).1 e.1 ∧ z e.2 = (models r).1 e.2) ∧
        (d e.1 = (models r).2 e.1 ∧ d e.2 = (models r).2 e.2) := by
    have same := same_part_of_edge (show (e.1,e.2) ∈ (joint p).2 from edge)
    exact ⟨good _ (part_mem u),⟨vertex_in_part u,same.symm ▸ vertex_in_part v⟩,
      ⟨rfl,by simp [z,← same]⟩,⟨rfl,by simp [d,← same]⟩⟩
  refine ⟨z,d,?_,?_,?_⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rcases List.mem_append.mp used with negative | positive
    · obtain ⟨e,edge,rfl⟩ := List.mem_map.mp negative
      obtain ⟨u,v⟩ := exterior_edge_names edge
      obtain ⟨fit,⟨inU,inV⟩,⟨eqU,eqV⟩,_⟩ := join u v (List.mem_append_left _ edge)
      have rowFit := (CNF.eval_eq_true_iff ..).mp fit.1 _ (covered_row used inU inV)
      rw [row_exact] at rowFit ⊢
      exact rowFit.imp (eqU.trans ·) (eqV.trans ·)
    · obtain ⟨e,edge,rfl⟩ := List.mem_map.mp positive
      have pair := (List.mem_filter.mp edge).1
      obtain ⟨u,v⟩ := table_names pair
      obtain ⟨fit,⟨inU,inV⟩,⟨eqU,eqV⟩,_⟩ := join u v (List.mem_append_right _ pair)
      have rowFit := (CNF.eval_eq_true_iff ..).mp fit.1 _ (covered_row used inU inV)
      rw [row_exact] at rowFit ⊢
      exact rowFit.imp (eqU.trans ·) (eqV.trans ·)
  · intro e used a b
    obtain ⟨u,v⟩ := exterior_edge_names used
    obtain ⟨fit,⟨inU,inV⟩,⟨eqU,eqV⟩,⟨signU,signV⟩⟩ := join u v (List.mem_append_left _ used)
    have diff := (Feedback.system_exact ..).mp fit.2 |>.1 e used
      (off_iff.mpr ⟨inU,eqU.symm.trans a⟩) (off_iff.mpr ⟨inV,eqV.symm.trans b⟩)
    rwa [signU,signV]
  · intro e used a b
    obtain ⟨u,v⟩ := table_names used
    obtain ⟨fit,⟨inU,inV⟩,⟨eqU,eqV⟩,⟨signU,signV⟩⟩ := join u v (List.mem_append_right _ used)
    have same := (Feedback.system_exact ..).mp fit.2 |>.2 e used
      (off_iff.mpr ⟨inU,eqU.symm.trans a⟩) (off_iff.mpr ⟨inV,eqV.symm.trans b⟩)
    rwa [signU,signV]

theorem components_exact (p : Pattern) :
    (∀ r ∈ regions p,LocalFeasible (p,r)) ↔ ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  exact ⟨combine,fun ⟨z,d,base,signs⟩ r _ => ⟨z,d,off_restrict base signs r⟩⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents
