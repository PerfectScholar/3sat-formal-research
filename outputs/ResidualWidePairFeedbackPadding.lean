import ResidualWidePairUnitDenialNative

/-! Four disjoint polarity witnesses survive any restriction on at most
three variable names. The extra clauses are satisfiable by a fixed private
assignment and separated from the input by a binary name tag. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit)
open PooledUnits.TriangleFree.Padding (Shape)
open MatchingFrame.StallPadding (rows wedge_of_rows)
open LinearEncoding (support_relabel)

set_option maxHeartbeats 2250000

def home (v : Nat) : Nat := 32 * v

def start (i : Nat) : Nat := 7*i + 1

def padding : CNF Nat := (List.range 4).flatMap fun i => rows (start i)

def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ padding

theorem pad_length (f : CNF Nat) : (pad f).length = f.length + 12 := by
  have count : padding.length = 12 := by decide +kernel
  simp [pad,CNF.relabel,count]

private theorem home_inj : Function.Injective home := by
  intro u v same
  simp only [home] at same
  omega

private theorem padding_geometry : Shape padding :=
  ((PooledUnits.TriangleFree.Encoding.shapeCheck_exact _).mp (by decide +kernel)).1

private theorem row_in_band {i v : Nat} {r : Clause Nat} (hr : r ∈ rows (start i))
    (name : v ∈ support r) : start i ≤ v ∧ v ≤ start i + 6 := by
  obtain ⟨⟨w,b⟩,slot,rfl⟩ := support_mem.mp name
  simp [rows] at hr
  rcases hr with rfl | rfl | rfl <;> simp at slot <;> omega

private theorem padding_names {r : Clause Nat} (listed : r ∈ padding) {v : Nat} (used : v ∈ support r) :
    0 < v ∧ v < 32 := by
  obtain ⟨i,hi,hrow⟩ := List.mem_flatMap.mp listed
  have bound := List.mem_range.mp hi
  have ⟨lo,hi⟩ := row_in_band hrow used
  simp only [start] at lo hi
  omega

theorem pad_shape {f : CNF Nat} (shape : Shape f) : Shape (pad f) := by
  apply (shape.relabel home_inj).append padding_geometry 0
  intro r hr s hs v meet
  obtain ⟨inR,inS⟩ := Finset.mem_inter.mp meet
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at inR
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp inR
  have interval := padding_names hs inS
  simp only [home] at interval
  omega

def lift (a : Nat → Bool) (x : Nat) : Bool := if x % 32 = 0 then a (x / 32) else true

private theorem lifted_home (a : Nat → Bool) : lift a ∘ home = a := by
  funext v
  have tag : home v % 32 = 0 := by unfold home; omega
  have read : home v / 32 = v := by unfold home; omega
  simp [lift,tag,read]

theorem pad_extend_exact (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,eq,yes⟩
    have main : (f.relabel home).eval b = true :=
      (Bool.and_eq_true_iff.mp (CNF.eval_append .. ▸ yes)).1
    rwa [CNF.eval_relabel,eq] at main
  · intro yes
    refine ⟨lift a,lifted_home a,?_⟩
    have side : padding.eval (lift a) = true := by
      have sat : padding.eval (fun _ => true) = true := by decide +kernel
      rw [CNF.eval_congr (τ := fun _ => true) ?_,sat]
      intro v used
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
      have interval := padding_names hr (support_mem.mpr ⟨(v,b),hl,rfl⟩)
      have other : v % 32 ≠ 0 := by omega
      simp [lift,other]
    simpa only [pad,CNF.eval_append,CNF.eval_relabel,lifted_home a,side,Bool.and_true] using yes

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,yes⟩
    exact ⟨b ∘ home,(pad_extend_exact f _).mp ⟨b,rfl,yes⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (pad_extend_exact f a).mpr yes
    exact ⟨b,model⟩

private theorem keepRow {g : CNF Nat} {r : Clause Nat} (listed : r ∈ g) (ps : Clause Nat)
    (outside : ∀ l ∈ ps,l.1 ∉ support r) : r ∈ g.restrictList ps := by
  induction ps generalizing g with
  | nil => exact listed
  | cons l rest ih =>
    rw [CNF.restrictList_cons]
    have absent (b : Bool) : (l.1,b) ∉ r := fun yes =>
      outside l List.mem_cons_self (support_mem.mpr ⟨(l.1,b),yes,rfl⟩)
    have kept : r ∈ g.restrict l.1 l.2 := by
      refine CNF.mem_restrict.mpr ⟨r,listed,absent l.2,?_⟩
      exact List.filter_eq_self.mpr fun x used => decide_eq_true
        (fun eq => absent (!l.2) (eq ▸ used))
    exact ih kept (fun k hk => outside k (List.mem_cons_of_mem _ hk))

theorem surviving_rows (f : CNF Nat) (ps : Clause Nat) (budget : ps.length ≤ 3) :
    ∃ i < 4,rows (start i) ⊆ wideRows ((pad f).restrictList ps) := by
  classical
  let used := (ps.map fun l : Lit => (l.1-1)/7).toFinset
  have bound : used.card ≤ 3 := (List.toFinset_card_le _).trans (by simpa using budget)
  have reserve : ∃ i < 4,i ∉ used := by
    by_contra! missing
    have cover : Finset.range 4 ⊆ used := fun i hi => missing i (Finset.mem_range.mp hi)
    have tooMany := (Finset.card_le_card cover).trans bound
    simp at tooMany
  obtain ⟨i,hi,available⟩ := reserve
  refine ⟨i,hi,fun r inGroup => ?_⟩
  have withinPad : r ∈ padding := List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,inGroup⟩
  have listed : r ∈ pad f := List.mem_append_right _ withinPad
  have intact : r ∈ (pad f).restrictList ps := keepRow listed ps (fun l hl overlap => by
    have ⟨lo,hi⟩ := row_in_band inGroup overlap
    have label : (l.1-1)/7 = i := by simp only [start] at lo hi; omega
    exact available (List.mem_toFinset.mpr (label ▸ List.mem_map_of_mem hl)))
  have width := padding_geometry.1.1 r withinPad
  exact List.mem_filter.mpr ⟨intact,decide_eq_true (by rw [width.1]; decide)⟩

theorem wedge_survives (f : CNF Nat) {ps : Clause Nat} (budget : ps.length ≤ 3) :
    Bare.OppositeWedge (wideRows ((pad f).restrictList ps)) := by
  obtain ⟨i,_,kept⟩ := surviving_rows f ps budget
  exact wedge_of_rows kept

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

