import ResidualAffineSignalExteriorSupportCliqueCoreNative
import ResidualAffineSignalExteriorSupportCliqueCoreLower
import ResidualBinaryFrameSelectorHardness

/-! Translate a legal clause into positive requests on its two signed
choices. The binary exterior only prohibits both choices of one coordinate. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding

open Cslib Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open Lower (rail rail_coordinate rail_distinct)
open Triangle (Edges Positive adjacent_models)
open CanonicalResidual.ConflictTransversal (Meets)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact legalize_valid)

set_option maxRecDepth 7800
set_option maxHeartbeats 5700000

def real (x : Nat) : Nat := 2*x
def pad (j : Nat) : Nat := 2*j+1

def keys (cap : Nat) (f : CNF Nat) : Names := f.vars.dedup.map real ++ (List.range (cap+3)).map pad

def denial (i : Nat) : Clause Nat := [(rail i false,false),(rail i true,false)]
def board (ns : Names) : CNF Nat := ns.map denial

def chooseEither (i : Nat) : Names := [rail i false,rail i true,rail i true]
def demandOf (l : Literal Nat) : Nat := rail (real l.1) l.2

def widen (xs : Names) : Names :=
  let x := xs.headD 0
  let y := xs.tail.headD x
  [x,y,xs.tail.tail.headD y]

def demands (cap : Nat) (f : CNF Nat) : Demands := (keys cap f).map chooseEither ++ f.map (fun row => widen (row.map demandOf))
def prepare (cap : Nat) (f : CNF Nat) : Source := (board (keys cap f),demands cap f)

def positiveClause (xs : Names) : Clause Nat := xs.map fun x => (x,true)
def render (q : Source) : CNF Nat := q.1 ++ q.2.map positiveClause
def encode (cap : Nat) (f : CNF Nat) : CNF Nat := render (prepare cap (legalize f))

def Legal (f : CNF Nat) : Prop := ∀ r ∈ f,0 < r.length ∧ r.length ≤ 3

theorem widen_mem {xs : Names} (positive : 0 < xs.length) (short : xs.length ≤ 3) (v : Nat) : v ∈ widen xs ↔ v ∈ xs := by
  rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  · simp at positive
  · simp [widen]
  · simp [widen]
  · simp [widen]
  · simp only [List.length_cons] at short
    omega

theorem legal_key {cap : Nat} {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (used : r ∈ f) (here : l ∈ r) :
    real l.1 ∈ keys cap f := by
  apply List.mem_append_left
  exact List.mem_map_of_mem (List.mem_dedup.mpr (CNF.mem_vars.mpr ⟨r,used,l.2,here⟩))

theorem pad_key {cap j : Nat} {f : CNF Nat} (bounded : j < cap+3) : pad j ∈ keys cap f :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr bounded))

theorem band_present {cap : Nat} {f : CNF Nat} {i : Nat} (used : i ∈ keys cap f) : chooseEither i ∈ demands cap f :=
  List.mem_append_left _ (List.mem_map_of_mem used)

theorem rail_in_band (i : Nat) (b : Bool) : rail i b ∈ chooseEither i := by cases b <;> simp [chooseEither]

theorem band_mem {i x : Nat} (hx : x ∈ chooseEither i) : ∃ b : Bool,x = rail i b := by
  simp only [chooseEither,List.mem_cons,List.not_mem_nil,or_false] at hx
  exact hx.elim (fun eq => ⟨false,eq⟩) (fun eq => ⟨true,eq.elim id id⟩)

theorem board_binary (ns : Names) : ProjectedPins.Binary (board ns) := by
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  exact Nat.le_refl 2

theorem board_exact (ns : Names) (a : Nat → Bool) : (board ns).eval a = true ↔
    ∀ i ∈ ns,¬ (a (rail i false) = true ∧ a (rail i true) = true) := by
  rw [board,CNF.eval_eq_true_iff]
  simp only [List.forall_mem_map]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases h : a (rail i false) <;> cases j : a (rail i true) <;>
    simp [denial,Clause.eval_cons,Literal.eval,h,j]

theorem board_live (ns : Names) : (board ns).Satisfiable :=
  ⟨fun _ => false,(board_exact _ _).mpr (by simp)⟩

theorem board_singleton (ns : Names) (x : Nat) : Positive (board ns) [x] := by
  let a := fun v : Nat => v == x
  refine ⟨a,(board_exact _ _).mpr ?_,by simp [a]⟩
  rintro i _ ⟨left,right⟩
  exact rail_distinct i ((beq_iff_eq.mp left).trans (beq_iff_eq.mp right).symm)

theorem demand_port {cap : Nat} {f : CNF Nat} (legal : Legal f) {x : Nat} :
    x ∈ (demands cap f).flatten ↔ ∃ i ∈ keys cap f, ∃ b : Bool,x = rail i b := by
  constructor
  · intro used
    obtain ⟨row,seen,inside⟩ := List.mem_flatten.mp used
    rcases List.mem_append.mp seen with band | original
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp band
      exact ⟨i,hi,band_mem inside⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp original
      obtain ⟨lo,hi⟩ := legal r hr
      have mem : x ∈ r.map demandOf := (widen_mem (by simpa) (by simpa) x).mp inside
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mem
      exact ⟨real l.1,legal_key hr hl,l.2,rfl⟩
  · rintro ⟨i,hi,b,rfl⟩
    exact List.mem_flatten.mpr ⟨chooseEither i,band_present hi,rail_in_band i b⟩

theorem viable_port {cap : Nat} {f : CNF Nat} (legal : Legal f) {x : Nat} :
    x ∈ viable (prepare cap f) ↔ ∃ i ∈ keys cap f, ∃ b : Bool,x = rail i b := by
  rw [mem_viable (board_binary (keys cap f))]
  change x ∈ (demands cap f).flatten ∧ Positive (board (keys cap f)) [x] ↔ _
  exact ⟨fun h => (demand_port legal).mp h.1,fun h => ⟨(demand_port legal).mpr h,board_singleton _ _⟩⟩

private theorem matches_at {x i : Nat} {b : Bool} (hx : x = rail i b) : x / 2 = i := by rw [hx,rail_coordinate]

theorem adjacent_iff_owner {cap : Nat} {f : CNF Nat} (legal : Legal f) {x y : Nat}
    (hx : x ∈ viable (prepare cap f)) (hy : y ∈ viable (prepare cap f)) :
    adjacent (graph (prepare cap f)).1 x y = true ↔ x/2 ≠ y/2 := by
  constructor
  · intro members same
    obtain ⟨_,_,distinct,a,model,bx,by_⟩ := (adjacent_models (board_binary (keys cap f))).mp members
    obtain ⟨i,hi,b,ex⟩ := (viable_port legal).mp hx
    obtain ⟨j,_,c,ey⟩ := (viable_port legal).mp hy
    have eq : i = j := (matches_at ex).symm.trans (same.trans (matches_at ey))
    subst j
    rw [ex] at bx distinct
    rw [ey] at by_ distinct
    have off := (board_exact _ _).mp model i hi
    cases b <;> cases c
    · exact distinct rfl
    · exact off ⟨bx,by_⟩
    · exact off ⟨by_,bx⟩
    · exact distinct rfl
  · intro separated
    have distinct : x ≠ y := fun eq => separated (congrArg (· / 2) eq)
    let a := fun v : Nat => (v == x) || (v == y)
    have model : (board (keys cap f)).eval a = true := by
      apply (board_exact _ _).mpr
      rintro i _ ⟨left,right⟩
      simp only [a,Bool.or_eq_true,beq_iff_eq] at left right
      rcases left with left | left <;> rcases right with right | right
      · exact rail_distinct i (left.trans right.symm)
      · exact separated ((matches_at left.symm).trans (matches_at right.symm).symm)
      · exact separated ((matches_at right.symm).trans (matches_at left.symm).symm)
      · exact rail_distinct i (left.trans right.symm)
    exact (adjacent_models (board_binary (keys cap f))).mpr ⟨hx,hy,distinct,a,model,by simp [a],by simp [a]⟩

private def valueAt (a : Nat → Bool) (j : Nat) : Bool := if j % 2 = 0 then a (j/2) else false
private def extend (a : Nat → Bool) (x : Nat) : Bool := (x % 2 == 1) == valueAt a (x/2)

private theorem extend_rail (a : Nat → Bool) (j : Nat) (b : Bool) : extend a (rail j b) = (b == valueAt a j) := by
  have send : ((rail j b) % 2 == 1) = b := by cases b <;> simp [rail]
  simp only [extend,send,rail_coordinate]

private theorem valueAt_real (a : Nat → Bool) (x : Nat) : valueAt a (real x) = a x := by
  have h : (2*x)/2 = x := by omega
  simp [valueAt,real,h]

theorem prepare_exact (cap : Nat) {f : CNF Nat} (legal : Legal f) : realizes (prepare cap f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model,hits⟩
    let decoded := fun x => a (rail (real x) true)
    refine ⟨decoded,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro row used
    obtain ⟨lo,hi⟩ := legal row used
    have present : widen (row.map demandOf) ∈ demands cap f := List.mem_append_right _ (List.mem_map_of_mem used)
    obtain ⟨x,seen,yes⟩ := hits _ present
    have mem : x ∈ row.map demandOf := (widen_mem (by simpa) (by simpa) x).mp seen
    obtain ⟨⟨v,b⟩,hl,rfl⟩ := List.mem_map.mp mem
    refine (Clause.eval_eq_true_iff ..).mpr ⟨(v,b),hl,?_⟩
    cases b with
    | true => exact yes
    | false =>
      have no := (board_exact _ _).mp model (real v) (legal_key used hl)
      exact Bool.eq_false_iff.mpr (fun positive => no ⟨yes,positive⟩)
  · rintro ⟨a,valid⟩
    refine ⟨extend a,(board_exact _ _).mpr ?_,?_⟩
    · intro i _
      rw [extend_rail,extend_rail]
      cases valueAt a i <;> decide
    · intro row used
      rcases List.mem_append.mp used with padding | original
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp padding
        exact ⟨rail i (valueAt a i),rail_in_band _ _,by simp [extend_rail]⟩
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp original
        obtain ⟨lo,hi⟩ := legal r hr
        obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid r hr)
        exact ⟨demandOf l,(widen_mem (by simpa) (by simpa) _).mpr (List.mem_map_of_mem hl),by simp [demandOf,extend_rail,valueAt_real,yes]⟩

theorem rendered_recognizes (cap : Nat) (f : CNF Nat) : Entry.recognize (render (prepare cap f)) = some (prepare cap f) := by
  have shorts (r : Clause Nat) (hr : r ∈ board (keys cap f)) : Entry.short r = true := decide_eq_true (board_binary _ r hr)
  have width (xs : Names) (h : xs ∈ demands cap f) : xs.length = 3 := by
    rcases List.mem_append.mp h with band | body
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp band
      rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp body
      rfl
  have long (r : Clause Nat) (hr : r ∈ (demands cap f).map positiveClause) : Entry.short r = false := by
    obtain ⟨xs,used,rfl⟩ := List.mem_map.mp hr
    simp [Entry.short,positiveClause,width xs used]
  have shortKeep : (board (keys cap f)).filter Entry.short = board (keys cap f) := by
    simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) shorts
  have wideKeep : ((demands cap f).map positiveClause).filter (fun r => !Entry.short r) = (demands cap f).map positiveClause := by
    simpa only [List.filter_true] using List.filter_congr (q := fun _ => true) (fun r hr => by simp [long r hr])
  have shortDrop : ((demands cap f).map positiveClause).filter Entry.short = [] := by
    simpa only [List.filter_false] using List.filter_congr (q := fun _ => false) long
  have wideDrop : (board (keys cap f)).filter (fun r => !Entry.short r) = [] := by
    simpa only [List.filter_false] using List.filter_congr (q := fun _ => false) (fun r hr => by simp [shorts r hr])
  unfold render prepare
  simp only [Entry.recognize,Entry.wide,List.filter_append,shortKeep,wideKeep,shortDrop,wideDrop,List.nil_append,List.append_nil]
  simp [Entry.positive,positiveClause,List.all_map,List.map_map,Function.comp_def]

theorem encode_exact (cap : Nat) (f : CNF Nat) : (encode cap f).Satisfiable ↔ f ∈ ThreeSAT := by
  have source := (prepare_exact cap (legalize_valid f)).trans (legalize_exact f)
  exact (exists_congr (Entry.recognize_exact (rendered_recognizes cap (legalize f)))).trans source

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel.Core.Encoding
