import ResidualLinearPacketSyndromePartialCutCNF
import ResidualCNFParityEliminationContractionNative

/-! Share the component colours and offsets of a prescribed partial cut. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction

open Cslib.Logic.PL Cslib.Complexity
open Contraction (Entry Table table pins_hold)

set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

abbrev Wedge := Nat × Nat × Nat
abbrev Row := Entry × Entry × Entry
abbrev Query := Board × List Wedge

def wedgeHolds (w : Wedge) (p : Potential) : Prop :=
  edgeBit p (w.1,w.2.1) = true ∨ edgeBit p (w.1,w.2.2) = true

def Models (q : Query) : Prop :=
  ∃ p : Potential, (∀ e ∈ q.1, edgeBit p e.1 = e.2) ∧ ∀ w ∈ q.2, wedgeHolds w p

def edgeNames (e : Edge) : List Nat := [e.1,e.2]
def wedgeNames (w : Wedge) : List Nat := [w.1,w.2.1,w.2.2]

def names (q : Query) : List Nat :=
  (q.1.flatMap (fun e => edgeNames e.1)) ++ (q.2.flatMap wedgeNames)

def signature (ps : Table) (w : Wedge) : Row :=
  (Contraction.lookup ps w.1,Contraction.lookup ps w.2.1,Contraction.lookup ps w.2.2)

def signatures (q : Query) : List Row :=
  let ps := table (names q) q.1
  q.2.map (signature ps)

def colour (p : Potential) (x : Entry) : Bool := p x.1 ^^ x.2

def RowHolds (r : Row) (p : Potential) : Prop :=
  (colour p r.1 ^^ colour p r.2.1) = true ∨ (colour p r.1 ^^ colour p r.2.2) = true

theorem signature_exact (ps : Table) (w : Wedge) (p : Potential) :
    RowHolds (signature ps w) p ↔ wedgeHolds w (Contraction.expand ps p) := Iff.rfl

theorem signatures_exact {q : Query} (consistent : check q.1 = true) :
    (∃ p : Potential, ∀ r ∈ signatures q, RowHolds r p) ↔ Models q := by
  let ps := table (names q) q.1
  have covered (e : Edge × Bool) (he : e ∈ q.1) : e.1.1 ∈ names q ∧ e.1.2 ∈ names q := by
    exact ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,List.mem_cons_self⟩),
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩
  have agrees {p : Potential} (legal : ∀ e ∈ q.1, edgeBit p e.1 = e.2) (w : Wedge) (hw : w ∈ q.2) :
      Contraction.expand ps p w.1 = p w.1 ∧ Contraction.expand ps p w.2.1 = p w.2.1 ∧
        Contraction.expand ps p w.2.2 = p w.2.2 := by
    have proof := (pins_hold _ _).mpr legal
    have source {v : Nat} (h : v ∈ wedgeNames w) : v ∈ names q :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,h⟩)
    exact ⟨Contraction.expand_model proof (source (v := w.1) (by simp [wedgeNames])),
      Contraction.expand_model proof (source (v := w.2.1) (by simp [wedgeNames])),
      Contraction.expand_model proof (source (v := w.2.2) (by simp [wedgeNames]))⟩
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨p,hp⟩ := (check_exact q.1).mp consistent
    refine ⟨Contraction.expand ps a,(pins_hold _ _).mp (Contraction.expand_satisfies
      ((pins_hold _ _).mpr hp) covered a),?_⟩
    intro w hw
    exact (signature_exact ps w a).mp (ha _ (List.mem_map_of_mem hw))
  · rintro ⟨p,legal,holds⟩
    refine ⟨p,?_⟩
    intro r hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨ea,eb,ec⟩ := agrees legal w hw
    apply (signature_exact ps w p).mpr
    simpa only [wedgeHolds,edgeBit,ea,eb,ec] using holds w hw

def need (x y : Entry) : Board := [((x.1,y.1),true ^^ x.2 ^^ y.2)]

def collapse (r : Row) : Option Board :=
  let x := r.1
  let y := r.2.1
  let z := r.2.2
  if x.1 == y.1 then
    some (if x.2 ^^ y.2 then [] else need x z)
  else if x.1 == z.1 then
    some (if x.2 ^^ z.2 then [] else need x y)
  else if y.1 == z.1 then
    some (if y.2 ^^ z.2 then [] else need x y)
  else none

def collision (r : Row) : Bool :=
  (r.1.1 == r.2.1.1 || r.1.1 == r.2.2.1) || r.2.1.1 == r.2.2.1

theorem collapse_detects (r : Row) : (collapse r).isSome = collision r := by
  rcases r with ⟨x,y,z⟩
  simp only [collapse,collision]
  split <;> rename_i hxy
  · simp [hxy]
  · split <;> rename_i hxz
    · simp [hxy,hxz]
    · split <;> rename_i hyz <;> simp [hxy,hxz,hyz]

private theorem compare_colours (b c a d : Bool) :
    (((a ^^ b) ^^ (d ^^ c)) = true) ↔ (a ^^ d) = (true ^^ b ^^ c) := by
  cases b <;> cases c <;> cases a <;> cases d <;> decide

private theorem need_exact (p : Potential) (x y : Entry) :
    (∀ e ∈ need x y,edgeBit p e.1 = e.2) ↔ (colour p x ^^ colour p y) = true := by
  simp only [need,List.forall_mem_singleton,edgeBit,colour,compare_colours]

private theorem same_colour_eq {p : Potential} {x y : Entry} (same : x.1 = y.1) :
    (colour p x ^^ colour p y) = (x.2 ^^ y.2) := by
  simp only [colour,same]
  cases p y.1 <;> cases x.2 <;> cases y.2 <;> rfl

private theorem different_tail (a b c : Bool) :
    (b ^^ c) = true → (a ^^ b) = true ∨ (a ^^ c) = true := by
  cases a <;> cases b <;> cases c <;> decide

private theorem equal_of_not_xor (b c : Bool) : ¬ (b ^^ c) = true → b = c := by
  cases b <;> cases c <;> decide

private theorem shared_tail (p : Potential) {x y z : Entry} (same : y.1 = z.1) :
    RowHolds (x,y,z) p ↔
      ∀ e ∈ (if y.2 ^^ z.2 then [] else need x y), edgeBit p e.1 = e.2 := by
  simp only [RowHolds]
  by_cases offsets : (y.2 ^^ z.2) = true
  · rw [ite_eq_left offsets]
    simp only [List.not_mem_nil,false_implies,implies_true,iff_true]
    exact different_tail _ _ _ ((same_colour_eq (p := p) same).trans offsets)
  · have equal := equal_of_not_xor _ _ offsets
    have compare : colour p y = colour p z := by simp [colour,same,equal]
    rw [ite_eq_right offsets,need_exact,← compare,or_self]

theorem collapse_exact {r : Row} {out : Board} (hit : collapse r = some out) (p : Potential) :
    (∀ e ∈ out, edgeBit p e.1 = e.2) ↔ RowHolds r p := by
  rcases r with ⟨x,y,z⟩
  simp only [collapse] at hit
  split at hit <;> rename_i hxy
  · obtain rfl := Option.some.inj hit
    simp only [RowHolds,same_colour_eq (p := p) (beq_iff_eq.mp hxy)]
    split <;> rename_i h
    · simp only [h,List.not_mem_nil,false_implies,implies_true,true_or]
    · simp only [h,Bool.false_eq_true,false_or,need_exact]
  · split at hit <;> rename_i hxz
    · obtain rfl := Option.some.inj hit
      simp only [RowHolds,same_colour_eq (p := p) (beq_iff_eq.mp hxz)]
      split <;> rename_i h
      · simp only [h,List.not_mem_nil,false_implies,implies_true,or_true]
      · simp only [h,Bool.false_eq_true,or_false,need_exact]
    · split at hit <;> rename_i hyz
      · obtain rfl := Option.some.inj hit
        exact (shared_tail p (beq_iff_eq.mp hyz)).symm
      · contradiction

def forced (rs : List Row) : Board := rs.flatMap (fun r => (collapse r).getD [])
def openRows (rs : List Row) : List Row := rs.filter (fun r => (collapse r).isNone)

theorem split_exact (rs : List Row) (p : Potential) :
    (∀ r ∈ rs, RowHolds r p) ↔
      (∀ e ∈ forced rs, edgeBit p e.1 = e.2) ∧ ∀ r ∈ openRows rs, RowHolds r p := by
  constructor
  · intro holds
    refine ⟨?_,fun r hr => holds r (List.mem_filter.mp hr).1⟩
    intro e he
    obtain ⟨r,hr,atRow⟩ := List.mem_flatMap.mp he
    cases hit : collapse r with
    | none => simp [hit] at atRow
    | some ps => exact (collapse_exact hit p).mpr (holds r hr) e (by simpa [hit] using atRow)
  · rintro ⟨pins,remain⟩ r hr
    cases hit : collapse r with
    | none => exact remain r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
    | some ps =>
      apply (collapse_exact hit p).mp
      intro e he
      exact pins e (List.mem_flatMap.mpr ⟨r,hr,by simpa [hit] using he⟩)

def finish (rs : List Row) : Option Bool :=
  if check (forced rs) then
    if (openRows rs).isEmpty then some true else none
  else some false

theorem finish_exact {rs : List Row} {b : Bool} (hit : finish rs = some b) :
    b = true ↔ ∃ p : Potential, ∀ r ∈ rs, RowHolds r p := by
  unfold finish at hit
  split at hit <;> rename_i pins
  · split at hit <;> rename_i done
    · injection hit with eq
      subst b
      obtain ⟨p,hp⟩ := (check_exact _).mp pins
      have empty := List.isEmpty_iff.mp done
      exact ⟨fun _ => ⟨p,(split_exact rs p).mpr ⟨hp,by simp [empty]⟩⟩,fun _ => rfl⟩
    · contradiction
  · injection hit with eq
    subst b
    refine ⟨fun h => Bool.noConfusion h,?_⟩
    rintro ⟨p,hp⟩
    exact (pins ((check_exact _).mpr ⟨p,((split_exact rs p).mp hp).1⟩)).elim

def attempt (q : Query) : Option Bool :=
  if check q.1 then finish (signatures q) else some false

theorem attempt_exact {q : Query} {b : Bool} (hit : attempt q = some b) :
    b = true ↔ Models q := by
  unfold attempt at hit
  split at hit <;> rename_i pins
  · exact (finish_exact hit).trans (signatures_exact pins)
  · injection hit with eq
    subst b
    refine ⟨fun h => Bool.noConfusion h,?_⟩
    rintro ⟨p,hp,_⟩
    exact (pins ((check_exact _).mpr ⟨p,hp⟩)).elim

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction
