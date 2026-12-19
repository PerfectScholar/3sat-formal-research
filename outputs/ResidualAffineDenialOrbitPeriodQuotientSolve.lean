
import ResidualAffineDenialOrbitPeriodQuotientNative
import ResidualAffineDenialOrbitConditionalOverlapNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Eqn Equations encEqn encSystem)
open AffineCoverLeaf (Query Denials SAT)
open AffineRelativeBasis (holds_append)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

def render (t : Table) : Denials := t.2.map (TwoKernels.pinned t.1)

def reduced (q : Query) : Query :=
  (q.1,(OrderedOverlap.compileBanks q).flatMap fun bank => render (compress bank))

theorem render_exact {t : Table} (good : Good t) (a : Assignment) :
    (∃ d ∈ render t, d.Holds a) ↔ signature t.1 a ∈ t.2 := by
  constructor
  · rintro ⟨d,hd,fit⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    exact ((TwoKernels.pinned_exact (good.2 w hw) a).mp fit).symm ▸ hw
  · intro inside
    exact ⟨_,List.mem_map_of_mem inside,(TwoKernels.pinned_exact (good.2 _ inside) a).mpr rfl⟩

theorem reduced_exact (q : Query) (a : Assignment) (base : q.1.Holds a) :
    (∃ d ∈ (reduced q).2, d.Holds a) ↔ ∃ d ∈ q.2, d.Holds a := by
  have good (t : Table) (ht : t ∈ OrderedOverlap.compileBanks q) : Good t :=
    let h := OrderedOverlap.bank_shape ⟨a,base⟩ ht
    ⟨h.1,fun w hw => (h.2 w hw).1⟩
  rw [← OrderedOverlap.banks_models base]
  constructor
  · rintro ⟨d,hd,fit⟩
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hd
    exact ⟨t,ht,(compress_exact (good t ht) a).mp ((render_exact (compress_good t) a).mp ⟨d,h,fit⟩)⟩
  · rintro ⟨t,ht,bad⟩
    obtain ⟨d,hd,fit⟩ := (render_exact (compress_good t) a).mpr ((compress_exact (good t ht) a).mpr bad)
    exact ⟨d,List.mem_flatMap.mpr ⟨t,ht,hd⟩,fit⟩

theorem reduced_sat (q : Query) : SAT (reduced q) ↔ SAT q := by
  apply exists_congr
  intro a
  change (q.1.Holds a ∧ ∀ d ∈ (reduced q).2, ¬ d.Holds a) ↔
    (q.1.Holds a ∧ ∀ d ∈ q.2, ¬ d.Holds a)
  apply and_congr_right
  intro fit
  constructor
  · intro accept d hd bad
    obtain ⟨e,he,hit⟩ := (reduced_exact q a fit).mpr ⟨d,hd,bad⟩
    exact accept e he hit
  · intro accept d hd bad
    obtain ⟨e,he,hit⟩ := (reduced_exact q a fit).mp ⟨d,hd,bad⟩
    exact accept e he hit

def learned (d : Equations) : Eqn := AffineWidthTwo.negate (d.headD ⟨[],false⟩)

theorem learned_exact {d : Equations} (small : d.length ≤ 1) (a : Assignment) :
    (learned d).Holds a ↔ ¬ d.Holds a := by
  cases d with
  | nil => simp [learned,AffineWidthTwo.negate,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]
  | cons e rest =>
    have empty : rest = [] := by simpa using small
    subst rest
    simp only [learned,List.headD_cons,AffineSystem.Holds,List.forall_mem_singleton,AffineWidthTwo.negate,
      AffineEquation.Holds]
    cases (e.vars.map a).sum <;> cases e.rhs <;> simp

def terminal (q : Query) : Option Bool :=
  if q.2.all (fun d => d.length ≤ 1) then some (XORSAT.solve (q.1 ++ q.2.map learned))
  else none

theorem terminal_exact {q : Query} {b : Bool} (ok : terminal q = some b) : b = true ↔ SAT q := by
  unfold terminal at ok
  split at ok
  · rename_i eligible
    obtain rfl := (Option.some.inj ok).symm
    rw [XORSAT.solve_eq_true_iff]
    apply exists_congr
    intro a
    rw [holds_append]
    change (q.1.Holds a ∧ AffineSystem.Holds (q.2.map learned) a) ↔ _
    apply and_congr_right
    intro _
    simp only [AffineSystem.Holds,List.forall_mem_map]
    exact forall₂_congr fun d hd => learned_exact
      (of_decide_eq_true (List.all_eq_true.mp eligible _ hd)) a
  · contradiction

def onReduced (q : Query) : Option Bool :=
  (terminal q).orElse fun _ => ConditionalOverlap.finish q

def run (q : Query) : Option Bool :=
  let next := reduced q
  if next.2.length < q.2.length then onReduced next else none

theorem onReduced_exact {q : Query} {b : Bool} (hit : onReduced q = some b) : b = true ↔ SAT q := by
  cases choice : terminal q with
  | none => exact ConditionalOverlap.finish_exact (by simpa only [onReduced,choice,Option.orElse_none] using hit)
  | some v => exact terminal_exact (choice.trans (by simpa only [onReduced,choice,Option.orElse_some] using hit))

theorem run_exact {q : Query} {b : Bool} (hit : run q = some b) : b = true ↔ SAT q := by
  unfold run at hit
  dsimp only at hit
  split at hit
  · exact (onReduced_exact hit).trans (reduced_sat q)
  · contradiction

def finish (q : Query) : Option Bool := (run q).orElse fun _ => ConditionalOverlap.finish q

theorem finish_exact {q : Query} {b : Bool} (hit : finish q = some b) : b = true ↔ SAT q := by
  cases own : run q with
  | none => exact ConditionalOverlap.finish_exact (by simpa only [finish,own,Option.orElse_none] using hit)
  | some v => exact run_exact (own.trans (by simpa only [finish,own,Option.orElse_some] using hit))

theorem finish_retains {q : Query} {b : Bool} (old : ConditionalOverlap.finish q = some b) :
    finish q = some b := by
  cases own : run q with
  | none => simp [finish,own,old]
  | some v =>
    have eq : v = b := Bool.eq_iff_iff.mpr ((run_exact own).trans (ConditionalOverlap.finish_exact old).symm)
    simp [finish,own,eq]

private abbrev G := encSystem
private abbrev D := encList G
private abbrev E := encEqn
private abbrev W := encBits
private abbrev T := encTable
private abbrev TL := encList T
private abbrev Q := encPair G D
private abbrev B := encBool
private abbrev O := encOption B

theorem render_poly : ComputableInPolyTime render T D :=
  mapWithInput (f := fun (t : Table) w => TwoKernels.pinned t.1 w)
    (snd G (encList W)) (TwoKernels.pinned_poly.comp ((fst T W).fst'.prod (snd T W)))

attribute [local irreducible] render compress OrderedOverlap.compileBanks in
theorem reduced_poly : ComputableInPolyTime reduced Q Q := by
  let compiler := (flatMapWithInput (f := fun (_ : Query) t => render (compress t))
    OrderedOverlap.compileBanks_poly ((render_poly.comp compress_poly).comp (snd Q T)))
  exact (fst G D).prod compiler

private theorem learned_poly : ComputableInPolyTime learned G E := by
  have first : ComputableInPolyTime (fun d : Equations => d.headD ⟨[],false⟩) (encList E) E :=
    headD (encA := E) ⟨[],false⟩
  exact AffineWidthTwo.negate_poly.comp first

attribute [local irreducible] learned in
theorem terminal_poly : ComputableInPolyTime terminal Q O := by
  let rows := snd G D
  let test := allWithInput (test := fun (_ : Query) d => d.length ≤ 1)
    rows (unary_le' ((length_list E).comp (snd Q G)) (const 1))
  let base := listAppend' (fst G D) ((map learned_poly).comp rows)
  exact test.ite ((optionSome B).comp (XORSAT.computableInPolyTime_solve.comp base)) (const none)

private theorem orElse_poly {a b : Query → Option Bool}
    (p : ComputableInPolyTime a Q O) (r : ComputableInPolyTime b Q O) :
    ComputableInPolyTime (fun q => (a q).orElse fun _ => b q) Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b)
    p r ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun x => by cases a x <;> rfl

attribute [local irreducible] terminal ConditionalOverlap.finish in
theorem onReduced_poly : ComputableInPolyTime onReduced Q O :=
  orElse_poly terminal_poly ConditionalOverlap.finish_poly

attribute [local irreducible] reduced onReduced in
theorem run_poly : ComputableInPolyTime run Q O := by
  let old := fst Q Q
  let next := snd Q Q
  let cnt := (length_list G).comp (snd G D)
  let changed := unary_lt' (cnt.comp next) (cnt.comp old)
  exact ((changed.ite (onReduced_poly.comp next) (const none)).comp ((id' (encIn := Q)).prod reduced_poly)).of_enc_eq
    (fun q => by simp only [run,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] run ConditionalOverlap.finish in
theorem finish_poly : ComputableInPolyTime finish Q O :=
  orElse_poly run_poly ConditionalOverlap.finish_poly

#print axioms reduced_exact
#print axioms terminal_exact
#print axioms run_exact
#print axioms finish_exact
#print axioms finish_retains
#print axioms reduced_poly
#print axioms finish_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient
