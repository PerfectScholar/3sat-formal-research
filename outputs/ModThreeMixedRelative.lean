import ModThreeMixedSplit
import ResidualBinaryFrameSharedProjection

/-! Project one shared binary implication table to the variables read by each split.
The local hull is computed after intersecting each bank with this projection. -/
namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative

open Cslib.Logic.PL
open PairMasks (seed)
open CoordinateMasks (coordinates)
open Signatures (Trace trace prepare prepare_exact)
open GuardedCoreProjection (Projects)
open BinaryBankHull (Banks Models names)
open BoundaryStates (Fits MajorityClosed PairTests)
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact)
open PinSummary.ExteriorScope

abbrev Oracle := GuardImplicationTable.Oracle

def project (o : Oracle) (ports : List Nat) : CNF Nat :=
  (BinaryCoreSummary.catalog ports).filter (clauseCheck o)

theorem project_row {o : Oracle} {ports : List Nat} {r : Clause Nat} (has : r ∈ project o ports) :
    r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ports :=
  (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp has).1

theorem project_length (o : Oracle) (ports : List Nat) :
    (project o ports).length ≤ 1 + 2 * ports.length + 4 * ports.length ^ 2 := by
  unfold project
  rw [← BinaryCoreSummary.catalog_length]
  exact List.length_filter_le _ _

private theorem denial {q : Clause Nat} {a : Nat → Bool} :
    Clause.eval a (q.map Std.Sat.Literal.negate) = false ↔ Fits a q := by
  simp only [Clause.eval_eq_false_iff,Fits,List.forall_mem_map]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  change a l.1 = !(!l.2) ↔ a l.1 = l.2
  rw [Bool.not_not]

theorem project_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (ports : List Nat) (a : Nat → Bool) :
    (project (GuardImplicationTable.build g) ports).eval a = true ↔ Projects g ports a := by
  constructor
  · intro model
    let pins : Clause Nat := ports.map fun v => (v,a v)
    have onPort {l : Literal Nat} (used : l ∈ pins) : l.1 ∈ ports ∧ a l.1 = l.2 := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact ⟨hv,rfl⟩
    have tests : PairTests (fun b => g.eval b = true) pins := by
      intro q small sub
      by_contra absent
      let r : Clause Nat := q.map Std.Sat.Literal.negate
      have short : r.length ≤ 2 := by simpa [r] using small
      have named : ∀ t ∈ r,t.1 ∈ ports := by
        intro t used
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
        exact (onPort (sub l hl)).1
      have forced : clauseCheck (GuardImplicationTable.build g) r = true :=
        (clauseCheck_exact thin r short).mpr fun b hb => by
          cases eq : r.eval b
          · exact (absent ⟨b,hb,denial.mp eq⟩).elim
          · rfl
      have used : r ∈ project (GuardImplicationTable.build g) ports :=
        List.mem_filter.mpr ⟨(BinaryCoreSummary.catalog_spec _ _).mpr ⟨short,named⟩,forced⟩
      have off : r.eval a = false := denial.mpr fun l hl => (onPort (sub l hl)).2
      exact Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp model r used))
    obtain ⟨b,hb,fit⟩ := BoundaryStates.extendFromPairTests _
      (BinaryCoreSummary.widthTwo_majority g thin) pins tests
    exact ⟨b,hb,fun v hv => fit (v,a v) (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩
  · rintro ⟨b,hb,same⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have facts := project_row used
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp
      ((clauseCheck_exact thin r facts.1).mp (List.mem_filter.mp used).2 b hb)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simpa only [Literal.eval,same l.1 (facts.2 l hl)] using yes⟩

def frame (o : Oracle) (fs : Banks) : Banks :=
  let visible := project o (names fs)
  fs.map (fun f => visible ++ f)

theorem frame_width (o : Oracle) {fs : Banks} (width : ∀ f ∈ fs,∀ d ∈ f,d.length ≤ 2) :
    ∀ f ∈ frame o fs,∀ d ∈ f,d.length ≤ 2 := by
  intro f hf d hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp hd with visible | localRow
  · exact (project_row visible).1
  · exact width b hb d localRow

theorem frame_names {o : Oracle} {fs : Banks} {v : Nat} (used : v ∈ names (frame o fs)) :
    v ∈ names fs := by
  obtain ⟨r,hr,l,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  obtain ⟨f,hf,h⟩ := List.mem_flatten.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
  rcases List.mem_append.mp h with visible | localRow
  · exact (project_row visible).2 _ hl
  · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_flatten.mpr ⟨b,hb,localRow⟩,l,hl⟩)

theorem frame_models (o : Oracle) (fs : Banks) (a : Nat → Bool) :
    Models (frame o fs) a ↔ (project o (names fs)).eval a = true ∧ Models fs a := by
  constructor
  · rintro ⟨f,hf,yes⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    rw [CNF.eval_append,Bool.and_eq_true] at yes
    exact ⟨yes.1,b,hb,yes.2⟩
  · rintro ⟨p,b,hb,yes⟩
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,by rw [CNF.eval_append,p,yes]; rfl⟩

def RelativeModels (g : CNF Nat) (fs : Banks) (a : Nat → Bool) : Prop :=
  ∃ b, g.eval b = true ∧ Models fs b ∧ GuardedCoreProjection.Agree (names fs) b a

theorem frame_exact {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2) (fs : Banks) (a : Nat → Bool) :
    Models (frame (GuardImplicationTable.build g) fs) a ↔ RelativeModels g fs a := by
  rw [frame_models,project_exact thin]
  constructor
  · rintro ⟨⟨b,hb,agree⟩,yes⟩
    exact ⟨b,hb,(BinaryBankHull.agrees_on_names agree).mpr yes,agree⟩
  · rintro ⟨b,hb,yes,agree⟩
    exact ⟨⟨b,hb,agree⟩,(BinaryBankHull.agrees_on_names agree).mp yes⟩

def plan (o : Oracle) (base : System) (c : Clause Nat) : Option (CNF Nat) :=
  if Split.ready base c then BinaryBankHull.summary (frame o (Split.banks base c)) else none

theorem plan_iff {g : CNF Nat} {base : System} {c : Clause Nat} (thin : ∀ r ∈ g,r.length ≤ 2)
    (ready : Split.ready base c = true) :
    (∃ out, plan (GuardImplicationTable.build g) base c = some out) ↔
      MajorityClosed (RelativeModels g (Split.banks base c)) := by
  have len : (frame (GuardImplicationTable.build g) (Split.banks base c)).length ≤ 4 := by
    simpa only [frame,List.length_map] using Split.banks_size ready
  have closed := BinaryBankHull.exactCheck_iff_majority len
    (frame_width _ (Split.banks_width base c))
  have same : Models (frame (GuardImplicationTable.build g) (Split.banks base c)) =
      RelativeModels g (Split.banks base c) := funext fun a => propext (frame_exact thin _ a)
  have found : (∃ out, plan (GuardImplicationTable.build g) base c = some out) ↔
      BinaryBankHull.exactCheck (frame (GuardImplicationTable.build g) (Split.banks base c)) = true := by
    cases h : BinaryBankHull.exactCheck (frame (GuardImplicationTable.build g) (Split.banks base c)) <;>
      simp only [plan,ready,ite_true,BinaryBankHull.summary,h,Bool.false_eq_true,ite_false,
        reduceCtorEq,exists_false,Option.some.injEq,exists_eq']
  exact found.trans (closed.trans (by rw [same]))

theorem plan_exact {g : CNF Nat} {base : System} {c : Clause Nat} {out : CNF Nat}
    (thin : ∀ r ∈ g,r.length ≤ 2) (hit : plan (GuardImplicationTable.build g) base c = some out)
    (a : Nat → Bool) : out.eval a = true ↔ RelativeModels g (Split.banks base c) a := by
  unfold plan at hit
  split at hit
  · rename_i ok
    have len : (frame (GuardImplicationTable.build g) (Split.banks base c)).length ≤ 4 := by
      simpa only [frame,List.length_map] using Split.banks_size ok
    exact ((BinaryBankHull.summary_exact len (frame_width _ (Split.banks_width base c)) hit).2.1 a).trans
      (frame_exact thin _ a)
  · contradiction

theorem plan_scope {o : Oracle} {base : System} {c : Clause Nat} {out : CNF Nat}
    (hit : plan o base c = some out) : ∀ d ∈ out,d.length ≤ 2 ∧ ∀ l ∈ d,l.1 ∈ names (Split.banks base c) := by
  unfold plan at hit
  split at hit
  · unfold BinaryBankHull.summary at hit
    split at hit
    · cases hit
      intro d hd
      have hh := (BinaryBankHull.compact_sublist _).subset hd
      have facts := BinaryBankHull.mem_catalogue.mp (List.mem_filter.mp hh).1
      exact ⟨facts.1,fun l hl => frame_names (facts.2 l hl)⟩
    · contradiction
  · contradiction

theorem plan_iff_aux {g : CNF Nat} {base : System} {c : Clause Nat} (thin : ∀ r ∈ g,r.length ≤ 2)
    (ready : Split.ready base c = true) :
    (∃ out, plan (GuardImplicationTable.build g) base c = some out) ↔
      ∃ q : CNF Nat,(∀ r ∈ q,r.length ≤ 2) ∧ ∀ a : Nat → Bool,
        Projects q (names (Split.banks base c)) a ↔ RelativeModels g (Split.banks base c) a := by
  constructor
  · rintro ⟨out,hit⟩
    have scope := plan_scope hit
    refine ⟨out,fun d hd => (scope d hd).1,fun a => ?_⟩
    rw [← plan_exact thin hit a]
    constructor
    · rintro ⟨b,hb,agree⟩
      have same : out.eval b = out.eval a := by
        apply CNF.eval_congr
        intro v hv
        obtain ⟨d,hd,sign,hl⟩ := CNF.mem_vars.mp hv
        exact agree v ((scope d hd).2 (v,sign) hl)
      exact same ▸ hb
    · exact fun yes => ⟨a,yes,fun _ _ => rfl⟩
  · rintro ⟨q,w,exactly⟩
    apply (plan_iff thin ready).mpr
    intro a b d ha hb hd
    exact (exactly _).mp (BinaryCoreSummary.projected_majority q (names (Split.banks base c)) w
      a b d ((exactly _).mpr ha) ((exactly _).mpr hb) ((exactly _).mpr hd))

def compile (n : Nat) (o : Oracle) (base : System) (c : Clause Nat) : System :=
  (plan o base c).elim (Split.compile n base c) (fun f => f.map (PairMasks.Bucket.Sweep.row n))

def forms (n : Nat) (base : System) (f : CNF Nat) : System :=
  let o := GuardImplicationTable.build (PairMasks.Contract.core base)
  base ++ f.flatMap (compile n o base)

theorem compile_width (n : Nat) (o : Oracle) (base : System) (c : Clause Nat)
    (plain : (clause n base c).coeffs.length = n) : Width n (compile n o base c) := by
  unfold compile
  cases h : plan o base c with
  | none =>
    simp only [Option.elim_none,Split.compile]
    cases Split.plan base c with
    | none => simpa only [Option.elim_none,Width,List.forall_mem_singleton] using plain
    | some g => simpa only [Option.elim_some,Width,List.forall_mem_map] using fun d (_ : d ∈ g) =>
        PairMasks.Bucket.Sweep.row_width n d
  | some g => simpa only [Option.elim_some,Width,List.forall_mem_map] using fun d (_ : d ∈ g) =>
      PairMasks.Bucket.Sweep.row_width n d

theorem forms_width (n : Nat) (sys : System) (f : CNF Nat) :
    Width n (forms n (coordinates n (trace n sys)) f) := by
  let base := coordinates n (trace n sys)
  intro r hr
  change r ∈ base ++ f.flatMap (compile n (GuardImplicationTable.build (PairMasks.Contract.core base)) base) at hr
  rcases List.mem_append.mp hr with known | new
  · exact PairMasks.coordinate_width n sys r known
  · obtain ⟨c,hc,used⟩ := List.mem_flatMap.mp new
    exact compile_width n _ base c (ModThreeDense.MixedMasks.forms_width n sys f _
      (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))) r used

theorem forms_exact {n : Nat} {base : System} (w : Width n base) (f : CNF Nat) (a : Nat → Bool) :
    (∀ r ∈ forms n base f,value r (seed n a) ≠ 2) ↔
      ∀ r ∈ Split.forms n base f,value r (seed n a) ≠ 2 := by
  let g := PairMasks.Contract.core base
  let o := GuardImplicationTable.build g
  simp only [forms,Split.forms,List.forall_mem_append,List.forall_mem_flatMap]
  apply and_congr_right
  intro guards
  apply forall₂_congr
  intro c _
  change (∀ r ∈ compile n o base c,value r (seed n a) ≠ 2) ↔
    ∀ r ∈ Split.compile n base c,value r (seed n a) ≠ 2
  cases hit : plan o base c with
  | none => simp only [compile,hit,Option.elim_none]
  | some out =>
    have ok : Split.ready base c = true := by
      unfold plan at hit
      split at hit
      · assumption
      · contradiction
    have meaning := plan_exact (PairMasks.Contract.core_width base) hit a
    have coreYes : g.eval a = true := PairMasks.Contract.core_model w guards
    have model : RelativeModels g (Split.banks base c) a ↔ Models (Split.banks base c) a := by
      constructor
      · rintro ⟨b,_,yes,same⟩
        exact (BinaryBankHull.agrees_on_names same).mp yes
      · intro yes
        exact ⟨a,coreYes,yes,fun _ _ => rfl⟩
    have fresh : out.eval a = true ↔ value (clause n base c) (seed n a) ≠ 2 :=
      meaning.trans (model.trans (Split.banks_exact w ok a guards))
    have plain : (∀ r ∈ Split.compile n base c,value r (seed n a) ≠ 2) ↔ value (clause n base c) (seed n a) ≠ 2 := by
      have one := Split.forms_exact w [c] a
      simpa only [Split.forms,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,
        List.forall_mem_append,List.forall_mem_singleton,and_iff_right guards] using one
    rw [plain,← fresh]
    simp only [compile,hit,Option.elim_some,List.forall_mem_map,CNF.eval_eq_true_iff]
    exact forall₂_congr fun d hd => PairMasks.Bucket.Sweep.row_exact
      (fun l hl => Split.banks_names w ok ((plan_scope hit d hd).2 l hl)) (plan_scope hit d hd).1 a

def verdict (n : Nat) (ps : Trace) (f : CNF Nat) : Option Bool :=
  (PairMasks.Contract.verdict n (forms n (coordinates n ps) f)).orElse fun _ => Split.verdict n ps f

theorem verdict_exact {n : Nat} {sys : System} {f : CNF Nat} {b : Bool}
    (hit : verdict n (trace n sys) f = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ r ∈ ModThreeDense.MixedMasks.forms n (trace n sys) f,
      value r (seed n a) ≠ 2 := by
  unfold verdict at hit
  cases fresh : PairMasks.Contract.verdict n (forms n (coordinates n (trace n sys)) f) with
  | none => exact Split.verdict_exact (by simpa only [fresh,Option.orElse_none] using hit)
  | some v =>
    have eq : v = b := by simpa only [fresh,Option.orElse_some,Option.some.injEq] using hit
    subst b
    have w := PairMasks.coordinate_width n sys
    exact (PairMasks.Contract.verdict_exact (forms_width n sys f) fresh).trans
      (exists_congr fun a => (forms_exact w f a).trans (Split.forms_exact w f a))

def solve (q : Problem) : Option Bool :=
  if ModThreeDense.checks q.1 && checkSide q.1.width q.2 then
    (prepare q.1).elim (some false) (fun ps => verdict q.1.width ps q.2)
  else none

theorem solve_exact {q : Problem} {b : Bool} (hit : solve q = some b) : b = true ↔ Sat q := by
  unfold solve at hit
  split at hit
  · rename_i good
    obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp good
    have width : Width q.1.width q.1.rows := by
      simpa only [ModThreeDense.checks,Width,List.all_eq_true,beq_iff_eq] using hw
    rw [prepare_exact q.1 width] at hit
    by_cases possible : ModThreeDense.decide q.1 = true
    · have feasible := ((ModThreeDense.decide_exact q.1).mp possible).2
      have actual : verdict q.1.width (trace q.1.width q.1.rows) q.2 = some b := by
        simpa [possible] using hit
      exact (verdict_exact actual).trans
        (ModThreeDense.MixedMasks.forms_exact width feasible ((checkSide_exact _ _).mp hs))
    · have eq : b = false := by simpa [possible,eq_comm] using hit
      subst b
      exact iff_of_false Bool.false_ne_true (fun ⟨a,m,_⟩ =>
        possible ((ModThreeDense.decide_exact q.1).mpr ⟨width,seed q.1.width a,by simp [seed],m⟩))
  · contradiction

end CanonicalResidual.ModThreeDense.MixedMasks.Relative
