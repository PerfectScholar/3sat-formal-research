import ResidualCyclicWindowRelativeBinaryDeferred
import ResidualAffineWidthTwoStructure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SharedSupport

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open ScopeConsistency (Tables Models)
open ScopeAffineSamples (visible)
open BoundaryStates (MajorityClosed majority)
open RelativeBinary (Plan Item uses localRows emit checked check check_mono eraseName prepare labels)
open Deferred (sweep sweep_preserves sweep_sublist answerAt answerAt_exact)

set_option maxHeartbeats 4500000

def demand (plan : Plan) : List Item := plan.filter fun i => !i.2.1.isEmpty

def shared (items : List Item) (v : Nat) : Bool :=
  decide (2 ≤ (items.filter (fun i => i.1.contains v)).length)

def sharedNames (plan : Plan) (initial : List Nat) : List Nat :=
  let items := demand plan
  initial.filter (shared items)

def privateNames (initial shared : List Nat) : List Nat :=
  initial.filter fun v => !shared.contains v

def preferred (plan : Plan) (initial : List Nat) : List Nat :=
  let connected := sharedNames plan initial
  let rest := sweep plan initial (privateNames initial connected)
  sweep plan rest connected

theorem preferred_preserves {plan : Plan} {initial : List Nat} (yes : check plan initial = true) :
    check plan (preferred plan initial) = true :=
  sweep_preserves (sweep_preserves yes _) _

private theorem erase_contains {v : Nat} {a b : List Nat} (sub : a ⊆ b) (absent : v ∉ a) :
    a ⊆ eraseName b v := by
  intro x hx
  exact List.mem_filter.mpr ⟨sub hx,by
    have ne : x ≠ v := fun eq => absent (eq ▸ hx)
    simp [ne]⟩

private theorem sweep_outside {plan : Plan} {target : List Nat} (covers : check plan target = true)
    (order : List Nat) (outside : ∀ v ∈ order, v ∉ target) {keep : List Nat} (sub : target ⊆ keep) :
    target ⊆ sweep plan keep order ∧ ∀ v ∈ order, v ∉ sweep plan keep order := by
  induction order generalizing keep with
  | nil => simp [sweep,sub]
  | cons v tail ih =>
    have stays : target ⊆ eraseName keep v := erase_contains sub (outside v (by simp))
    have deletes := check_mono stays covers
    have drops : RelativeBinary.pick plan keep v = eraseName keep v := by simp [RelativeBinary.pick,deletes]
    have later := ih (fun x hx => outside x (List.mem_cons_of_mem _ hx)) stays
    change target ⊆ sweep plan (RelativeBinary.pick plan keep v) tail ∧ _
    rw [show sweep plan keep (v :: tail) = sweep plan (RelativeBinary.pick plan keep v) tail from rfl,drops]
    refine ⟨later.1,?_⟩
    intro x hx member
    rcases List.mem_cons.mp hx with rfl | tailMem
    · have found := (sweep_sublist plan (eraseName keep x) tail).subset member
      simp [eraseName] at found
    · exact later.2 x tailMem member

theorem preferred_shared_only {plan : Plan} {initial : List Nat}
    (ready : check plan (sharedNames plan initial) = true) :
    preferred plan initial ⊆ sharedNames plan initial := by
  let s := sharedNames plan initial
  let order := privateNames initial s
  have outside : ∀ v ∈ order,v ∉ s := by
    intro v hv
    simpa using (List.mem_filter.mp hv).2
  have within : s ⊆ initial := List.filter_sublist.subset
  have removed := (sweep_outside ready order outside within).2
  intro v hv
  have live := (sweep_sublist plan (sweep plan initial order) s).subset hv
  by_contra h
  have inOriginal := (sweep_sublist plan initial order).subset live
  have seen : v ∈ order := List.mem_filter.mpr ⟨inOriginal,by simpa using h⟩
  exact removed v seen live

def mandatory (plan : Plan) (initial : List Nat) : List Nat :=
  initial.filter fun v => !check plan (eraseName initial v)

theorem mandatory_kept {plan : Plan} {initial keep : List Nat}
    (sub : keep ⊆ initial) (yes : check plan keep = true) :
    mandatory plan initial ⊆ keep := by
  intro v hv
  by_contra gone
  have impossible := (List.mem_filter.mp hv).2
  simp [check_mono (erase_contains sub gone) yes] at impossible

private theorem check_without_unused {plan : Plan} {keep : List Nat} {v : Nat}
    (yes : check plan keep = true) (unused : v ∉ (emit plan keep).vars) :
    check plan (eraseName keep v) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨r,hr,bad⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp yes i hi) w hw)
  obtain ⟨inList,scopeOk⟩ := List.mem_filter.mp hr
  have reappears : r ∈ emit plan keep := List.mem_flatMap.mpr ⟨i,hi,hr⟩
  have absent (l : Literal Nat) (used : l ∈ r) : l.1 ≠ v := by
    rcases l with ⟨n,b⟩
    intro eq
    change n = v at eq
    subst n
    exact unused (CNF.mem_vars.mpr ⟨r,reappears,b,used⟩)
  have inside : uses (eraseName keep v) r = true := by
    apply List.all_eq_true.mpr
    intro l hl
    have h := List.all_eq_true.mp scopeOk l hl
    exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨List.contains_iff_mem.mp h,by simp [absent l hl]⟩)
  exact List.any_eq_true.mpr ⟨r,List.mem_filter.mpr ⟨inList,inside⟩,bad⟩

theorem mandatory_emitted {plan : Plan} {initial keep : List Nat}
    (sub : keep ⊆ initial) (yes : check plan keep = true) :
    mandatory plan initial ⊆ (emit plan keep).vars := by
  intro v hv
  by_contra gone
  have fits := check_without_unused yes gone
  have carried := mandatory_kept (fun _ hu => sub ((RelativeBinary.erase_sublist keep v).subset hu)) fits hv
  simp [eraseName] at carried

def hidden (g : XORSAT.System) (vars : List Nat) : List Nat :=
  (XORSAT.labels g).filter fun v => !vars.contains v

def on (g : XORSAT.System) (vars : List Nat) : XORSAT.System :=
  AffineRows.project g (hidden g vars)

theorem on_exact (g : XORSAT.System) (vs : List Nat) (a : Nat → Bool) :
    (on g vs).Holds a ↔ ∃ b, g.Holds b ∧ ∀ v ∈ vs,b v = a v := by
  rw [on,AffineRows.project_exact]
  constructor
  · rintro ⟨b,agrees,model⟩
    exact ⟨b,model,fun v hv => agrees v (by simp [hidden,hv])⟩
  · rintro ⟨b,model,agrees⟩
    let c (v : Nat) := if (XORSAT.labels g).contains v then b v else a v
    refine ⟨c,?_,?_⟩
    · intro v hv
      by_cases h : v ∈ XORSAT.labels g
      · have yes : v ∈ vs := by simpa [hidden,h] using hv
        simp [c,h,agrees v yes]
      · simp [c,h]
    · intro e he
      have same : e.vars.map c = e.vars.map b := List.map_congr_left fun v hv => by
        have seen := XORSAT.mem_labels.mpr ⟨e,he,hv⟩
        simp [c,seen]
      have truth := model e he
      simpa only [AffineEquation.Holds,same] using truth

def narrow (g : XORSAT.System) (vars : List Nat) : Bool := (AffineWidthTwo.replace (on g vars)).isSome

private theorem narrow_majority (g : XORSAT.System) (vs : List Nat) :
    narrow g vs = true ↔ MajorityClosed (on g vs).Holds := by
  change (AffineWidthTwo.replace (on g vs)).isSome = true ↔ _
  rw [AffineWidthTwo.replace_complete]
  constructor
  · rintro ⟨r,small,eq⟩ a b c ha hb hc
    exact (eq _).mpr (AffineWidthTwo.majorityClosed_narrow small a b c
      ((eq _).mp ha) ((eq _).mp hb) ((eq _).mp hc))
  · intro stable
    exact ⟨_,AffineWidthTwo.consequences_narrow _,AffineWidthTwo.reconstruct_of_majority stable⟩

theorem narrow_mono {g : XORSAT.System} {a b : List Nat} (subset : a ⊆ b)
    (wideOk : narrow g b = true) : narrow g a = true := by
  apply (narrow_majority g a).mpr
  intro x y z hx hy hz
  obtain ⟨x',mx,sx⟩ := (on_exact g a x).mp hx
  obtain ⟨y',my,sy⟩ := (on_exact g a y).mp hy
  obtain ⟨z',mz,sz⟩ := (on_exact g a z).mp hz
  have lifts (p : Nat → Bool) (hp : g.Holds p) : (on g b).Holds p :=
    (on_exact g b p).mpr ⟨p,hp,fun _ _ => rfl⟩
  have mixed := (narrow_majority g b).mp wideOk x' y' z' (lifts _ mx) (lifts _ my) (lifts _ mz)
  obtain ⟨p,hp,s⟩ := (on_exact g b _).mp mixed
  refine (on_exact g a _).mpr ⟨p,hp,fun v hv => ?_⟩
  simpa only [sx v hv,sy v hv,sz v hv] using s v (subset hv)

def possible (g : XORSAT.System) (plan : Plan) (initial : List Nat) : Bool :=
  narrow g ((mandatory plan initial).map visible)

theorem impossible_answerAt {g : XORSAT.System} {plan : Plan} {initial keep : List Nat}
    (cannot : possible g plan initial = false) (sub : keep ⊆ initial) (accepted : check plan keep = true) :
    answerAt g plan keep = none := by
  let f := (emit plan keep).relabel visible
  have lower : (mandatory plan initial).map visible ⊆ f.vars := by
    change _ ⊆ ((emit plan keep).relabel visible).vars
    rw [CNF.vars_relabel]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact List.mem_map_of_mem (mandatory_emitted sub accepted hw)
  have refused : narrow g f.vars = false := by
    cases h : narrow g f.vars with
    | false => rfl
    | true =>
      have bad : possible g plan initial = true := narrow_mono lower h
      simp [cannot] at bad
  have hiddenEq : AffineAbsorption.hidden ((g,f),[]) = hidden g f.vars := by
    simp [AffineAbsorption.hidden,hidden]
  have absent : AffineWidthTwo.replace (on g f.vars) = none := by
    cases h : AffineWidthTwo.replace (on g f.vars) <;> simp_all [narrow]
  change AffineBinaryAbsorption.solveBinary (g,f) = none
  simp [AffineBinaryAbsorption.solveBinary,hiddenEq,show AffineRows.project g (hidden g f.vars) = on g f.vars from rfl,absent]

theorem impossible_deferred {g : XORSAT.System} {plan : Plan} {initial : List Nat}
    (cannot : possible g plan initial = false) : Deferred.choose g plan initial = none := by
  cases h : check plan initial with
  | false => simp [Deferred.choose,h]
  | true =>
    obtain ⟨yes,sub,_⟩ := support_spec h
    refine (Deferred.choose_none_iff h).mpr ⟨impossible_answerAt cannot sub yes,fun v _ => ?_⟩
    have included : Deferred.defer plan initial v ⊆ initial :=
      ((RelativeBinary.pick_sublist ..).trans (sweep_sublist ..)).subset
    exact impossible_answerAt cannot included (Deferred.defer_preserves h v)

def choose (g : XORSAT.System) (plan : Plan) (initial : List Nat) : Option Bool :=
  if check plan initial && possible g plan initial then
    (answerAt g plan (preferred plan initial)).orElse (fun _ => Deferred.choose g plan initial)
  else none

def finish (ts : Tables) : Option Bool :=
  choose (ProjectedAffine.guide ts) (prepare (ProjectedAffine.guide ts) ts) (labels ts)

theorem finish_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (got : finish ts = some b) : b = true ↔ ∃ a,Models ts a := by
  unfold finish choose at got
  split at got
  · rename_i checked
    have ok := preferred_preserves (Bool.and_eq_true_iff.mp checked).1
    cases found : answerAt (ProjectedAffine.guide ts) (prepare (ProjectedAffine.guide ts) ts)
        (preferred (prepare (ProjectedAffine.guide ts) ts) (labels ts)) with
    | none => exact Deferred.finish_exact small (by simpa [found,Deferred.finish] using got)
    | some result =>
      have same : result = b := by simpa [found] using got
      exact same ▸ answerAt_exact small ok found
  · contradiction

theorem finish_retains {ts : Tables} {b : Bool} (old : Deferred.finish ts = some b)
    (small : ProjectedAffine.Small ts) : finish ts = some b := by
  let g := ProjectedAffine.guide ts
  let p := prepare g ts
  let ns := labels ts
  change Deferred.choose g p ns = some b at old
  have starts : check p ns = true := by
    cases h : check p ns <;> simp_all [Deferred.choose]
  have possible' : possible g p ns = true := by
    cases h : possible g p ns with
    | false =>
      rw [impossible_deferred h] at old
      contradiction
    | true => rfl
  change choose g p ns = some b
  rw [choose,starts,possible']
  simp only [Bool.and_self,ite_true]
  cases h : answerAt g p (preferred p ns) with
  | none => simpa [h] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr ((answerAt_exact small (preferred_preserves starts) h).trans
      (Deferred.finish_exact small old).symm)
    simp [same]

def solveTables (ts : Tables) : Option Bool := finish (ProjectedAffine.close ts)

theorem solveTables_exact {ts : Tables} {b : Bool} (small : ProjectedAffine.Small ts)
    (got : solveTables ts = some b) : b = true ↔ ∃ a,Models ts a :=
  (finish_exact (ProjectedAffine.close_small small) got).trans (exists_congr (ProjectedAffine.close_exact ts))

#print axioms preferred_shared_only
#print axioms mandatory_emitted
#print axioms narrow_mono
#print axioms impossible_answerAt
#print axioms impossible_deferred
#print axioms solveTables_exact
#print axioms finish_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SharedSupport
