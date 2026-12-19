import ResidualSemanticSupportPrivateWitnessPhases
import ResidualJointBoundaryUnateFourJointClosureNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_outside)
open PairProjectionSupport (lists mem_lists masks)
open IncidenceSaturated.Relative.Rounds (normalize normalize_scope normalize_width normalize_eval)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500

def ports (ns offer : Names) : Names := ns.filter offer.contains

def borders (f : CNF Nat) : List Names :=
  ((lists 3 f.distinctVars).map (ports f.distinctVars)).dedup

def atBorder (k : Nat) (f : CNF Nat) (border : Names) : List Region :=
  f.distinctVars.map (fun v => (border,flood k f border v))

def candidates (k : Nat) (f : CNF Nat) : List Region :=
  ((borders f).flatMap (atBorder k f)).dedup

def first (k : Nat) (f : CNF Nat) : Option Region :=
  (candidates k f).find? (fun r => layout k f r.1 r.2)

def replace (k : Nat) (f : CNF Nat) (q : Region) : CNF Nat :=
  outsideRows f q.2 ++ summary (inspect k (localRows f q.2,q))

theorem replace_exact {k : Nat} {f : CNF Nat} {q : Region} (size : q.1.length ≤ 3)
    (ok : layout k f q.1 q.2 = true) (a : Nat → Bool) :
    (replace k f q).eval a = true ↔
    ∃ w : Nat → Bool,(∀ v ∉ q.2,w v = a v) ∧ f.eval w = true :=
  TwoTerminal.combine_exact a (summary_exact size ok a)

theorem replace_width {k : Nat} {f : CNF Nat} {q : Region} (size : q.1.length ≤ 3)
    (old : ∀ r ∈ f,r.length ≤ 3) : ∀ r ∈ replace k f q,r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with outer | inside
  · exact old r (mem_outside.mp outer).1
  · obtain ⟨word,_,rfl⟩ := List.mem_map.mp inside
    change (block q.1 word).length ≤ 3
    rw [block,List.length_map]
    exact size

theorem replace_scope {k : Nat} {f : CNF Nat} {q : Region}
    (ok : layout k f q.1 q.2 = true) (active : q.1 ⊆ f.distinctVars) :
    ∀ v ∈ (replace k f q).distinctVars,v ∈ f.distinctVars ∧ v ∉ q.2 := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  rcases List.mem_append.mp hr with outer | inside
  · obtain ⟨seen,off⟩ := mem_outside.mp outer
    exact ⟨CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,seen,b,hl⟩),off (v,b) hl⟩
  · obtain ⟨word,_,rfl⟩ := List.mem_map.mp inside
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hl
    have eqNames : x = v := congrArg (fun l : Literal Nat => l.1) eq
    subst x
    exact ⟨active hx,fun live => (layout_exact.mp ok).2.2.1 v live hx⟩

private theorem flood_active {f : CNF Nat} {border : Names} {seed : Nat} (live : seed ∈ f.distinctVars)
    (k : Nat) : flood k f border seed ⊆ f.distinctVars := by
  cases k with
  | zero => simpa [flood]
  | succ k =>
    unfold flood
    rw [Function.iterate_succ_apply']
    exact fun _ h => (mem_grow.mp h).1

theorem candidates_shape {k : Nat} {f : CNF Nat} {q : Region} (used : q ∈ candidates k f) :
    q.1.length ≤ 3 ∧ q.1 ⊆ f.distinctVars ∧ q.2 ⊆ f.distinctVars := by
  obtain ⟨border,listed,someRegion⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨seed,active,rfl⟩ := List.mem_map.mp someRegion
  obtain ⟨word,was,eq⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
  have named : border ⊆ f.distinctVars := by
    rw [← eq]
    exact List.filter_sublist.subset
  have sub : border ⊆ word := by
    rw [← eq]
    exact fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
  have nd : border.Nodup := by
    rw [← eq]
    exact (CNF.nodup_distinctVars f).filter _
  exact ⟨(nd.length_le_of_subset sub).trans (mem_lists .. |>.mp was).1,named,flood_active active k⟩

theorem first_exact {k : Nat} {f : CNF Nat} {q : Region} (h : first k f = some q) :
    q.1.length ≤ 3 ∧ q.1 ⊆ f.distinctVars ∧ q.2 ⊆ f.distinctVars ∧
      layout k f q.1 q.2 = true := by
  have h' : (candidates k f).find? (fun r => layout k f r.1 r.2) = some q := h
  obtain ⟨width,scope,active⟩ := candidates_shape (List.mem_of_find?_eq_some h')
  exact ⟨width,scope,active,List.find?_some (p := fun (r : Region) => layout k f r.1 r.2) h'⟩

theorem first_complete {k : Nat} {f : CNF Nat} {border inside : Names}
    (portCap : border.length ≤ 3) (portsLive : border ⊆ f.distinctVars)
    (internal : inside ⊆ f.distinctVars) (valid : layout k f border inside = true) :
    (first k f).isSome = true := by
  let ordered := ports f.distinctVars border
  have original : border ∈ lists 3 f.distinctVars := (mem_lists ..).mpr ⟨portCap,portsLive⟩
  have known : ordered ∈ borders f := List.mem_dedup.mpr (List.mem_map_of_mem original)
  have membership (v : Nat) : v ∈ ordered ↔ v ∈ border := by
    exact ⟨fun h => List.contains_iff_mem.mp (List.mem_filter.mp h).2,
      fun h => List.mem_filter.mpr ⟨portsLive h,List.contains_iff_mem.mpr h⟩⟩
  obtain ⟨live,size,off,closed⟩ := layout_exact.mp valid
  have loop : Closed f ordered inside := fun r hr l hl =>
    (closed r hr l hl).imp id (membership l.1).mpr
  obtain ⟨seed,start⟩ := List.exists_mem_of_ne_nil _ live
  obtain ⟨here,sub,fit,done⟩ := flood_bounds loop start (internal start) size
  let proposed := (ordered,flood k f ordered seed)
  have offered : proposed ∈ candidates k f :=
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨ordered,known,List.mem_map_of_mem (internal start)⟩)
  have okay : layout k f proposed.1 proposed.2 = true := layout_exact.mpr
    ⟨List.ne_nil_of_mem here,fit,fun v hv h => off v (sub hv) ((membership v).mp h),done⟩
  cases h : first k f with
  | none =>
    change (candidates k f).find? (fun r => layout k f r.1 r.2) = none at h
    have fails := List.find?_eq_none.mp h proposed offered
    simp [okay] at fails
  | some r => rfl

theorem first_progress {k : Nat} {f : CNF Nat} {q : Region} (h : first k f = some q) :
    (replace k f q).distinctVars.length < f.distinctVars.length := by
  obtain ⟨_,border,active,ok⟩ := first_exact h
  let g := replace k f q
  obtain ⟨seed,hseed⟩ := List.exists_mem_of_ne_nil q.2 (layout_exact.mp ok).1
  have sub : g.distinctVars.toFinset ⊆ f.distinctVars.toFinset :=
    fun _ used => List.mem_toFinset.mpr (replace_scope ok border _ (List.mem_toFinset.mp used)).1
  have notSeen : seed ∉ g.distinctVars.toFinset := fun h =>
    (replace_scope ok border seed (List.mem_toFinset.mp h)).2 hseed
  have strict : g.distinctVars.toFinset ⊂ f.distinctVars.toFinset :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => notSeen (eq.symm ▸ List.mem_toFinset.mpr (active hseed))⟩
  simpa only [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] using Finset.card_lt_card strict

def step (k : Nat) (f : CNF Nat) : CNF Nat :=
  if NAE.SharedSelectors.widthCheck f then (first k f).elim f (fun q => normalize (replace k f q))
  else f

theorem step_shape (k : Nat) (f : CNF Nat) :
    (step k f).distinctVars ⊆ f.distinctVars ∧
    ((step k f) = f ∨ ((step k f).Nodup ∧ ∀ r ∈ step k f,r.length ≤ 3)) := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · cases found : first k f with
    | none => simp [step,narrow,found]
    | some q =>
      obtain ⟨size,scope,_,layoutOK⟩ := first_exact found
      have result : step k f = normalize (replace k f q) := by simp [step,narrow,found]
      rw [result]
      exact ⟨fun v hv => (replace_scope layoutOK scope v
        (CNF.mem_distinctVars.mpr (normalize_scope _ (CNF.mem_distinctVars.mp hv)))).1,
        Or.inr ⟨List.nodup_dedup _,normalize_width (replace_width size ((width_iff f).mp narrow))⟩⟩
  · simp [step,narrow]

theorem step_sat (k : Nat) (f : CNF Nat) : (step k f).Satisfiable ↔ f.Satisfiable := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · cases found : first k f with
    | none => simp [step,narrow,found]
    | some q =>
      obtain ⟨size,_,_,ok⟩ := first_exact found
      rw [step,ite_eq_left narrow,found,Option.elim_some]
      change (∃ a,(normalize (replace k f q)).eval a = true) ↔ ∃ a,f.eval a = true
      simp only [normalize_eval]
      constructor
      · rintro ⟨a,yes⟩
        obtain ⟨w,_,model⟩ := (replace_exact size ok a).mp yes
        exact ⟨w,model⟩
      · rintro ⟨a,model⟩
        exact ⟨a,(replace_exact size ok a).mpr ⟨a,fun _ _ => rfl,model⟩⟩
  · simp [step,narrow]

def certify (k : Nat) (f : CNF Nat) (q : Region) : CNF Nat × Profile :=
  let p := inspect k (localRows f q.2,q)
  (outsideRows f q.2 ++ summary p,p)

theorem certify_replays {k : Nat} {f : CNF Nat} {q : Region} (size : q.1.length ≤ 3)
    (ok : layout k f q.1 q.2 = true) {a : Names} (accepted : (certify k f q).1.eval a.contains = true) :
    ∃ w, lift (certify k f q).2 a = some w ∧ f.eval w.contains = true ∧
      ∀ v ∉ q.2,w.contains v = a.contains v := by
  let p := inspect k (localRows f q.2,q)
  change (outsideRows f q.2 ++ summary p : CNF Nat).eval a.contains = true at accepted
  rw [CNF.eval_append,Bool.and_eq_true] at accepted
  obtain ⟨outsideModel,profileModel⟩ := accepted
  have willLift := (lift_accepts size ok a).mpr profileModel
  obtain ⟨w,lifted⟩ := Option.isSome_iff_exists.mp willLift
  obtain ⟨localModel,agree⟩ := lift_exact size ok lifted
  refine ⟨w,lifted,(CNF.eval_eq_true_iff ..).mpr ?_,agree⟩
  intro r hr
  by_cases touches : TwoTerminal.touches q.2 r = true
  · exact (CNF.eval_eq_true_iff ..).mp localModel r (List.mem_filter.mpr ⟨hr,touches⟩)
  · have exterior : r ∈ outsideRows f q.2 := List.mem_filter.mpr ⟨hr,by simp [touches]⟩
    have equal : (outsideRows f q.2).eval w.contains = (outsideRows f q.2).eval a.contains := by
      apply CNF.eval_congr
      intro v used
      obtain ⟨row,hq,b,hl⟩ := CNF.mem_vars.mp used
      exact agree v ((mem_outside.mp hq).2 (v,b) hl)
    exact (CNF.eval_eq_true_iff ..).mp (equal.trans outsideModel) r exterior

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases
