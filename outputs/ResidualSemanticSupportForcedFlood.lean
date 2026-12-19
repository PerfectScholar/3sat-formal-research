import ResidualSemanticSupportNeutralFlood

/-! Compose bounded unary projections while retaining the names used by the summaries. -/
namespace CanonicalResidual.SemanticSupport.ForcedFlood

open Cslib.Logic.PL
open TwoTerminal (Names Ends localRows outsideRows mem_local mem_outside flood)

def Extends (F : CNF Nat) (inside : Names) (a : Nat → Bool) : Prop :=
  ∃ w : Nat → Bool, (∀ v ∉ inside, w v = a v) ∧ F.eval w = true

private theorem guard_kept {guard : CNF Nat} {inside : Names} {a b : Nat → Bool}
    (off : ∀ v ∈ guard.vars, v ∉ inside) (agree : ∀ v ∉ inside, b v = a v) :
    guard.eval b = guard.eval a := CNF.eval_congr (fun v used => agree v (off v used))

private theorem outside_lift {f : CNF Nat} {inside : Names} {a w : Nat → Bool}
    (model : f.eval w = true) (agree : ∀ v ∉ inside, w v = a v) :
    (outsideRows f inside).eval a = true := by
  have eq : (outsideRows f inside).eval w = (outsideRows f inside).eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
    exact agree v ((mem_outside.mp hr).2 (v,b) hl)
  rw [← eq,CNF.eval_eq_true_iff]
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1

private theorem extends_append {f : CNF Nat} {x y : Names} {a : Nat → Bool}
    (aModel : ∀ b, (∀ v ∉ y, b v = a v) →
      ((outsideRows f x).eval b = true ↔ Extends f x b)) :
    Extends (outsideRows f x) y a ↔ Extends f (x ++ y) a := by
  constructor
  · rintro ⟨b,onY,model⟩
    obtain ⟨w,onX,hit⟩ := (aModel b onY).mp model
    exact ⟨w,fun v off => (onX v (fun h => off (List.mem_append_left _ h))).trans
      (onY v (fun h => off (List.mem_append_right _ h))),hit⟩
  · rintro ⟨w,agree,hit⟩
    let b (v : Nat) := if v ∈ y then w v else a v
    have onY (v : Nat) (hv : v ∉ y) : b v = a v := by simp only [b,hv,↓reduceIte]
    refine ⟨b,onY,(aModel b onY).mpr ⟨w,?_,hit⟩⟩
    intro v off
    by_cases hv : v ∈ y
    · simp only [b,hv,↓reduceIte]
    · exact (agree v (by simp [off,hv])).trans (onY v hv).symm

theorem guarded_outside_exact {f guard : CNF Nat} {regions : List Names} (a : Nat → Bool)
    (fixed : ∀ v ∈ guard.vars, v ∉ regions.flatten)
    (safe : ∀ ns ∈ regions, ∀ b : Nat → Bool, guard.eval b = true → Extends (localRows f ns) ns b)
    (guardA : guard.eval a = true) :
    (outsideRows f regions.flatten).eval a = true ↔ Extends f regions.flatten a := by
  induction regions generalizing f a with
  | nil =>
    have same : outsideRows f [] = f := by simp [outsideRows,TwoTerminal.touches]
    simp only [List.flatten_nil,same]
    refine ⟨fun model => ⟨a,fun _ _ => rfl,model⟩,?_⟩
    rintro ⟨w,agree,model⟩
    exact (CNF.eval_congr fun v _ => agree v List.not_mem_nil).symm.trans model
  | cons x ys ih =>
    have keepY (v : Nat) (hv : v ∈ guard.vars) : v ∉ ys.flatten :=
      fun here => fixed v hv (List.mem_append_right x here)
    have keepRest (ns : Names) (hn : ns ∈ ys) (b : Nat → Bool) (hit : guard.eval b = true) :
        Extends (localRows (outsideRows f x) ns) ns b := by
      obtain ⟨w,back,localModel⟩ := safe ns (List.mem_cons_of_mem _ hn) b hit
      refine ⟨w,back,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
      obtain ⟨seen,l,hl,inNs⟩ := mem_local.mp hr
      exact (CNF.eval_eq_true_iff ..).mp localModel r (mem_local.mpr ⟨(mem_outside.mp seen).1,l,hl,inNs⟩)
    simp only [List.flatten_cons,← NeutralFlood.outside_append]
    rw [ih a keepY keepRest guardA]
    apply extends_append
    intro b keep
    have guardB := (guard_kept keepY keep).trans guardA
    have exactX := TwoTerminal.combine_exact (f := f) (g := []) (inside := x) b
      ⟨fun _ => safe x List.mem_cons_self b guardB,fun _ => rfl⟩
    simpa [Extends] using exactX

theorem guarded_batch_exact {f guard : CNF Nat} {regions : List Names} (a : Nat → Bool)
    (consequence : ∀ b : Nat → Bool, f.eval b = true → guard.eval b = true)
    (fixed : ∀ v ∈ guard.vars, v ∉ regions.flatten)
    (safe : ∀ ns ∈ regions, ∀ b : Nat → Bool, guard.eval b = true → Extends (localRows f ns) ns b) :
    (outsideRows f regions.flatten ++ guard : CNF Nat).eval a = true ↔ Extends f regions.flatten a := by
  rw [CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨outside,holds⟩
    exact (guarded_outside_exact a fixed safe holds).mp outside
  · rintro ⟨w,agree,model⟩
    exact ⟨outside_lift model agree,(guard_kept fixed agree).symm.trans (consequence w model)⟩

def summarize (port : Nat) (rejects : Bool × Bool) : CNF Nat :=
  if rejects.1 then
    if rejects.2 then [[]] else [[(port,true)]]
  else if rejects.2 then [[(port,false)]] else []

theorem summarize_eval (port : Nat) (p : Bool × Bool) (a : Nat → Bool) :
    (summarize port p).eval a = true ↔ (if a port then p.2 else p.1) = false := by
  obtain ⟨x,y⟩ := p
  cases x <;> cases y <;> cases hv : a port <;>
    simp [summarize,CNF.eval_cons,Clause.eval_cons,Literal.eval,hv]

abbrev Plan := Names × CNF Nat

def profile (k : Nat) (f : CNF Nat) (port : Nat) (inside : Names) : Plan :=
  if NeutralFlood.layout k f port inside then
    (inside,summarize port (Probe.scan k (NeutralFlood.pinned f port inside false),
      Probe.scan k (NeutralFlood.pinned f port inside true)))
  else ([],[])

def offer (k : Nat) (f : CNF Nat) (p : Ends) : Plan :=
  profile k f p.1 (flood k f (p.1,p.1) p.2)

theorem profile_exact (k : Nat) (f : CNF Nat) (port : Nat) (inside : Names) (a : Nat → Bool) :
    let q := profile k f port inside
    q.2.eval a = true ↔ Extends (localRows f q.1) q.1 a := by
  unfold profile
  split
  · rename_i valid
    have fit := (NeutralFlood.layout_iff ..).mp valid
    dsimp only
    rw [summarize_eval]
    have same : (if a port then Probe.scan k (NeutralFlood.pinned f port inside true)
      else Probe.scan k (NeutralFlood.pinned f port inside false)) =
        Probe.scan k (NeutralFlood.pinned f port inside (a port)) := by
      cases a port <;> rfl
    rw [same]
    exact (TwoTerminal.scan_false_iff_sat (NeutralFlood.pinned_size fit _)).trans
      (NeutralFlood.pinned_extends fit a)
  · refine ⟨fun _ => ⟨a,fun _ _ => rfl,(CNF.eval_eq_true_iff ..).mpr ?_⟩,fun _ => rfl⟩
    intro r hr
    obtain ⟨_,l,_,hit⟩ := mem_local.mp hr
    exact (List.not_mem_nil hit).elim

theorem profile_rows (k : Nat) (f : CNF Nat) (port : Nat) (inside : Names) :
    (profile k f port inside).2.length ≤ 1 ∧
      ∀ r ∈ (profile k f port inside).2, r.length ≤ 1 := by
  unfold profile
  split
  · cases Probe.scan k (NeutralFlood.pinned f port inside false) <;>
      cases Probe.scan k (NeutralFlood.pinned f port inside true) <;> simp [summarize]
  · simp

def plans (k : Nat) (f : CNF Nat) : List Plan :=
  (TwoTerminal.endpointPairs f.distinctVars).map (offer k f)

def guards (qs : List Plan) : CNF Nat := (qs.flatMap Prod.snd).dedup

def compatible (lock : Names) (q : Plan) : Bool :=
  q.1.all (fun v => !lock.contains v)

def regions (lock : Names) (qs : List Plan) : List Names :=
  (qs.filter (compatible lock)).map Prod.fst

def finish (f : CNF Nat) (qs : List Plan) : CNF Nat :=
  let stable := guards qs
  outsideRows f (regions stable.distinctVars qs).flatten ++ stable

def prepare (k : Nat) (f : CNF Nat) : CNF Nat := finish f (plans k f)

theorem guard_row_kind {k : Nat} {f : CNF Nat} {r : Clause Nat}
    (inGuards : r ∈ guards (plans k f)) : r = [] ∨ ∃ l : Literal Nat, l.1 ∈ f.distinctVars ∧ r = [l] := by
  obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp (List.mem_dedup.mp inGuards)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  have portIn : p.1 ∈ f.distinctVars := by
    obtain ⟨port,hv,got⟩ := List.mem_flatMap.mp hp
    obtain ⟨seed,hs,eq⟩ := List.mem_map.mp got
    rw [← eq]
    exact hv
  let inside := TwoTerminal.flood k f (p.1,p.1) p.2
  change r ∈ (profile k f p.1 inside).2 at hr
  unfold profile at hr
  split at hr
  · cases low : Probe.scan k (NeutralFlood.pinned f p.1 inside false) <;>
      cases high : Probe.scan k (NeutralFlood.pinned f p.1 inside true)
    · simp [summarize,low,high] at hr
    · exact .inr ⟨(p.1,false),portIn,by simpa [summarize,low,high] using hr⟩
    · exact .inr ⟨(p.1,true),portIn,by simpa [summarize,low,high] using hr⟩
    · exact .inl (by simpa [summarize,low,high] using hr)
  · simp at hr

theorem guards_consequence {f : CNF Nat} {qs : List Plan}
    (safe : ∀ q ∈ qs, ∀ a : Nat → Bool, q.2.eval a = true ↔ Extends (localRows f q.1) q.1 a)
    {b : Nat → Bool} (model : f.eval b = true) : (guards qs).eval b = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨q,hq,inSummary⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  have loc : (localRows f q.1).eval b = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r h => (CNF.eval_eq_true_iff ..).mp model _ (mem_local.mp h).1)
  exact (CNF.eval_eq_true_iff ..).mp ((safe q hq b).mpr ⟨b,fun _ _ => rfl,loc⟩) _ inSummary

theorem plans_exact (k : Nat) (f : CNF Nat) {q : Plan} (h : q ∈ plans k f) (a : Nat → Bool) :
    q.2.eval a = true ↔ Extends (localRows f q.1) q.1 a := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact profile_exact k f p.1 _ a

theorem finish_exact {f : CNF Nat} {qs : List Plan}
    (safe : ∀ q ∈ qs, ∀ a : Nat → Bool, q.2.eval a = true ↔ Extends (localRows f q.1) q.1 a)
    (a : Nat → Bool) :
    (finish f qs).eval a = true ↔ Extends f (regions (guards qs).distinctVars qs).flatten a := by
  apply guarded_batch_exact a
  · exact fun _ => guards_consequence safe
  · intro v hv inside
    obtain ⟨ns,seen,onNs⟩ := List.mem_flatten.mp inside
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
    have check := (List.mem_filter.mp hq).2
    have found := List.all_eq_true.mp check v onNs
    simp [CNF.mem_distinctVars.mpr hv] at found
  · intro ns seen b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp seen
    have used := (List.mem_filter.mp hq).1
    apply (safe q used b).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp hb r (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨q,used,hr⟩))

theorem prepare_exact (k : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (prepare k f).eval a = true ↔ Extends f (regions (guards (plans k f)).distinctVars (plans k f)).flatten a := by
  exact finish_exact (fun _ h => plans_exact k f h) a

theorem prepare_sat (k : Nat) (f : CNF Nat) : (prepare k f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,holds⟩
    obtain ⟨w,_,model⟩ := (prepare_exact k f a).mp holds
    exact ⟨w,model⟩
  · rintro ⟨w,model⟩
    exact ⟨w,(prepare_exact k f w).mpr ⟨w,fun _ _ => rfl,model⟩⟩

theorem prepare_width (k : Nat) {f : CNF Nat} {width : Nat} (one : 1 ≤ width)
    (bound : ∀ r ∈ f, r.length ≤ width) : ∀ r ∈ prepare k f, r.length ≤ width := by
  intro r hr
  rcases List.mem_append.mp hr with outer | unit
  · exact bound r (mem_outside.mp outer).1
  · obtain ⟨q,hq,inSummary⟩ := List.mem_flatMap.mp (List.mem_dedup.mp unit)
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact ((profile_rows k f p.1 _).2 _ inSummary).trans one

end CanonicalResidual.SemanticSupport.ForcedFlood
