import ResidualSameScopeCache

/-! Delete local words that have no agreeing word on a shared scope. -/
namespace CanonicalResidual.ScopeConsistency

open Cslib.Logic.PL
open SameScopeTrim (Table scope group table value cache words)

abbrev Tables := List Table
abbrev Word := List Bool

def tables (f : CNF Nat) : Tables := (cache f).map Prod.snd

def Reads (t : Table) (a : Nat → Bool) : Prop :=
  ∃ w ∈ t.2, ∀ v ∈ t.1, value t.1 w v = a v

def Models (ts : Tables) (a : Nat → Bool) : Prop :=
  ∀ t ∈ ts, Reads t a

theorem reads_table (f : CNF Nat) {r : Clause Nat} (small : r.length ≤ 3) (a : Nat → Bool) :
    Reads (table f r) a ↔ (group f r).eval a = true := by
  have local_agreement {w : Word} (same : ∀ v ∈ scope r, value (scope r) w v = a v) :
      (group f r).eval (value (scope r) w) = (group f r).eval a := by
    apply CNF.eval_congr
    intro v hv
    obtain ⟨s,hs,b,lit⟩ := CNF.mem_vars.mp hv
    have eq := SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp hs).2
    exact same v ((eq v).mpr (List.mem_map_of_mem lit))
  constructor
  · rintro ⟨w,kept,agree⟩
    exact (local_agreement agree).symm.trans (List.mem_filter.mp kept).2
  · intro yes
    obtain ⟨w,present,agree⟩ := SameScopeTrim.words_complete (scope r) (by simpa [scope] using small) a
    exact ⟨w,List.mem_filter.mpr ⟨present,(local_agreement agree).trans yes⟩,agree⟩

theorem tables_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (a : Nat → Bool) :
    Models (tables f) a ↔ f.eval a = true := by
  constructor
  · intro models
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    let h := SameScopeTrim.headOfScope f r
    have inCache : (h,table f h) ∈ cache f :=
      List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem hr))
    have source := SameScopeTrim.headOfScope_mem hr
    have readHead := models (table f h) (List.mem_map_of_mem inCache)
    have holds := (reads_table f (width _ source.1) a).mp readHead
    rw [← SameScopeTrim.groups_same source.2] at holds
    exact (CNF.eval_eq_true_iff ..).mp holds r (SameScopeTrim.group_self hr)
  · intro yes t present
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp present
    obtain ⟨r,used,rfl⟩ := SameScopeTrim.entry_source inside
    have original := (SameScopeTrim.headOfScope_mem used).1
    apply (reads_table f (width _ original) a).mpr
    exact (CNF.eval_eq_true_iff ..).mpr fun s hs =>
      (CNF.eval_eq_true_iff ..).mp yes s (List.mem_filter.mp hs).1

def agrees (t u : Table) (w z : Word) : Bool :=
  t.1.all fun v => !u.1.contains v || (value t.1 w v == value u.1 z v)

theorem agrees_exact (t u : Table) (w z : Word) :
    agrees t u w z = true ↔ ∀ v ∈ t.1, v ∈ u.1 → value t.1 w v = value u.1 z v := by
  simp only [agrees,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro check v hv hu
    exact (check v hv).resolve_left (by simp [hu])
  · intro check v hv
    by_cases hu : v ∈ u.1
    · exact Or.inr (check v hv hu)
    · exact Or.inl (Bool.eq_false_iff.mpr (fun hit => hu (List.contains_iff_mem.mp hit)))

def supported (ts : Tables) (t : Table) (w : Word) : Bool :=
  ts.all fun u => u.2.any (agrees t u w)

theorem supported_exact (ts : Tables) (t : Table) (w : Word) :
    supported ts t w = true ↔ ∀ u ∈ ts, ∃ z ∈ u.2, agrees t u w z = true := by
  simp only [supported,List.all_eq_true,List.any_eq_true]

def retain (ts : Tables) (t : Table) : Table := (t.1,t.2.filter (supported ts t))

def step (ts : Tables) : Tables := ts.map (retain ts)

theorem models_step (ts : Tables) (a : Nat → Bool) : Models (step ts) a ↔ Models ts a := by
  constructor
  · intro rows t used
    obtain ⟨w,kept,read⟩ := rows _ (List.mem_map_of_mem used)
    exact ⟨w,(List.mem_filter.mp kept).1,read⟩
  · intro rows updated used
    obtain ⟨t,original,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,listed,read⟩ := rows t original
    refine ⟨w,List.mem_filter.mpr ⟨listed,(supported_exact ..).mpr ?_⟩,read⟩
    intro u present
    obtain ⟨z,allowed,other⟩ := rows u present
    exact ⟨z,allowed,(agrees_exact ..).mpr (fun v hv hu => (read v hv).trans (other v hu).symm)⟩

def mass (ts : Tables) : Nat := (ts.flatMap Prod.snd).length

private theorem mass_cons (t : Table) (ts : Tables) : mass (t :: ts) = t.2.length + mass ts := by
  simp [mass]

private theorem map_mass (ts us : Tables) :
    mass (us.map (retain ts)) ≤ mass us ∧
      (mass (us.map (retain ts)) = mass us → us.map (retain ts) = us) := by
  induction us with
  | nil => simp [mass]
  | cons t us ih =>
    have kept : (retain ts t).2.Sublist t.2 := List.filter_sublist
    simp only [List.map_cons,mass_cons]
    refine ⟨Nat.add_le_add kept.length_le ih.1,fun eq => ?_⟩
    have len : (retain ts t).2.length = t.2.length := by have := kept.length_le; have := ih.1; omega
    have rest : mass (us.map (retain ts)) = mass us := by omega
    exact congrArg₂ List.cons (Prod.ext rfl (kept.eq_of_length len)) (ih.2 rest)

theorem step_mass (ts : Tables) : mass (step ts) ≤ mass ts := (map_mass ts ts).1

theorem step_decreases {ts : Tables} (moving : step ts ≠ ts) : mass (step ts) < mass ts :=
  lt_of_le_of_ne (step_mass ts) (fun eq => moving ((map_mass ts ts).2 eq))

theorem step_fixed_iff (ts : Tables) : step ts = ts ↔
    ∀ t ∈ ts, ∀ w ∈ t.2, ∀ u ∈ ts, ∃ z ∈ u.2, agrees t u w z = true := by
  let C (t : Table) := ∀ w ∈ t.2, supported ts t w = true
  have gate (t : Table) : retain ts t = t ↔ C t := by
    unfold C
    constructor
    · intro kept w hw
      have filtered : w ∈ (retain ts t).2 := by rwa [kept]
      exact (List.mem_filter.mp filtered).2
    · intro all
      exact Prod.ext rfl (List.filter_eq_self.mpr all)
  have each (us : Tables) : us.map (retain ts) = us ↔ ∀ t ∈ us, C t := by
    induction us with
    | nil => simp
    | cons t us ih => simp only [List.map_cons,List.cons.injEq,ih,gate,List.forall_mem_cons]
  simpa only [step,C,supported_exact] using each ts

theorem fixed_of_single_overlaps (ts : Tables) (nonempty : ∀ t ∈ ts, t.2 ≠ [])
    (full : ∀ t ∈ ts, ∀ v ∈ t.1, ∀ b : Bool, ∃ w ∈ t.2, value t.1 w v = b)
    (sparse : ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u → ∀ x ∈ t.1, x ∈ u.1 →
      ∀ y ∈ t.1, y ∈ u.1 → x = y) : step ts = ts := by
  apply (step_fixed_iff _).mpr
  intro t ht w hw u hu
  by_cases same : t = u
  · subst u
    exact ⟨w,hw,(agrees_exact ..).mpr (fun _ _ _ => rfl)⟩
  by_cases share : ∃ v ∈ t.1, v ∈ u.1
  · obtain ⟨v,hv,hv'⟩ := share
    obtain ⟨z,hz,eq⟩ := full u hu v hv' (value t.1 w v)
    refine ⟨z,hz,(agrees_exact ..).mpr ?_⟩
    intro x hx hx'
    rw [sparse t ht u hu same x hx hx' v hv hv',eq]
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (nonempty u hu)
    exact ⟨z,hz,(agrees_exact ..).mpr (fun x hx hx' => (share ⟨x,hx,hx'⟩).elim)⟩

def close (ts : Tables) : Tables := (step^[mass ts]) ts

theorem models_close (ts : Tables) (a : Nat → Bool) : Models (close ts) a ↔ Models ts a := by
  have passes (n : Nat) (us : Tables) : Models ((step^[n]) us) a ↔ Models us a := by
    induction n generalizing us with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,ih,models_step]
  exact passes _ _

private theorem iterate_of_fixed {ts : Tables} (fixed : step ts = ts) (n : Nat) : (step^[n]) ts = ts := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,fixed,ih]

theorem close_fixed (ts : Tables) : step (close ts) = close ts := by
  have exhausted (n : Nat) (us : Tables) (fuel : mass us ≤ n) :
      step ((step^[n]) us) = (step^[n]) us := by
    induction n generalizing us with
    | zero =>
      by_contra moving
      have less := step_decreases (show step us ≠ us from moving)
      omega
    | succ n ih =>
      by_cases fixed : step us = us
      · rw [iterate_of_fixed fixed,fixed]
      · rw [Function.iterate_succ_apply]
        have less := step_decreases fixed
        exact ih _ (by omega)
  exact exhausted _ _ le_rfl

theorem close_idempotent (ts : Tables) : close (close ts) = close ts :=
  iterate_of_fixed (close_fixed ts) _

theorem close_of_fixed {ts : Tables} (fixed : step ts = ts) : close ts = ts :=
  iterate_of_fixed fixed _

theorem initial_mass (f : CNF Nat) : mass (tables f) ≤ 8 * (tables f).length := by
  have bounded (t : Table) (used : t ∈ tables f) : t.2.length ≤ 8 := by
    obtain ⟨e,ins,rfl⟩ := List.mem_map.mp used
    obtain ⟨r,_,rfl⟩ := SameScopeTrim.entry_source ins
    exact List.filter_sublist.length_le
  have add (ts : Tables) (small : ∀ t ∈ ts, t.2.length ≤ 8) : mass ts ≤ 8 * ts.length := by
    induction ts with
    | nil => simp [mass]
    | cons t ts ih =>
      have here := small t List.mem_cons_self
      have rest := ih (fun s hs => small s (List.mem_cons_of_mem _ hs))
      simp only [mass_cons,List.length_cons]
      omega
  exact add _ bounded

def emptyTable (ts : Tables) : Bool := ts.any fun t => t.2.isEmpty

theorem empty_step {ts : Tables} (hit : emptyTable ts = true) : emptyTable (step ts) = true := by
  obtain ⟨t,used,empty⟩ := List.any_eq_true.mp hit
  have nil : t.2 = [] := List.isEmpty_iff.mp empty
  exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem used,by simp [retain,nil]⟩

theorem empty_close_of_prefix {ts : Tables} {n : Nat} (within : n ≤ mass ts)
    (hit : emptyTable ((step^[n]) ts) = true) : emptyTable (close ts) = true := by
  obtain ⟨rest,count⟩ := Nat.exists_eq_add_of_le' within
  rw [close,count,Function.iterate_add_apply]
  clear count within
  induction rest with
  | zero => exact hit
  | succ rest ih =>
    rw [Function.iterate_succ_apply']
    exact empty_step ih

theorem empty_rejects {ts : Tables} (hit : emptyTable ts = true) (a : Nat → Bool) : ¬ Models ts a := by
  intro model
  obtain ⟨t,used,empty⟩ := List.any_eq_true.mp hit
  obtain ⟨w,kept,_⟩ := model t used
  exact (List.ne_nil_of_mem kept) (List.isEmpty_iff.mp empty)

abbrev Names := List Nat

def RunningOrder : List Names → Prop
  | [] => True
  | ns :: rest => RunningOrder rest ∧
      ((∀ v ∈ ns, ∀ ms ∈ rest, v ∉ ms) ∨
        ∃ parent ∈ rest, ∀ v ∈ ns, (∃ ms ∈ rest, v ∈ ms) → v ∈ parent)

theorem scope_step (ts : Tables) : (step ts).map Prod.fst = ts.map Prod.fst := by
  simp only [step,List.map_map]
  rfl

theorem scope_close (ts : Tables) : (close ts).map Prod.fst = ts.map Prod.fst := by
  have fixed (n : Nat) (us : Tables) : ((step^[n]) us).map Prod.fst = us.map Prod.fst := by
    induction n generalizing us with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,ih,scope_step]
  exact fixed _ _

private theorem extend_model {t : Table} {ts : Tables} {a : Nat → Bool} (model : Models ts a)
    {w : Word} (mode : w ∈ t.2)
    (agreed : ∀ v ∈ t.1, (∃ u ∈ ts, v ∈ u.1) → value t.1 w v = a v) :
    ∃ b, Models (t :: ts) b := by
  let b (v : Nat) := if v ∈ t.1 then value t.1 w v else a v
  refine ⟨b,?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | tail
  · exact ⟨w,mode,fun v hv => by simp [b,hv]⟩
  · obtain ⟨z,used,reads⟩ := model u tail
    refine ⟨z,used,fun v hv => (reads v hv).trans ?_⟩
    by_cases shared : v ∈ t.1
    · simp [b,shared,agreed v shared ⟨u,tail,hv⟩]
    · simp [b,shared]

theorem gluing (ts : Tables) (order : RunningOrder (ts.map Prod.fst))
    (nonempty : ∀ t ∈ ts, t.2 ≠ []) (fixed : step ts = ts) : ∃ a, Models ts a := by
  have stable := (step_fixed_iff ts).mp fixed
  clear fixed
  induction ts with
  | nil => exact ⟨fun _ => false,by simp [Models]⟩
  | cons t ts ih =>
    have tree := order.2
    obtain ⟨a,model⟩ := ih order.1 (fun u hu => nonempty u (List.mem_cons_of_mem _ hu))
      (fun u hu w hw s hs => stable u (List.mem_cons_of_mem _ hu) w hw s (List.mem_cons_of_mem _ hs))
    rcases tree with independent | ⟨ns,old,covers⟩
    · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (nonempty t List.mem_cons_self)
      apply extend_model model hw
      rintro v hv ⟨u,hu,hv'⟩
      exact (independent v hv u.1 (List.mem_map_of_mem hu) hv').elim
    · obtain ⟨parent,used,rfl⟩ := List.mem_map.mp old
      obtain ⟨z,hz,pread⟩ := model parent used
      obtain ⟨w,hw,hwz⟩ := stable parent (List.mem_cons_of_mem _ used) z hz t List.mem_cons_self
      apply extend_model model hw
      rintro v hv ⟨u,hu,hv'⟩
      have here := covers v hv ⟨u.1,List.mem_map_of_mem hu,hv'⟩
      exact (((agrees_exact ..).mp hwz v here hv).symm).trans (pread v here)

theorem decide_on_order {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (order : RunningOrder ((tables f).map Prod.fst)) :
    emptyTable (close (tables f)) = false ↔ f.Satisfiable := by
  constructor
  · intro misses
    let ts := close (tables f)
    have kept : ∀ t ∈ ts, t.2 ≠ [] := by
      intro t ht empty
      have hit : emptyTable ts = true := List.any_eq_true.mpr ⟨t,ht,by simp [empty]⟩
      have impossible := misses.symm.trans hit
      contradiction
    have shape : RunningOrder (ts.map Prod.fst) := by simpa only [ts,scope_close] using order
    obtain ⟨a,model⟩ := gluing ts shape kept (close_fixed _)
    exact ⟨a,(tables_exact width a).mp ((models_close _ a).mp model)⟩
  · rintro ⟨a,model⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    exact empty_rejects hit a ((models_close _ a).mpr ((tables_exact width a).mpr model))

def border (ns : Names) (rest : List Names) : Names :=
  ns.filter fun v => rest.any fun ms => ms.contains v

def fits (ns : Names) (rest : List Names) : Bool :=
  let shared := border ns rest
  shared.isEmpty || rest.any (fun parent => shared.all parent.contains)

theorem fits_exact (ns : Names) (rest : List Names) : fits ns rest = true ↔
    (∀ v ∈ ns, ∀ ms ∈ rest, v ∉ ms) ∨
      ∃ parent ∈ rest, ∀ v ∈ ns, (∃ ms ∈ rest, v ∈ ms) → v ∈ parent := by
  have shared (v : Nat) : v ∈ border ns rest ↔ v ∈ ns ∧ ∃ ms ∈ rest, v ∈ ms := by
    simp only [border,List.mem_filter,List.any_eq_true,List.contains_iff_mem]
  simp only [fits,Bool.or_eq_true,List.isEmpty_iff,List.any_eq_true,List.all_eq_true,List.contains_iff_mem]
  constructor
  · rintro (none | ⟨parent,chosen,includes⟩)
    · refine Or.inl fun v hv ms hm inMs => ?_
      have h := (shared v).mpr ⟨hv,ms,hm,inMs⟩
      simp [none] at h
    · exact Or.inr ⟨parent,chosen,fun v hv found => includes v ((shared v).mpr ⟨hv,found⟩)⟩
  · rintro (none | ⟨parent,chosen,includes⟩)
    · exact Or.inl (List.eq_nil_iff_forall_not_mem.mpr fun v hv => by
        obtain ⟨here,ms,hm,there⟩ := (shared v).mp hv
        exact none v here ms hm there)
    · exact Or.inr ⟨parent,chosen,fun v hv => (shared v).mp hv |>.elim (includes v)⟩

abbrev OrderState := Bool × List Names

def orderStep (s : OrderState) : OrderState :=
  match s.2 with
  | [] => s
  | ns :: rest => (s.1 && fits ns rest,rest)

def checkOrder (ss : List Names) : Bool := ((orderStep^[ss.length]) (true,ss)).1

theorem checkOrder_exact (ss : List Names) : checkOrder ss = true ↔ RunningOrder ss := by
  have scan (ss : List Names) (flag : Bool) : ((orderStep^[ss.length]) (flag,ss)).1 = true ↔
      flag = true ∧ RunningOrder ss := by
    induction ss generalizing flag with
    | nil => simp [RunningOrder]
    | cons ns rest ih =>
      change ((orderStep^[rest.length+1]) (flag,ns :: rest)).1 = true ↔ _
      rw [Function.iterate_succ_apply]
      change ((orderStep^[rest.length]) (flag && fits ns rest,rest)).1 = true ↔ _
      simp only [ih,Bool.and_eq_true,fits_exact,RunningOrder]
      tauto
  simpa only [checkOrder,true_and] using scan ss true

end CanonicalResidual.ScopeConsistency
