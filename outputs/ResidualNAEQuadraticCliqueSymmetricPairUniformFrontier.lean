import ResidualNAEQuadraticCliqueSymmetricPairJointEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open RootDebit (symmetricBias)

set_option maxHeartbeats 1900000

abbrev Layer := List (List Key)
abbrev Review := List Key × Option (List Key)
abbrev Frontier := Option (List Key) × Layer

def extend (ps ds : List Key) (r : Key) : List Key :=
  ps.filter (fun p => (p == r) || ds.contains p)

def review (es : List Coupling) (ps : List Key) (layer : Layer) : List Review :=
  layer.map fun ds => (ds,obstruction es (remain ps ds))

def found (rs : List Review) : Option (List Key) :=
  (rs.find? (fun r => r.2.isNone)).map Prod.fst

def grow (ps : List Key) (rs : List Review) : Layer :=
  (rs.flatMap fun r => r.2.elim [] (fun b => b.map (extend ps r.1))).eraseDups

def keep (cap : Nat) (xs : Layer) : Layer := if xs.length ≤ cap then xs else []

def advance (cap : Nat) (es : List Coupling) (ps : List Key) (s : Frontier) : Frontier :=
  if s.1.isSome then s
  else
    let rs := review es ps s.2
    (found rs).elim (none,keep cap (grow ps rs)) (fun pins => (some pins,[]))

def start : Frontier := (none,[[]])

def explore (cap : Nat) (es : List Coupling) (ps : List Key) : Frontier :=
  (advance cap es ps)^[ps.length+1] start

theorem extend_mem {ps ds : List Key} {p r : Key} :
    p ∈ extend ps ds r ↔ p ∈ ps ∧ (p = r ∨ p ∈ ds) := by simp [extend]

theorem grow_mem {es : List Coupling} {ps : List Key} {layer : Layer} {ds : List Key} :
    ds ∈ grow ps (review es ps layer) ↔ ∃ prior ∈ layer, ∃ b,
      obstruction es (remain ps prior) = some b ∧ ∃ p ∈ b, ds = extend ps prior p := by
  unfold grow review
  rw [List.mem_eraseDups,List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,next⟩
    obtain ⟨prior,inLayer,rfl⟩ := List.mem_map.mp hr
    cases obs : obstruction es (remain ps prior) with
    | none => simp [obs] at next
    | some b =>
      rw [obs,Option.elim_some] at next
      obtain ⟨p,present,rfl⟩ := List.mem_map.mp next
      exact ⟨prior,inLayer,b,obs,p,present,rfl⟩
  · rintro ⟨prior,inLayer,b,obs,p,hp,rfl⟩
    refine ⟨(prior,obstruction es (remain ps prior)),List.mem_map_of_mem inLayer,?_⟩
    rw [obs,Option.elim_some]
    exact List.mem_map_of_mem hp

theorem found_sound {es : List Coupling} {ps : List Key} {layer : Layer} {ds : List Key}
    (h : found (review es ps layer) = some ds) :
    ds ∈ layer ∧ obstruction es (remain ps ds) = none := by
  unfold found at h
  cases hit : (review es ps layer).find? (fun r => r.2.isNone) with
  | none => simp [hit] at h
  | some r =>
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    have yes := List.find?_some hit
    obtain rfl := Option.some.inj (by simpa [hit] using h : some p = some ds)
    exact ⟨seen,Option.isNone_iff_eq_none.mp yes⟩

theorem found_complete {es : List Coupling} {ps : List Key} {layer : Layer} {ds : List Key}
    (inLayer : ds ∈ layer) (no : obstruction es (remain ps ds) = none) :
    ∃ x, found (review es ps layer) = some x := by
  unfold found
  cases h : (review es ps layer).find? (fun r => r.2.isNone) with
  | none =>
    have seen : (ds,obstruction es (remain ps ds)) ∈ review es ps layer := List.mem_map_of_mem inLayer
    have off := List.find?_eq_none.mp h _ seen
    simp [no] at off
  | some r => exact ⟨r.1,rfl⟩

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x List.mem_cons_self
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem grow_width (es : List Coupling) (ps : List Key) (layer : Layer) :
    (grow ps (review es ps layer)).length ≤ 6*layer.length := by
  unfold grow
  apply (List.eraseDups_sublist _).length_le.trans
  rw [List.length_flatMap]
  have bound (r : Review) (hr : r ∈ review es ps layer) :
      (r.2.elim [] (fun b => b.map (extend ps r.1))).length ≤ 6 := by
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    cases ob : obstruction es (remain ps d) with
    | none => simp
    | some b => simpa only [ob,Option.elim_some,List.length_map] using (obstruction_sound ob).2.size
  have all := sum_bound (review es ps layer) (fun r =>
    (r.2.elim [] (fun b => b.map (extend ps r.1))).length) 6 bound
  simpa only [review,List.length_map,Nat.mul_comm] using all

private theorem keep_subset (cap : Nat) (layer : Layer) : keep cap layer ⊆ layer := by
  unfold keep
  split
  · exact fun _ h => h
  · simp

theorem keep_width (cap : Nat) (layer : Layer) : (keep cap layer).length ≤ cap := by
  unfold keep
  split
  · assumption
  · simp

theorem keep_shrinks (cap : Nat) (layer : Layer) : (keep cap layer).length ≤ layer.length := by
  by_cases h : layer.length ≤ cap <;> simp [keep,h]

theorem advance_width (cap : Nat) (es : List Coupling) (ps : List Key) (s : Frontier) :
    (advance cap es ps s).2.length ≤ 6*s.2.length := by
  cases h : s.1 with
  | some d => simp [advance,h]; omega
  | none =>
    cases ans : found (review es ps s.2) with
    | some d => simp [advance,h,ans]
    | none => simpa only [advance,h,Option.isSome_none,Bool.false_eq_true,ite_false,ans,Option.elim_none]
        using (keep_shrinks cap (grow ps (review es ps s.2))).trans (grow_width es ps s.2)

theorem advance_within_cap (cap : Nat) (es : List Coupling) (ps : List Key) (s : Frontier)
    (old : s.2.length ≤ max 1 cap) : (advance cap es ps s).2.length ≤ max 1 cap := by
  cases h : s.1 with
  | some d => simpa [advance,h] using old
  | none =>
    cases ans : found (review es ps s.2) with
    | some d => simp [advance,h,ans]
    | none => simpa [advance,h,ans] using
        (keep_width cap (grow ps (review es ps s.2))).trans (Nat.le_max_right 1 cap)

theorem advance_fixed {cap : Nat} {es : List Coupling} {ps ds : List Key} {s : Frontier}
    (h : s.1 = some ds) : advance cap es ps s = s := by simp [advance,h]

private theorem extend_perm {ps ds : List Key} {p : Key} (nd : ps.Nodup) (du : ds.Nodup)
    (sub : ds ⊆ ps) (live : p ∈ ps) (fresh : p ∉ ds) : (extend ps ds p).Perm (p::ds) := by
  apply (List.perm_ext_iff_of_nodup (nd.filter _) (List.nodup_cons.mpr ⟨fresh,du⟩)).mpr
  intro q
  constructor
  · intro h
    exact List.mem_cons.mpr (extend_mem.mp h).2
  · intro h
    rcases List.mem_cons.mp h with rfl | seen
    · exact extend_mem.mpr ⟨live,.inl rfl⟩
    · exact extend_mem.mpr ⟨sub seen,.inr seen⟩

private def Clean (ps : List Key) (i : Nat) (s : Frontier) : Prop :=
  ∀ d ∈ s.2, d ⊆ ps ∧ d.Nodup ∧ d.length ≤ i

theorem clean_step {cap i : Nat} {es : List Coupling} {ps : List Key} {s : Frontier}
    (nd : ps.Nodup) (ready : Clean ps i s) : Clean ps (i+1) (advance cap es ps s) := by
  cases old : s.1 with
  | some p =>
    simp only [advance,old,Option.isSome_some,ite_true]
    intro d h
    obtain ⟨sub,du,l⟩ := ready d h
    exact ⟨sub,du,l.trans (Nat.le_succ _)⟩
  | none =>
    cases ans : found (review es ps s.2) with
    | some p => simp [Clean,advance,old,ans]
    | none =>
      simp only [Clean,advance,old,Option.isSome_none,Bool.false_eq_true,ite_false,ans,Option.elim_none]
      intro d h
      obtain ⟨prev,pv,b,obs,p,hp,rfl⟩ := grow_mem.mp (keep_subset _ _ h)
      obtain ⟨sub,du,size⟩ := ready prev pv
      obtain ⟨live,fresh⟩ := remain_mem.mp ((obstruction_sound obs).1 hp)
      have count := (extend_perm nd du sub live fresh).length_eq
      exact ⟨fun _ x => (extend_mem.mp x).1,nd.filter _,by simp only [List.length_cons] at count; omega⟩

theorem clean_from_start (cap : Nat) (es : List Coupling) (ps : List Key) (nd : ps.Nodup) (i : Nat) :
    Clean ps i ((advance cap es ps)^[i] start) := by
  induction i with
  | zero => simp [Clean,start]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact clean_step nd ih

private theorem width_from_start (cap : Nat) (es : List Coupling) (ps : List Key) (i : Nat) :
    ((advance cap es ps)^[i] start).2.length ≤ 6^i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,Nat.mul_comm (6^i) 6]
    exact (advance_width cap es ps _).trans (Nat.mul_le_mul_left _ ih)

private theorem resolved_step {cap i : Nat} {es : List Coupling} {ps : List Key} {s : Frontier}
    (sym : symmetricBias es ps = true) (ready : Clean ps i s)
    (old : ∀ d, s.1 = some d → d.Nodup ∧ d ⊆ ps ∧ d.length ≤ i ∧ Stable es (remain ps d)) :
    ∀ d, (advance cap es ps s).1 = some d → d.Nodup ∧ d ⊆ ps ∧ d.length ≤ i+1 ∧ Stable es (remain ps d) := by
  intro d h
  cases prev : s.1 with
  | some q =>
    rw [advance_fixed prev] at h
    obtain ⟨du,sub,len,ok⟩ := old d h
    exact ⟨du,sub,len.trans (Nat.le_succ _),ok⟩
  | none =>
    cases ans : found (review es ps s.2) with
    | none => simp [advance,prev,ans] at h
    | some q =>
      simp only [advance,prev,Option.isSome_none,Bool.false_eq_true,ite_false,ans,Option.elim_some] at h
      obtain rfl := Option.some.inj h
      obtain ⟨seen,no⟩ := found_sound ans
      obtain ⟨sub,du,len⟩ := ready q seen
      have tailSym : symmetricBias es (remain ps q) = true := symmetric_sub sym List.filter_sublist.subset
      exact ⟨du,sub,len.trans (Nat.le_succ _),no_obstruction_stable tailSym no⟩

private theorem resolved_from_start {cap i : Nat} {es : List Coupling} {ps d : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (hit : ((advance cap es ps)^[i] start).1 = some d) :
    d.Nodup ∧ d ⊆ ps ∧ d.length ≤ i ∧ Stable es (remain ps d) := by
  induction i generalizing d with
  | zero => cases hit
  | succ i ih =>
    rw [Function.iterate_succ_apply'] at hit
    exact resolved_step sym (clean_from_start cap es ps nd i) (fun _ h => ih h) d hit

theorem resolve_sound {cap : Nat} {es : List Coupling} {ps pins : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (h : (explore cap es ps).1 = some pins) :
    pins.Nodup ∧ pins ⊆ ps ∧ Stable es (remain ps pins) := by
  obtain ⟨a,b,_,c⟩ := resolved_from_start sym nd h
  exact ⟨a,b,c⟩

private theorem needs_hit {es : List Coupling} {ps ds target b : List Key}
    (obs : obstruction es (remain ps ds) = some b) (good : Stable es (remain ps target)) :
    ∃ p ∈ b, p ∈ target := by
  have ⟨sub,w⟩ := obstruction_sound obs
  by_contra h
  exact w.persists _ (fun p hp => remain_mem.mpr ⟨(remain_mem.mp (sub hp)).1,
    fun present => h ⟨p,hp,present⟩⟩) good

theorem explore_complete {cap : Nat} {es : List Coupling} {ps target : List Key}
    (sym : symmetricBias es ps = true) (nd : ps.Nodup)
    (targetNd : target.Nodup) (targetSub : target ⊆ ps) (good : Stable es (remain ps target))
    (enough : 6^target.length ≤ cap) :
    ∃ pins, (explore cap es ps).1 = some pins ∧ pins.length ≤ target.length := by
  let atLevel (i : Nat) := (advance cap es ps)^[i] start
  have visits (i : Nat) (h : i ≤ target.length) :
      (∃ d, (atLevel i).1 = some d ∧ d.length ≤ i) ∨
        ∃ d ∈ (atLevel i).2, d ⊆ target ∧ d.length = i := by
    induction i with
    | zero => exact .inr ⟨[],List.mem_cons_self,by simp,rfl⟩
    | succ i ih =>
      have step : atLevel (i+1) = advance cap es ps (atLevel i) := Function.iterate_succ_apply' ..
      rcases ih (Nat.le_of_succ_le h) with ⟨d,hit,size⟩ | ⟨d,seen,sub,size⟩
      · exact .inl ⟨d,by rw [step,advance_fixed hit]; exact hit,size.trans (Nat.le_succ _)⟩
      · cases current : (atLevel i).1 with
        | some p =>
          have clean := clean_from_start cap es ps nd i
          have atPrev := (resolved_from_start sym nd current).2.2.1
          exact .inl ⟨p,by rw [step,advance_fixed current]; exact current,atPrev.trans (Nat.le_succ _)⟩
        | none =>
          let rs := review es ps (atLevel i).2
          cases hit : found rs with
          | some p =>
            have hp := (found_sound hit).1
            have sz := (clean_from_start cap es ps nd i p hp).2.2
            have hit' : found (review es ps (atLevel i).2) = some p := hit
            exact .inl ⟨p,by simp [step,advance,current,hit'],sz.trans (Nat.le_succ _)⟩
          | none =>
            cases obs : obstruction es (remain ps d) with
            | none =>
              obtain ⟨q,hq⟩ := found_complete seen obs
              rw [hit] at hq
              cases hq
            | some b =>
              obtain ⟨p,hp,pt⟩ := needs_hit obs good
              have hchild : extend ps d p ∈ grow ps rs :=
                grow_mem.mpr ⟨d,seen,b,obs,p,hp,rfl⟩
              have enoughNow : (grow ps rs).length ≤ cap := by
                apply (grow_width es ps _).trans
                apply (Nat.mul_le_mul_left 6 (width_from_start cap es ps i)).trans
                rw [Nat.mul_comm 6 (6^i),← pow_succ]
                exact (Nat.pow_le_pow_right (by decide) h).trans enough
              have stays : extend ps d p ∈ (atLevel (i+1)).2 := by
                rw [step]
                have hit' : found (review es ps (atLevel i).2) = none := hit
                have bound : (grow ps (review es ps (atLevel i).2)).length ≤ cap := enoughNow
                simpa only [advance,current,Option.isSome_none,Bool.false_eq_true,ite_false,
                  hit',Option.elim_none,keep,bound,ite_true] using hchild
              obtain ⟨source,du,sz⟩ := clean_from_start cap es ps nd i d seen
              obtain ⟨live,fresh⟩ := remain_mem.mp ((obstruction_sound obs).1 hp)
              have count := (extend_perm nd du source live fresh).length_eq
              exact .inr ⟨extend ps d p,stays,fun _ hq =>
                ((extend_mem.mp hq).2.elim (fun same => same.symm ▸ pt) (fun seen => sub seen)),
                by simpa only [List.length_cons,size] using count⟩
  have targets : target.length ≤ ps.length := (targetNd.subperm targetSub).length_le
  have terminal (j : Nat) {d : List Key} (h : (atLevel j).1 = some d) (bound : j ≤ ps.length+1) :
      (explore cap es ps).1 = some d := by
    have sum : ps.length+1 = (ps.length+1-j)+j := by omega
    unfold explore
    rw [sum,Function.iterate_add_apply,Function.iterate_fixed (advance_fixed h)]
    exact h
  rcases visits target.length le_rfl with ⟨d,hit,len⟩ | ⟨d,seen,sub,same⟩
  · exact ⟨d,terminal _ hit (targets.trans (Nat.le_succ _)),len⟩
  · have du := (clean_from_start cap es ps nd target.length d seen).2.1
    have perm : d.Perm target := (du.subperm sub).perm_of_length_le same.ge
    have rem : remain ps d = remain ps target := by
      unfold remain
      apply List.filter_congr
      intro p _
      exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by simpa only [List.contains_iff_mem] using perm.mem_iff))
    have tailSym : symmetricBias es (remain ps d) = true := symmetric_sub sym List.filter_sublist.subset
    have no : obstruction es (remain ps d) = none :=
      (obstruction_complete tailSym).mpr (rem ▸ good)
    obtain ⟨out,yes⟩ := found_complete seen no
    have hlen := (clean_from_start cap es ps nd target.length out (found_sound yes).1).2.2
    have next : atLevel (target.length+1) = advance cap es ps (atLevel target.length) :=
      Function.iterate_succ_apply' ..
    cases old : (atLevel target.length).1 with
    | some prior =>
      exact ⟨prior,terminal _ old (targets.trans (Nat.le_succ _)),(resolved_from_start sym nd old).2.2.1⟩
    | none =>
      have hit : (atLevel (target.length+1)).1 = some out := by simp [next,advance,old,yes]
      exact ⟨out,terminal _ hit (Nat.add_le_add_right targets 1),hlen⟩

#print axioms grow_mem
#print axioms grow_width
#print axioms resolve_sound
#print axioms explore_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
