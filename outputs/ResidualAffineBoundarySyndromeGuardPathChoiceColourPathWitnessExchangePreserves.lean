import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeShortest

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def Offered (q : Query) (old : Picks) (r : Nat) (p : Pick) : Prop :=
  p ∈ choices q r ∨ ∃ s ∈ old,p ∈ choices q s.1

theorem outgoing_source {q : Query} {old : Picks} {p : Pick} {e : Edge}
    (h : e ∈ outgoing q old p) : e.1 = p := by
  dsimp only [outgoing] at h
  split at h
  · rcases List.mem_singleton.mp h with rfl
    rfl
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl

theorem edge_local {q : Query} {old : Picks} {r : Nat} {p : Pick} {link : Option Nat} :
    (p,link) ∈ edges q old r ↔ Offered q old r p ∧ (p,link) ∈ outgoing q old p := by
  have offered (x : Pick) : x ∈ choices q r ++ old.flatMap (fun s => choices q s.1) ↔
      Offered q old r x := by simp only [List.mem_append,List.mem_flatMap,Offered]
  constructor
  · intro h
    obtain ⟨s,site,selected⟩ := List.mem_flatMap.mp h
    have same : p = s := outgoing_source selected
    subst s
    exact ⟨(offered p).mp site,selected⟩
  · rintro ⟨site,selected⟩
    exact List.mem_flatMap.mpr ⟨p,(offered p).mpr site,selected⟩

theorem terminal_edge {q : Query} {old : Picks} {r : Nat} {p : Pick} :
    (p,none) ∈ edges q old r ↔ Offered q old r p ∧ free q.1 (rowsAt q old) (equationAt q p) = true := by
  rw [edge_local]
  cases h : free q.1 (rowsAt q old) (equationAt q p) <;> simp [outgoing,h,List.mem_map]

theorem hop_edge {q : Query} {old : Picks} {r : Nat} {p : Pick} {t : Nat} :
    (p,some t) ∈ edges q old r ↔ Offered q old r p ∧
      free q.1 (rowsAt q old) (equationAt q p) = false ∧
      ∃ s i, old[i]? = some s ∧ s.1 = t ∧
        free q.1 (rowsAt q (old.eraseIdx i)) (equationAt q p) = true := by
  rw [edge_local]
  apply and_congr Iff.rfl
  cases h : free q.1 (rowsAt q old) (equationAt q p)
  · simp only [outgoing,h,Bool.false_eq_true,ite_false,true_and,List.mem_map]
    constructor
    · rintro ⟨⟨s,i⟩,filter,eq⟩
      obtain ⟨inOld,ok⟩ := List.mem_filter.mp filter
      exact ⟨s,i,List.mem_zipIdx_iff_getElem?.mp inOld,by simpa using congrArg Prod.snd eq,ok⟩
    · rintro ⟨s,i,inOld,rfl,ok⟩
      exact ⟨(s,i),List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr inOld,ok⟩,rfl⟩
  · simp [outgoing,h]

theorem row_mem_erase {old : Picks} {p removed : Pick} {i : Nat}
    (used : p ∈ old) (read : old[i]? = some removed) (distinct : p.1 ≠ removed.1) :
    p ∈ old.eraseIdx i := by
  obtain ⟨j,pick⟩ := List.mem_iff_getElem?.mp used
  refine List.mem_eraseIdx_iff_getElem?.mpr ⟨j,fun eq => distinct ?_,pick⟩
  exact congrArg Prod.fst (Option.some.inj ((eq ▸ pick).symm.trans read))

private theorem free_false_of_mem {h base : Equations} {e : Eqn} (used : e ∈ base) :
    free h base e = false :=
  (blocked_iff h base e).mpr (fun _ _ kill => kill e used)

theorem universal_sublist {h as bs : Equations} (sub : as.Sublist bs)
    (all : Universal h bs) : Universal h as := by
  induction sub with
  | slnil => exact all
  | cons e _ ih => exact ih ((universal_cons ..).mp all).1
  | cons_cons e keep ih =>
    obtain ⟨tail,free⟩ := (universal_cons ..).mp all
    obtain ⟨d,bit,hzero,zero⟩ := (free_exact ..).mp free
    exact (universal_cons ..).mpr ⟨ih tail,(free_exact ..).mpr
      ⟨d,bit,hzero,fun w hw => zero w (keep.subset hw)⟩⟩

private theorem earlier_blocked {q : Query} {old : Picks} {r : Nat} {p : Pick} {n : Nat}
    (offer : Offered q old r p) (depth : Depth (edges q old r) p.1 n) (later : 0 < n) :
    free q.1 (rowsAt q old) (equationAt q p) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact no_short_terminal depth later (terminal_edge.mpr ⟨offer,yes⟩)

private theorem earlier_cannot_replace {q : Query} {old : Picks} {r : Nat} {p s : Pick} {i m n : Nat}
    (offer : Offered q old r p) (depth : Depth (edges q old r) p.1 n)
    (target : CanReach (edges q old r) m s.1) (short : m+1 ≤ n) (slot : old[i]? = some s) :
    free q.1 (rowsAt q (old.eraseIdx i)) (equationAt q p) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have noExit := earlier_blocked offer depth (by omega)
  exact no_short_hop depth target short (hop_edge.mpr ⟨offer,noExit,s,i,slot,rfl,yes⟩)

/-- In the forward order of the route, each chosen direction kills all retained
    old rows and all earlier arrivals. A shortcut would contradict their first
    marking rounds. -/
private theorem path_universal {q : Query} {old : Picks} {r source n : Nat} {es : Edges}
    (run : Shortest (edges q old r) source n es) (chosen retained : Picks)
    (stays : ∀ p ∈ retained,p ∈ old ∧ ∀ e ∈ es,e.1.1 ≠ p.1)
    (earlier : ∀ p ∈ chosen,Offered q old r p ∧ ∃ m > n,Depth (edges q old r) p.1 m)
    (base : Universal q.1 (rowsAt q (chosen ++ retained))) :
    Universal q.1 (rowsAt q ((es.reverse.map Prod.fst ++ chosen) ++ retained)) := by
  induction run generalizing chosen with
  | @terminal p d read =>
    have used := ((Shortest.terminal d read).sources.2 (p,none) (by simp)).1
    obtain ⟨_,pivot⟩ := terminal_edge.mp used
    have extension : free q.1 (rowsAt q (chosen ++ retained)) (equationAt q p) = true := by
      apply transfer_free pivot
      intro e used
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
      rcases List.mem_append.mp hc with prior | kept
      · obtain ⟨offer,m,many,depth⟩ := earlier c prior
        exact earlier_blocked offer depth many
      · exact free_false_of_mem (List.mem_map_of_mem (stays c kept).1)
    have next := (universal_cons q.1 (rowsAt q (chosen ++ retained)) (equationAt q p)).mpr ⟨base,extension⟩
    simpa [rowsAt] using next
  | @hop p target k restEdges d read rest ih =>
    have hit := ((Shortest.hop d read rest).sources.2 (p,some target) (by simp)).1
    obtain ⟨offer,_,s,i,slot,source,pivot⟩ := hop_edge.mp hit
    have keptAway (c : Pick) (hc : c ∈ retained) : c.1 ≠ s.1 := by
      obtain ⟨e,used,eq⟩ := rest.sources.1
      have apart := (stays c hc).2 e (List.mem_cons_of_mem _ used)
      rw [eq,← source] at apart
      exact Ne.symm apart
    have extension : free q.1 (rowsAt q (chosen ++ retained)) (equationAt q p) = true := by
      apply transfer_free pivot
      intro e used
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
      rcases List.mem_append.mp hc with prior | kept
      · obtain ⟨visible,m,many,depth⟩ := earlier c prior
        have reaches := rest.depth.1
        rw [← source] at reaches
        exact earlier_cannot_replace visible depth reaches (by omega) slot
      · have left := row_mem_erase (stays c kept).1 slot (keptAway c kept)
        exact free_false_of_mem (List.mem_map_of_mem left)
    have all : Universal q.1 (rowsAt q ((p::chosen) ++ retained)) :=
      (universal_cons ..).mpr ⟨base,extension⟩
    have before : ∀ c ∈ p::chosen,Offered q old r c ∧ ∃ m > k,Depth (edges q old r) c.1 m := by
      intro c listed
      rcases List.mem_cons.mp listed with rfl | older
      · exact ⟨offer,k+1,by omega,d⟩
      · obtain ⟨vis,m,lt,depth⟩ := earlier c older
        exact ⟨vis,m,by omega,depth⟩
    have step := ih (p::chosen)
      (fun c hc => ⟨(stays c hc).1,fun e he => (stays c hc).2 e (List.mem_cons_of_mem _ he)⟩)
      before all
    simpa [List.reverse_cons,List.map_append,List.append_assoc] using step

theorem replaceAlong_exists {q : Query} {old : Picks} {r : Nat}
    (h : known (close (edges q old r)) r = true) :
    ∃ out,replaceAlong q old r = some out := by
  obtain ⟨n,room,es,run⟩ := close_has_shortest h
  let route := es.reverse.map Prod.fst
  exact ⟨route ++ old.filter (fun p => !((route.map Prod.fst).contains p.1)),
    by simp [replaceAlong,run.follow room,route]⟩

private theorem no_follow {pool : Edges} {r : Nat} (absent : known (close pool) r = false) :
    follow pool r = (some r,[]) := by
  have no : mark (close pool) r = none := by simpa [known] using absent
  have fixed : step (close pool) (some r,[]) = (some r,[]) := by simp [step,no]
  exact Function.iterate_fixed fixed _

theorem replaceAlong_known {q : Query} {old out : Picks} {r : Nat}
    (hit : replaceAlong q old r = some out) : known (close (edges q old r)) r = true := by
  cases h : known (close (edges q old r)) r
  · simp [replaceAlong,no_follow h] at hit
  · rfl

theorem replaceAlong_independent {q : Query} {old out : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (oldIndependent : independent q.1 (rowsAt q old) = true)
    (hit : replaceAlong q old r = some out) : independent q.1 (rowsAt q out) = true := by
  obtain ⟨n,room,es,run⟩ := close_has_shortest (replaceAlong_known hit)
  let route := es.reverse.map Prod.fst
  let retained := old.filter (fun p => !((route.map Prod.fst).contains p.1))
  have layout : out = route ++ retained := by
    have read := run.follow room
    simpa [replaceAlong,read,route,retained,eq_comm] using hit
  have subset : (rowsAt q retained).Sublist (rowsAt q old) := (List.filter_sublist ..).map _
  have initial : Universal q.1 (rowsAt q ([] ++ retained)) :=
    universal_sublist subset ((independence_exact ..).mpr ⟨ambient,oldIndependent⟩)
  have stays (p : Pick) (hp : p ∈ retained) : p ∈ old ∧ ∀ e ∈ es,e.1.1 ≠ p.1 := by
    obtain ⟨used,keep⟩ := List.mem_filter.mp hp
    refine ⟨used,fun e he equal => ?_⟩
    have listed : p.1 ∈ route.map Prod.fst := List.mem_map.mpr
      ⟨e.1,List.mem_map_of_mem (List.mem_reverse.mpr he),equal⟩
    change !((route.map Prod.fst).contains p.1) = true at keep
    rw [List.contains_iff_mem.mpr listed] at keep
    contradiction
  have all := path_universal run [] retained stays (by simp) initial
  rw [layout]
  exact ((independence_exact ..).mp (by simpa [route] using all)).2


private theorem recovery_shape {q : Query} {old out : Picks} {r : Nat}
    (hit : replaceAlong q old r = some out) :
    ∃ n es,Shortest (edges q old r) r n es ∧
      let route := es.reverse.map Prod.fst
      out = route ++ old.filter (fun p => !((route.map Prod.fst).contains p.1)) := by
  obtain ⟨n,room,es,run⟩ := close_has_shortest (replaceAlong_known hit)
  exact ⟨n,es,run,by simpa [replaceAlong,run.follow room,eq_comm] using hit⟩

private theorem catalog_row {q : Query} {p : Pick} (h : p ∈ catalog q) : p.1 < q.2.length := by
  obtain ⟨r,range,chosen⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp chosen
  exact List.mem_range.mp range

/-- Reconstruction inserts the missing row and preserves coverage of every old
    row. It retains only valid occurrences and never repeats a row. -/
theorem replaceAlong_rows {q : Query} {old out : Picks} {r : Nat}
    (catalogued : ∀ p ∈ old,p ∈ catalog q) (once : (old.map Prod.fst).Nodup)
    (hit : replaceAlong q old r = some out) :
    (∀ p ∈ out,p ∈ catalog q) ∧ (out.map Prod.fst).Nodup ∧
      ∀ t,t ∈ out.map Prod.fst ↔ t = r ∨ t ∈ old.map Prod.fst := by
  obtain ⟨n,es,run,rfl⟩ := recovery_shape hit
  let route := es.reverse.map Prod.fst
  let retained := old.filter (fun p => !((route.map Prod.fst).contains p.1))
  have routeCatalog (p : Pick) (used : p ∈ route) : p ∈ catalog q := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact edge_catalog (run.sources.2 e (List.mem_reverse.mp he)).1
  have catalogOut (p : Pick) (used : p ∈ route ++ retained) : p ∈ catalog q := by
    rcases List.mem_append.mp used with onRoute | kept
    · exact routeCatalog p onRoute
    · exact catalogued p (List.mem_filter.mp kept).1
  have distinct : (route.map Prod.fst).Nodup := by
    simpa [route,List.map_map,Function.comp_def] using
      (List.nodup_reverse.mpr run.unique_rows)
  have keptDistinct : (retained.map Prod.fst).Nodup :=
    once.sublist ((List.filter_sublist ..).map _)
  have noOverlap (p : Pick) (kept : p ∈ retained) : p.1 ∉ route.map Prod.fst := by
    intro clash
    have check := (List.mem_filter.mp kept).2
    change !((route.map Prod.fst).contains p.1) = true at check
    rw [List.contains_iff_mem.mpr clash] at check
    contradiction
  have newOnce : ((route ++ retained).map Prod.fst).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨distinct,keptDistinct,?_⟩
    intro t earlier u kept eq
    obtain ⟨p,still,rfl⟩ := List.mem_map.mp kept
    exact noOverlap p still (eq ▸ earlier)
  refine ⟨catalogOut,newOnce,?_⟩
  intro t
  rw [List.map_append,List.mem_append]
  constructor
  · rintro (new | kept)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp new
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      obtain ⟨offer,_⟩ := edge_local.mp (run.sources.2 e (List.mem_reverse.mp he)).1
      rcases offer with direct | ⟨prev,selected,alternative⟩
      · obtain ⟨i,_,same⟩ := List.mem_map.mp direct
        exact .inl (congrArg Prod.fst same.symm)
      · obtain ⟨i,_,same⟩ := List.mem_map.mp alternative
        have member : prev.1 ∈ old.map Prod.fst := List.mem_map_of_mem selected
        exact .inr (by rw [← congrArg Prod.fst same]; exact member)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp kept
      exact .inr (List.mem_map_of_mem (List.mem_filter.mp hp).1)
  · rintro (rfl | used)
    · obtain ⟨e,he,rfl⟩ := run.sources.1
      exact .inl (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_reverse.mpr he)))
    · by_cases moved : t ∈ route.map Prod.fst
      · exact .inl moved
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
        have keep : p ∈ retained := List.mem_filter.mpr ⟨hp,by simpa [List.contains_iff_mem] using moved⟩
        exact .inr (List.mem_map_of_mem keep)

theorem augment_eq_recovery {q : Query} {old : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (indep : independent q.1 (rowsAt q old) = true)
    (catalogued : ∀ p ∈ old,p ∈ catalog q) (once : (old.map Prod.fst).Nodup) :
    augment q old r = replaceAlong q old r := by
  cases h : replaceAlong q old r with
  | none => simp [augment,h]
  | some out =>
    obtain ⟨valid,unique,_⟩ := replaceAlong_rows catalogued once h
    have bound : (out.map Prod.fst).length ≤ (List.range q.2.length).length := by
      refine unique.length_le_of_subset ?_
      intro t used
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
      exact List.mem_range.mpr (catalog_row (valid p hp))
    have flags : (out.all fun p => (catalog q).contains p) = true :=
      List.all_eq_true.mpr (fun p hp => List.contains_iff_mem.mpr (valid p hp))
    have count : out.length ≤ q.2.length := by simpa only [List.length_map,List.length_range] using bound
    have test : (out.length ≤ q.2.length && (out.all fun p => (catalog q).contains p) &&
        independent q.1 (rowsAt q out)) = true := by
      rw [flags,replaceAlong_independent ambient indep h]
      simp [count]
    simp only [augment,h,Option.filter_some,test,ite_true]

theorem augment_reachable {q : Query} {old : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (indep : independent q.1 (rowsAt q old) = true)
    (catalogued : ∀ p ∈ old,p ∈ catalog q) (once : (old.map Prod.fst).Nodup) :
    (∃ out,augment q old r = some out) ↔ ∃ steps,CanReach (edges q old r) steps r := by
  rw [augment_eq_recovery ambient indep catalogued once,← close_all_routes]
  exact ⟨fun ⟨_,hit⟩ => replaceAlong_known hit,replaceAlong_exists⟩


theorem augment_adds_row {q : Query} {old out : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (indep : independent q.1 (rowsAt q old) = true)
    (valid : ∀ p ∈ old,p ∈ catalog q) (once : (old.map Prod.fst).Nodup)
    (fresh : r ∉ old.map Prod.fst) (hit : augment q old r = some out) :
    (out.map Prod.fst).Perm (r :: old.map Prod.fst) ∧ out.length = old.length+1 := by
  have accepted := (augment_eq_recovery ambient indep valid once).symm.trans hit
  obtain ⟨_,unique,shape⟩ := replaceAlong_rows valid once accepted
  have same : (out.map Prod.fst).Perm (r :: old.map Prod.fst) :=
    (List.perm_ext_iff_of_nodup unique (List.nodup_cons.mpr ⟨fresh,once⟩)).mpr
      (fun t => (shape t).trans List.mem_cons.symm)
  exact ⟨same,by simpa only [List.length_cons,List.length_map] using same.length_eq⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
