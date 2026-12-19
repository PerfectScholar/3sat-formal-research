import ResidualScopeConsistencyGreatest
import ResidualSameScopeBinaryClosureSolve

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScopeMarginals

open Cslib.Logic.PL
open SameScopeTrim (Table value words_complete)
open ScopeConsistency (Tables Models Reads RunningOrder step close models_close agrees_exact
  step_fixed_iff close_fixed scope_close)
open BoundaryStates (Fits PairTests MajorityClosed extendFromPairTests)

set_option maxHeartbeats 6500000

def Stable (ts : Tables) : Prop :=
  ∀ t ∈ ts, ∀ w ∈ t.2, ∀ u ∈ ts, ∃ z ∈ u.2, ScopeConsistency.agrees t u w z = true

def Keeps (ts : Tables) (b a : Nat → Bool) : Prop :=
  ∀ t ∈ ts, ∀ v ∈ t.1,b v = a v

private theorem paste_word {t : Table} {ts : Tables} {a : Nat → Bool} (model : Models ts a)
    {w : List Bool} (used : w ∈ t.2)
    (agrees : ∀ v ∈ t.1, (∃ u ∈ ts,v ∈ u.1) → value t.1 w v = a v) :
    ∃ b, Models (t :: ts) b ∧ Keeps ts b a ∧ ∀ v ∈ t.1,b v = value t.1 w v := by
  let b (v : Nat) := if v ∈ t.1 then value t.1 w v else a v
  have same : Keeps ts b a := by
    intro u hu v hv
    by_cases h : v ∈ t.1
    · simp [b,h,agrees v h ⟨u,hu,hv⟩]
    · simp [b,h]
  have exactOn (v : Nat) (hv : v ∈ t.1) : b v = value t.1 w v := by simp [b,hv]
  refine ⟨b,?_,same,exactOn⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | tail
  · exact ⟨w,used,fun v hv => (exactOn v hv).symm⟩
  · obtain ⟨z,hz,read⟩ := model u tail
    exact ⟨z,hz,fun v hv => (read v hv).trans (same u tail v hv).symm⟩

theorem word_extends (ts : Tables) (ordered : RunningOrder (ts.map Prod.fst)) (stable : Stable ts)
    {t : Table} (present : t ∈ ts) {w : List Bool} (word : w ∈ t.2) :
    ∃ a,Models ts a ∧ ∀ v ∈ t.1,value t.1 w v = a v := by
  induction ts generalizing t w with
  | nil => simp at present
  | cons head tail ih =>
    have reduced : Stable tail := fun u hu z hz q hq =>
      stable u (List.mem_cons_of_mem _ hu) z hz q (List.mem_cons_of_mem _ hq)
    have restOrder := ordered.1
    have link := ordered.2
    rcases List.mem_cons.mp present with rfl | inTail
    · rcases link with disjoint | ⟨ns,old,covers⟩
      · have all : ∀ u ∈ tail,u.2 ≠ [] := by
          intro u hu
          obtain ⟨z,h,_⟩ := stable t List.mem_cons_self w word u (List.mem_cons_of_mem _ hu)
          exact List.ne_nil_of_mem h
        obtain ⟨a,model⟩ := ScopeConsistency.gluing tail restOrder all ((step_fixed_iff _).mpr reduced)
        obtain ⟨b,good,_,exactOn⟩ := paste_word model word (by
          rintro v hv ⟨u,hu,occurs⟩
          exact (disjoint v hv u.1 (List.mem_map_of_mem hu) occurs).elim)
        exact ⟨b,good,fun v hv => (exactOn v hv).symm⟩
      · obtain ⟨parent,hp,rfl⟩ := List.mem_map.mp old
        obtain ⟨z,hz,agree⟩ := stable t List.mem_cons_self w word parent (List.mem_cons_of_mem _ hp)
        obtain ⟨a,model,exactParent⟩ := ih restOrder reduced hp hz
        obtain ⟨b,good,_,exactOn⟩ := paste_word model word (by
          rintro v hv ⟨u,hu,occurs⟩
          have here := covers v hv ⟨u.1,List.mem_map_of_mem hu,occurs⟩
          exact ((agrees_exact ..).mp agree v hv here).trans (exactParent v here))
        exact ⟨b,good,fun v hv => (exactOn v hv).symm⟩
    · obtain ⟨a,model,exactTail⟩ := ih restOrder reduced inTail word
      have added : ∃ z ∈ head.2,∀ v ∈ head.1,(∃ u ∈ tail,v ∈ u.1) → value head.1 z v = a v := by
        rcases link with disjoint | ⟨ns,old,covers⟩
        · obtain ⟨z,hz,_⟩ := stable t (List.mem_cons_of_mem _ inTail) w word head List.mem_cons_self
          refine ⟨z,hz,?_⟩
          rintro v hv ⟨u,hu,occurs⟩
          exact (disjoint v hv u.1 (List.mem_map_of_mem hu) occurs).elim
        · obtain ⟨parent,hp,rfl⟩ := List.mem_map.mp old
          obtain ⟨p,hp',parentAgrees⟩ := model parent hp
          obtain ⟨z,hz,agree⟩ := stable parent (List.mem_cons_of_mem _ hp) p hp' head List.mem_cons_self
          refine ⟨z,hz,?_⟩
          rintro v hv ⟨u,hu,occurs⟩
          have here := covers v hv ⟨u.1,List.mem_map_of_mem hu,occurs⟩
          exact (((agrees_exact ..).mp agree v here hv).symm).trans (parentAgrees v here)
      obtain ⟨z,hz,matchHead⟩ := added
      obtain ⟨b,good,keeps,_⟩ := paste_word model hz matchHead
      exact ⟨b,good,fun v hv => (exactTail v hv).trans (keeps t inTail v hv).symm⟩

theorem closed_marginal {ts : Tables} (ordered : RunningOrder (ts.map Prod.fst))
    {t : Table} (present : t ∈ close ts) (a : Nat → Bool) :
    Reads t a ↔ ∃ b,Models ts b ∧ ∀ v ∈ t.1,b v = a v := by
  constructor
  · rintro ⟨w,word,same⟩
    obtain ⟨b,model,exactWord⟩ := word_extends (close ts) (by simpa only [scope_close] using ordered)
      ((step_fixed_iff _).mp (close_fixed ts)) present word
    exact ⟨b,(models_close ts b).mp model,fun v hv => (exactWord v hv).symm.trans (same v hv)⟩
  · rintro ⟨b,model,same⟩
    obtain ⟨w,kept,word⟩ := (models_close ts b).mpr model t present
    exact ⟨w,kept,fun v hv => (word v hv).trans (same v hv)⟩

open SameScopeTrim.BinaryClosure (binary binary_width binary_sound local_binary_included scaffold
  scaffold_width scaffold_sound wordFits wordFits_exact)

def checkLocal (t : Table) : Bool :=
  SameScopeTrim.words.all fun w => !(binary t).eval (value t.1 w) || wordFits t w

def check (ts : Tables) : Bool := ts.all checkLocal

private theorem reads_agree {t : Table} {a b : Nat → Bool} (same : ∀ v ∈ t.1,a v = b v) :
    Reads t a ↔ Reads t b := by
  constructor
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v hv => (h v hv).trans (same v hv)⟩
  · rintro ⟨w,used,h⟩
    exact ⟨w,used,fun v hv => (h v hv).trans (same v hv).symm⟩

private theorem binary_names {t : Table} {v : Nat} (used : v ∈ (binary t).vars) : v ∈ t.1 := by
  obtain ⟨r,hr,s,hs⟩ := CNF.mem_vars.mp used
  have letters := (PhaseJoin.AffineDenialFusion.shorts_mem.mp (List.mem_filter.mp hr).1).2 (v,s) hs
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp letters
  have pair : v = x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (congrArg Prod.fst) (congrArg Prod.fst)
  exact pair.symm ▸ hx

theorem checkLocal_exact {t : Table} (small : t.1.length ≤ 3) :
    checkLocal t = true ↔ ∀ a,(binary t).eval a = true → Reads t a := by
  constructor
  · intro accepted a good
    obtain ⟨w,hw,same⟩ := words_complete t.1 small a
    have result := List.all_eq_true.mp accepted w hw
    have evaluate : (binary t).eval (value t.1 w) = (binary t).eval a :=
      CNF.eval_congr (fun v hv => same v (binary_names hv))
    rw [evaluate,good] at result
    have fit : wordFits t w = true := by simpa using result
    exact (reads_agree same).mp ((wordFits_exact ..).mp fit)
  · intro law
    apply List.all_eq_true.mpr
    intro w _
    cases h : (binary t).eval (value t.1 w)
    · simp
    · have fit : wordFits t w = true := (wordFits_exact ..).mpr (law _ h)
      simp [fit]

theorem checkLocal_of_majority {t : Table} (small : t.1.length ≤ 3)
    (closed : MajorityClosed (Reads t)) : checkLocal t = true := by
  classical
  apply (checkLocal_exact small).mpr
  intro a sats
  let pins := t.1.map fun v => (v,a v)
  have info {l : Literal Nat} (used : l ∈ pins) : l.1 ∈ t.1 ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have tests : PairTests (Reads t) pins := by
    intro q short near
    by_contra impossible
    let row : Clause Nat := q.map Std.Sat.Literal.negate
    have guard (b : Nat → Bool) : row.eval b = false ↔ Fits b q := by
      simp only [row,Clause.eval_eq_false_iff,Fits,List.forall_mem_map]
      refine forall_congr' fun l => forall_congr' fun _ => ?_
      change b l.1 = !(!l.2) ↔ b l.1 = l.2
      rw [Bool.not_not]
    have no : row.eval a = false := (guard a).mpr fun l hl => (info (near l hl)).2
    have listed : row ∈ binary t := by
      apply local_binary_included (by simpa only [row,List.length_map] using short) ?_ ?_ ?_
      · intro l hl
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
        exact (info (near m hm)).1
      · apply Bool.eq_false_iff.mpr
        intro taut
        exact Bool.false_ne_true (no.symm.trans (SignedPropagationSubstitution.tautology_true row a taut))
      · intro b model
        apply Bool.eq_true_of_not_eq_false
        intro fails
        exact impossible ⟨b,model,(guard b).mp fails⟩
    exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp sats row listed))
  obtain ⟨b,model,keeps⟩ := extendFromPairTests _ closed pins tests
  exact (reads_agree (fun v hv => keeps (v,a v) (List.mem_map.mpr ⟨v,hv,rfl⟩))).mp model

def Small (ts : Tables) : Prop := ∀ t ∈ ts,t.1.length ≤ 3

theorem check_sound {ts : Tables} (small : Small ts) (checked : check ts = true) (a : Nat → Bool) :
    (scaffold ts).eval a = true ↔ Models ts a := by
  refine ⟨fun h t ht => ?_,scaffold_sound⟩
  have each := (CNF.eval_flatMap_eq_true_iff ..).mp h t ht
  exact (checkLocal_exact (small t ht)).mp (List.all_eq_true.mp checked t ht) a each

theorem check_complete {ts : Tables} (ordered : RunningOrder (ts.map Prod.fst))
    (small : Small (close ts)) (closed : MajorityClosed (Models ts)) : check (close ts) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  apply checkLocal_of_majority (small t ht)
  intro a b c ha hb hc
  obtain ⟨x,hx,ax⟩ := (closed_marginal ordered ht a).mp ha
  obtain ⟨y,hy,by'⟩ := (closed_marginal ordered ht b).mp hb
  obtain ⟨z,hz,cz⟩ := (closed_marginal ordered ht c).mp hc
  exact (closed_marginal ordered ht _).mpr ⟨_,closed x y z hx hy hz,fun v hv => by
    rw [ax v hv,by' v hv,cz v hv]⟩

theorem exact_binary_on_order {ts : Tables} (ordered : RunningOrder (ts.map Prod.fst))
    (small : Small (close ts)) :
    check (close ts) = true ↔
      ∃ f : CNF Nat,(∀ r ∈ f,r.length ≤ 2) ∧ ∀ a,f.eval a = true ↔ Models ts a := by
  constructor
  · intro passed
    exact ⟨scaffold (close ts),scaffold_width _,fun a => (check_sound small passed a).trans (models_close ts a)⟩
  · rintro ⟨f,width,same⟩
    apply check_complete ordered small
    intro a b c ha hb hc
    exact (same _).mp (BinaryCoreSummary.widthTwo_majority f width a b c
      ((same a).mpr ha) ((same b).mpr hb) ((same c).mpr hc))

#print axioms word_extends
#print axioms closed_marginal
#print axioms check_sound
#print axioms exact_binary_on_order

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScopeMarginals
