import ResidualColourPaletteBoundaryGateWitnessPairLearningEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath

open Cslib.Logic.PL
open Support (Scope Table)
open WitnessSplit (Covered)
open WitnessPairSeparator (Pins)

set_option maxRecDepth 6500
set_option maxHeartbeats 1450000

abbrev Edges := List Pins
abbrev State := CNF Nat × Edges

def initial (s : Scope) : Edges :=
  let letters := WitnessBinary.alphabet s.2
  WitnessPairLearning.edges (s.1,(letters,letters))

def bridges (q : Edges × Pins) (l : Literal Nat) : Bool :=
  q.1.contains (q.2.1,l) && q.1.contains (q.2.2,l)

def survives (q : State × Pins) : Bool :=
  q.1.1.all fun r => r.any (bridges (q.1.2,q.2))

def step (rs : CNF Nat) (es : Edges) : Edges := es.filter fun e => survives ((rs,es),e)

def close (q : State) : Edges := (step q.1)^[q.2.length] q.2

def killed (q : State) : Bool :=
  q.1.any fun r => !(r.any fun p => q.2.contains (p,p))

def report (q : State) : Option Bool :=
  if killed q then some false else if q.1.length ≤ 3 then some true else none

def basic (s : Scope) : Option Bool := report (s.2,close (s.2,initial s))

def Supported (rs : CNF Nat) (es : Edges) : Prop :=
  ∀ e ∈ es,∀ r ∈ rs,∃ p ∈ r,(e.1,p) ∈ es ∧ (e.2,p) ∈ es

theorem initial_length (s : Scope) :
    (initial s).length ≤ (WitnessBinary.alphabet s.2).length * (WitnessBinary.alphabet s.2).length := by
  let ls := WitnessBinary.alphabet s.2
  let v := WitnessSplit.viable (s.1,ls)
  have bound (xs : Clause Nat) : (xs.flatMap fun p =>
      (v.filter fun l => WitnessSeparator.compatibleWith ((s.1,p),l)).map (p, ·)).length ≤
      xs.length * v.length := by
    induction xs with
    | nil => simp
    | cons p rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      have head := List.length_filter_le (l := v) (p := fun l => WitnessSeparator.compatibleWith ((s.1,p),l))
      omega
  have shrink : v.length ≤ ls.length := List.length_filter_le ..
  exact (bound v).trans (Nat.mul_le_mul shrink shrink)

theorem survives_exact (q : State × Pins) :
    survives q = true ↔ ∀ r ∈ q.1.1,∃ p ∈ r,(q.2.1,p) ∈ q.1.2 ∧ (q.2.2,p) ∈ q.1.2 := by
  simp only [survives,bridges,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,List.contains_iff_mem]

theorem step_sublist (rs : CNF Nat) (es : Edges) : (step rs es).Sublist es :=
  List.filter_sublist

theorem step_fixed_iff (rs : CNF Nat) (es : Edges) : step rs es = es ↔ Supported rs es := by
  unfold step Supported
  rw [List.filter_eq_self]
  exact ⟨fun h e he => (survives_exact _).mp (h e he),fun h e he => (survives_exact _).mpr (h e he)⟩

private theorem fixed_after (rs : CNF Nat) (n : Nat) (es : Edges) (fits : es.length ≤ n) :
    step rs ((step rs)^[n] es) = (step rs)^[n] es := by
  induction n generalizing es with
  | zero =>
    have empty : es = [] := List.length_eq_zero_iff.mp (by omega)
    subst es
    rfl
  | succ n ih =>
    by_cases stable : step rs es = es
    · simp only [Function.iterate_fixed stable,stable]
    · have strict : (step rs es).length < es.length :=
        lt_of_le_of_ne (step_sublist rs es).length_le (fun eq => stable ((step_sublist rs es).eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (q : State) : step q.1 (close q) = close q :=
  fixed_after q.1 q.2.length q.2 le_rfl

theorem close_supported (q : State) : Supported q.1 (close q) :=
  (step_fixed_iff ..).mp (close_fixed q)

theorem iterate_sublist (rs : CNF Nat) (es : Edges) (n : Nat) :
    ((step rs)^[n] es).Sublist es := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact (step_sublist ..).trans ih

theorem close_sublist (q : State) : (close q).Sublist q.2 :=
  iterate_sublist q.1 q.2 q.2.length

theorem close_of_iterate {q : State} {n : Nat} (within : n ≤ q.2.length)
    (stable : step q.1 ((step q.1)^[n] q.2) = (step q.1)^[n] q.2) :
    close q = (step q.1)^[n] q.2 := by
  unfold close
  have count : q.2.length = q.2.length - n + n := by omega
  conv_lhs => rw [count,Function.iterate_add_apply]
  exact Function.iterate_fixed stable (q.2.length - n)

theorem close_greatest {q : State} {es : Edges} (valid : Supported q.1 es) (sub : es ⊆ q.2) : es ⊆ close q := by
  have keep (n : Nat) : es ⊆ (step q.1)^[n] q.2 := by
    induction n with
    | zero => exact sub
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro e he
      apply List.mem_filter.mpr
      refine ⟨ih he,(survives_exact _).mpr ?_⟩
      intro r hr
      obtain ⟨p,hp,h1,h2⟩ := valid e he r hr
      exact ⟨p,hp,ih h1,ih h2⟩
  exact keep _

private theorem clique_pairs_survive {s : Scope} {ps : Clause Nat} (source : ps ⊆ s.2.flatten)
    (clique : Witness.clique (s.1,ps) = true) (cover : ∀ r ∈ s.2,∃ p ∈ r,p ∈ ps) :
    ∀ p ∈ ps,∀ l ∈ ps,(p,l) ∈ close (s.2,initial s) := by
  let pairs := ps.flatMap fun p => ps.map fun l => (p,l)
  have pair (p l : Literal Nat) (hp : p ∈ ps) (hl : l ∈ ps) : (p,l) ∈ pairs :=
    List.mem_flatMap.mpr ⟨p,hp,List.mem_map_of_mem hl⟩
  have valid : Supported s.2 pairs := by
    intro e he r hr
    obtain ⟨p,hp,near⟩ := List.mem_flatMap.mp he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp near
    obtain ⟨a,ha,used⟩ := cover r hr
    exact ⟨a,ha,pair p a hp used,pair l a hl used⟩
  have sub : pairs ⊆ initial s := by
    intro e he
    obtain ⟨p,hp,near⟩ := List.mem_flatMap.mp he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp near
    have all := (Witness.clique_exact _).mp clique
    exact WitnessPairLearning.edges_exact.mpr ⟨WitnessBinary.alphabet_mem.mpr (source hp),
      WitnessBinary.alphabet_mem.mpr (source hl),all p hp p hp,all l hl l hl,all p hp l hl,all l hl p hp⟩
  exact fun p hp l hl => close_greatest valid sub (pair p l hp hl)

theorem killed_refutes {s : Scope} (bad : killed (s.2,close (s.2,initial s)) = true) :
    ¬ Covered s.1 s.2 := by
  rintro ⟨ps,sub,clique,cover⟩
  obtain ⟨r,hr,dead⟩ := List.any_eq_true.mp bad
  obtain ⟨p,hp,chosen⟩ := cover r hr
  have pair := clique_pairs_survive sub clique cover p chosen p chosen
  have yes : (r.any fun l => (close (s.2,initial s)).contains (l,l)) = true :=
    List.any_eq_true.mpr ⟨p,hp,List.contains_iff_mem.mpr pair⟩
  change (!(r.any fun l => (close (s.2,initial s)).contains (l,l))) = true at dead
  rw [yes] at dead
  cases dead

private theorem present_diagonal {q : State} (live : killed q ≠ true) {r : Clause Nat} (used : r ∈ q.1) :
    ∃ p ∈ r,(p,p) ∈ q.2 := by
  cases yes : r.any (fun p => q.2.contains (p,p))
  · have no : (!(r.any fun p => q.2.contains (p,p))) = true := by rw [yes]; rfl
    exact (live (List.any_eq_true.mpr ⟨r,used,no⟩)).elim
  · obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp yes
    exact ⟨p,hp,List.contains_iff_mem.mp ok⟩

private theorem from_three {s : Scope} {r1 r2 r3 : Clause Nat}
    (h1 : r1 ∈ s.2) (h2 : r2 ∈ s.2) (h3 : r3 ∈ s.2)
    (exhaustive : ∀ r ∈ s.2,r = r1 ∨ r = r2 ∨ r = r3)
    (live : killed (s.2,close (s.2,initial s)) ≠ true) : Covered s.1 s.2 := by
  let q : State := (s.2,initial s)
  have stable := close_supported q
  obtain ⟨a,ha,aa⟩ := present_diagonal live h1
  obtain ⟨b,hb,ab,_⟩ := stable (a,a) aa r2 h2
  obtain ⟨c,hc,ac,bc⟩ := stable (a,b) ab r3 h3
  have original {p : Pins} (used : p ∈ close q) : p ∈ initial s := (close_sublist q).subset used
  obtain ⟨_,_,aOwn,bOwn,abF,abB⟩ := WitnessPairLearning.edges_exact.mp (original ab)
  obtain ⟨_,_,_,cOwn,acF,acB⟩ := WitnessPairLearning.edges_exact.mp (original ac)
  obtain ⟨_,_,_,_,bcF,bcB⟩ := WitnessPairLearning.edges_exact.mp (original bc)
  refine ⟨[a,b,c],?_,(Witness.clique_exact _).mpr ?_,?_⟩
  · intro p used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl
    · exact List.mem_flatten.mpr ⟨r1,h1,ha⟩
    · exact List.mem_flatten.mpr ⟨r2,h2,hb⟩
    · exact List.mem_flatten.mpr ⟨r3,h3,hc⟩
  · intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> assumption
  · intro r hr
    rcases exhaustive r hr with rfl | rfl | rfl
    · exact ⟨a,ha,by simp⟩
    · exact ⟨b,hb,by simp⟩
    · exact ⟨c,hc,by simp⟩

theorem small_covered {s : Scope} (width : s.2.length ≤ 3)
    (live : killed (s.2,close (s.2,initial s)) ≠ true) : Covered s.1 s.2 := by
  rcases s with ⟨t,_ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩⟩
  · exact ⟨[],fun _ h => h,rfl,by simp⟩
  · exact from_three (r1 := a) (r2 := a) (r3 := a) (by simp) (by simp) (by simp) (by simp) live
  · exact from_three (r1 := a) (r2 := b) (r3 := b) (by simp) (by simp) (by simp) (by simp) live
  · have empty : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at width
      omega
    subst rest
    exact from_three (r1 := a) (r2 := b) (r3 := c) (by simp) (by simp) (by simp) (by simp) live

theorem basic_exact {s : Scope} {b : Bool} (hit : basic s = some b) : b = true ↔ Covered s.1 s.2 := by
  unfold basic report at hit
  split at hit
  · rename_i bad
    cases hit
    exact ⟨Bool.noConfusion,fun model => (killed_refutes bad model).elim⟩
  · rename_i live
    split at hit
    · rename_i width
      cases hit
      exact ⟨fun _ => small_covered width live,fun _ => rfl⟩
    · cases hit

theorem basic_complete {s : Scope} (width : s.2.length ≤ 3) : ∃ b,basic s = some b := by
  by_cases bad : killed (s.2,close (s.2,initial s)) = true
  · exact ⟨false,by simp [basic,report,bad]⟩
  · exact ⟨true,by simp [basic,report,bad,width]⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessPath
