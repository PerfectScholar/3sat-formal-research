import ResidualFourCubeNative

/-! Read a pair's four unary cofactors before materializing a binary projection. -/
namespace CanonicalResidual.IncidenceSaturated

open Cslib.Logic.PL
open BoundaryStates (Fits)
open FourCube (Term Quad Models)

abbrev Input := CNF Nat × Nat × Nat

def pairNames (p : Input) : List Nat := [p.2.1,p.2.2]

def touched (p : Input) : CNF Nat := p.1.filter (IncidenceAutarky.touch (pairNames p))

def retained (p : Input) : CNF Nat := p.1.filter (fun r => !IncidenceAutarky.touch (pairNames p) r)

def frame (p : Input) (x y : Bool) : CNF Nat := ((touched p).restrict p.2.1 x).restrict p.2.2 y

def bits : List Bool := [false,true]

def ready (p : Input) : Bool :=
  (p.2.1 != p.2.2) && bits.all fun x => bits.all fun y => (frame p x y).all fun r => decide (r.length ≤ 1)

theorem ready_exact (p : Input) : ready p = true ↔ p.2.1 ≠ p.2.2 ∧
    ∀ x y, ∀ r ∈ frame p x y, r.length ≤ 1 := by
  have inBits (b : Bool) : b ∈ bits := by cases b <;> decide
  simp only [ready,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,inBits,true_implies,decide_eq_true_eq]

def cube (tag : Nat) (f : CNF Nat) : Term :=
  if f.contains [] then [(tag,false),(tag,true)] else f.flatten

theorem cube_exact (tag : Nat) {f : CNF Nat} (small : ∀ r ∈ f, r.length ≤ 1) (a : Nat → Bool) :
    Fits a (cube tag f) ↔ f.eval a = true := by
  cases hit : f.contains []
  · have nonempty (r : Clause Nat) (used : r ∈ f) : ∃ l, r = [l] := by
      cases r with
      | nil => exact (Bool.false_ne_true (hit.symm.trans (List.contains_iff_mem.mpr used))).elim
      | cons l rs =>
        have bound := small (l::rs) used
        have eq : rs = [] := List.length_eq_zero_iff.mp (by simpa using bound)
        exact ⟨l,by rw [eq]⟩
    simp only [cube,hit,Bool.false_eq_true,ite_false]
    constructor
    · intro h
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨l,rfl⟩ := nonempty r hr
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,by simp,h l (List.mem_flatten.mpr ⟨[l],hr,by simp⟩)⟩
    · intro positive l hl
      obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hl
      obtain ⟨k,rfl⟩ := nonempty r hr
      have eq : l = k := List.mem_singleton.mp used
      subst k
      simpa [Clause.eval_cons,Literal.eval] using (CNF.eval_eq_true_iff ..).mp positive [l] hr
  · have impossible : f.eval a ≠ true := fun yes => by
      have h := (CNF.eval_eq_true_iff ..).mp yes [] (List.contains_iff_mem.mp hit)
      simp at h
    have noFit : ¬ Fits a (cube tag f) := by
      intro yes
      have printed : cube tag f = [(tag,false),(tag,true)] := by simp only [cube,hit,ite_true]
      have neg := yes (tag,false) (by simp [printed])
      have pos := yes (tag,true) (by simp [printed])
      exact Bool.false_ne_true (neg.symm.trans pos)
    exact ⟨fun h => (noFit h).elim,fun h => (impossible h).elim⟩

def bundle (p : Input) : Quad :=
  (cube p.2.1 (frame p false false),cube p.2.1 (frame p false true),
    cube p.2.1 (frame p true false),cube p.2.1 (frame p true true))

def fill (p : Input) (a : Nat → Bool) (x y : Bool) : Nat → Bool :=
  Function.update (Function.update a p.2.2 y) p.2.1 x

theorem bundle_exact {p : Input} (ok : ready p = true) (a : Nat → Bool) :
    Models (bundle p) a ↔ ∃ x y : Bool, (touched p).eval (fill p a x y) = true := by
  have test (x y : Bool) : Fits a (cube p.2.1 (frame p x y)) ↔ (touched p).eval (fill p a x y) = true := by
    rw [cube_exact p.2.1 (((ready_exact p).mp ok).2 x y),frame,CNF.eval_restrict,CNF.eval_restrict,fill]
  simp only [Models,FourCube.terms,bundle,Bool.exists_bool,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨t,h,fit⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl ((test ..).mp fit))
    · exact Or.inl (Or.inr ((test ..).mp fit))
    · exact Or.inr (Or.inl ((test ..).mp fit))
    · exact Or.inr (Or.inr ((test ..).mp fit))
  · rintro ((h | h) | (h | h))
    · exact ⟨_,Or.inl rfl,(test ..).mpr h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),(test ..).mpr h⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),(test ..).mpr h⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),(test ..).mpr h⟩

private theorem fill_outside (p : Input) (a : Nat → Bool) (x y : Bool) (v : Nat)
    (off : v ∉ pairNames p) : fill p a x y v = a v := by
  have diff : v ≠ p.2.1 ∧ v ≠ p.2.2 := by simpa [pairNames] using off
  simp [fill,Function.update_of_ne,diff.1,diff.2]

private theorem fills_same {p : Input} (ne : p.2.1 ≠ p.2.2) {a b : Nat → Bool}
    (agrees : ∀ v ∉ pairNames p, b v = a v) : fill p a (b p.2.1) (b p.2.2) = b := by
  funext v
  by_cases x : v = p.2.1
  · subst v
    simp [fill]
  · by_cases y : v = p.2.2
    · subst v
      simp [fill,Function.update_of_ne,ne.symm]
    · rw [fill_outside p a _ _ v (by simp [pairNames,x,y])]
      exact (agrees v (by simp [pairNames,x,y])).symm

theorem retained_agree (p : Input) {a b : Nat → Bool}
    (agrees : ∀ v ∉ pairNames p, b v = a v) : (retained p).eval b = (retained p).eval a := by
  apply CNF.eval_congr
  intro v live
  apply agrees
  intro inPair
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp live
  have want : IncidenceAutarky.touch (pairNames p) r = true := List.any_eq_true.mpr
    ⟨(v,s),hl,List.contains_iff_mem.mpr inPair⟩
  have impossible := (List.mem_filter.mp hr).2
  simp [want] at impossible

theorem eval_parts (p : Input) (a : Nat → Bool) :
    p.1.eval a = true ↔ (retained p).eval a = true ∧ (touched p).eval a = true := by
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro original
    exact ⟨fun r hr => original r (List.mem_filter.mp hr).1,fun r hr => original r (List.mem_filter.mp hr).1⟩
  · rintro ⟨rest,region⟩ r hr
    cases test : IncidenceAutarky.touch (pairNames p) r
    · exact rest r (List.mem_filter.mpr ⟨hr,by simp [test]⟩)
    · exact region r (List.mem_filter.mpr ⟨hr,test⟩)

def finish (p : Input) (g : CNF Nat) : CNF Nat :=
  retained p ++ ((g.restrict p.2.1 false).restrict p.2.2 false)

def compile (p : Input) : Option (CNF Nat) :=
  if ready p then (FourCube.synth (bundle p)).map (finish p) else none

theorem finish_from_frames {p : Input} {g : CNF Nat} (ne : p.2.1 ≠ p.2.2)
    (meaning : ∀ a, (retained p).eval a = true →
      (g.eval a = true ↔ ∃ x y : Bool,(touched p).eval (fill p a x y) = true))
    (a : Nat → Bool) : (finish p g).eval a = true ↔
      ∃ b, (∀ v ∉ pairNames p, b v = a v) ∧ p.1.eval b = true := by
  simp only [finish,CNF.eval_append,Bool.and_eq_true,CNF.eval_restrict]
  change (retained p).eval a = true ∧ g.eval (fill p a false false) = true ↔ _
  have before := retained_agree p (fill_outside p a false false)
  constructor
  · rintro ⟨kept,yes⟩
    obtain ⟨x,y,touch⟩ := (meaning _ (before.trans kept)).mp yes
    let w := fill p (fill p a false false) x y
    have agrees (v : Nat) (off : v ∉ pairNames p) : w v = a v :=
      (fill_outside p (fill p a false false) x y v off).trans (fill_outside p a false false v off)
    refine ⟨w,agrees,(eval_parts p w).mpr ⟨?_,touch⟩⟩
    exact (retained_agree p agrees).trans kept
  · rintro ⟨w,agrees,model⟩
    obtain ⟨kept,yes⟩ := (eval_parts p w).mp model
    have onBoth (v : Nat) (off : v ∉ pairNames p) : w v = fill p a false false v :=
      (agrees v off).trans (fill_outside p a false false v off).symm
    have retainedOK := (retained_agree p agrees).symm.trans kept
    refine ⟨retainedOK,(meaning _ (before.trans retainedOK)).mpr ⟨w p.2.1,w p.2.2,?_⟩⟩
    rw [fills_same ne onBoth]
    exact yes

theorem finish_replace {p : Input} {g : CNF Nat} (ok : ready p = true)
    (meaning : ∀ a, (retained p).eval a = true → (g.eval a = true ↔ Models (bundle p) a))
    (a : Nat → Bool) : (finish p g).eval a = true ↔
      ∃ b, (∀ v ∉ pairNames p, b v = a v) ∧ p.1.eval b = true :=
  finish_from_frames ((ready_exact p).mp ok).1 (fun u used => (meaning u used).trans (bundle_exact ok u)) a

theorem compile_exact {p : Input} {f : CNF Nat} (hit : compile p = some f) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b, (∀ v ∉ pairNames p, b v = a v) ∧ p.1.eval b = true := by
  unfold compile at hit
  split at hit
  · rename_i ok
    obtain ⟨g,old,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact finish_replace ok (fun x _ => (FourCube.synth_exact old).2 x) a
  · contradiction

theorem compile_sat {p : Input} {f : CNF Nat} (hit : compile p = some f) : f.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (compile_exact hit a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(compile_exact hit a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private theorem opposite_mem {r : Clause Nat} {v : Nat} {b : Bool}
    (present : ∃ s, (v,s) ∈ r) (absent : (v,b) ∉ r) : (v,!b) ∈ r := by
  obtain ⟨s,hs⟩ := present
  have sign : s = !b := Bool.eq_not_of_ne (fun eq => absent (eq ▸ hs))
  rwa [sign] at hs

theorem frames_binary_of_width {p : Input} (ne : p.2.1 ≠ p.2.2)
    (width : ∀ r ∈ p.1,r.length ≤ 3) (x y : Bool) : ∀ r ∈ frame p x y,r.length ≤ 2 := by
  intro out used
  obtain ⟨mid,first,offY,eqOut⟩ := CNF.mem_restrict.mp used
  rw [← eqOut]
  obtain ⟨r,source,offX,eq⟩ := CNF.mem_restrict.mp first
  obtain ⟨hr,touch⟩ := List.mem_filter.mp source
  obtain ⟨⟨v,b⟩,found,site⟩ := List.any_eq_true.mp touch
  have one : mid.length ≤ r.length := by
    rw [← eq]
    exact List.length_filter_le _ _
  let keep := fun l : Literal Nat => decide (l ≠ (p.2.2,!y))
  change (mid.filter keep).length ≤ 2
  have two : (mid.filter keep).length ≤ mid.length := List.length_filter_le _ _
  have total := width r hr
  have sites : v = p.2.1 ∨ v = p.2.2 := by
    simpa only [pairNames,List.mem_cons,List.not_mem_nil,or_false] using List.contains_iff_mem.mp site
  rcases sites with onX | onY
  · subst v
    have xLit := opposite_mem ⟨b,found⟩ offX
    have strict : mid.length < r.length := by
      rw [← eq]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨_,xLit,by simp⟩
    omega
  · subst v
    have yMid : (p.2.2,b) ∈ mid := by
      rw [← eq]
      exact List.mem_filter.mpr ⟨found,by simp [ne.symm]⟩
    have yLit := opposite_mem ⟨b,yMid⟩ offY
    have strict : (mid.filter keep).length < mid.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_,yLit,by simp [keep]⟩
    omega

theorem ready_of_common {p : Input} (ne : p.2.1 ≠ p.2.2)
    (cover : IncidenceAutarky.Covers p.1 (pairNames p)) (width : ∀ r ∈ p.1, r.length ≤ 3) : ready p = true := by
  apply (ready_exact p).mpr ⟨ne,?_⟩
  intro x y c been
  obtain ⟨mid,first,offY,rfl⟩ := CNF.mem_restrict.mp been
  obtain ⟨r,heard,offX,eq⟩ := CNF.mem_restrict.mp first
  obtain ⟨hr,used⟩ := List.mem_filter.mp heard
  have live (v : Nat) (inside : v ∈ pairNames p) : ∃ s, (v,s) ∈ r := by
    obtain ⟨⟨w,s⟩,mem,name⟩ := List.any_eq_true.mp (cover r hr used v inside)
    have eq : w = v := beq_iff_eq.mp name
    subst w
    exact ⟨s,mem⟩
  have xLit : (p.2.1,!x) ∈ r := opposite_mem (live p.2.1 (by simp [pairNames])) offX
  have yLive : ∃ s, (p.2.2,s) ∈ mid := by
    obtain ⟨s,mem⟩ := live p.2.2 (by simp [pairNames])
    rw [← eq]
    exact ⟨s,List.mem_filter.mpr ⟨mem,by simp [ne.symm]⟩⟩
  have yLit := opposite_mem yLive offY
  have firstDrop : mid.length < r.length := by
    rw [← eq]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨_,xLit,by simp⟩
  have secondDrop : (mid.filter (· ≠ (p.2.2,!y))).length < mid.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,yLit,by simp⟩
  have bound := width r hr
  omega

private theorem restrict_width (g : CNF Nat) (v : Nat) (b : Bool) {k : Nat}
    (bound : ∀ r ∈ g,r.length ≤ k) : ∀ r ∈ g.restrict v b, r.length ≤ k := by
  intro r use
  obtain ⟨c,hc,_,rfl⟩ := CNF.mem_restrict.mp use
  exact (List.length_filter_le ..).trans (bound c hc)

theorem compile_width {p : Input} {g : CNF Nat} (hit : compile p = some g)
    (width : ∀ c ∈ p.1,c.length ≤ 3) : ∀ c ∈ g,c.length ≤ 3 := by
  unfold compile at hit
  split at hit
  · obtain ⟨h,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    intro r hr
    rcases List.mem_append.mp hr with old | fresh
    · exact width r (List.mem_filter.mp old).1
    · have small := (FourCube.synth_exact found).1
      exact (restrict_width _ _ _ (restrict_width _ _ _ small) r fresh).trans (by decide)
  · contradiction

theorem compile_removes {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    ∀ v ∈ pairNames p, v ∉ g.vars := by
  unfold compile at hit
  split at hit
  · obtain ⟨summary,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    intro v hidden live
    obtain ⟨r,hr,sign,used⟩ := CNF.mem_vars.mp live
    rcases List.mem_append.mp hr with old | fresh
    · have hit : IncidenceAutarky.touch (pairNames p) r = true := List.any_eq_true.mpr
        ⟨(v,sign),used,List.contains_iff_mem.mpr hidden⟩
      have missed := (List.mem_filter.mp old).2
      simp [hit] at missed
    · have diffY := CNF.fst_ne_of_mem_restrict fresh used
      obtain ⟨c,hc,sub,_⟩ := CNF.exists_of_mem_restrict fresh
      have diffX := CNF.fst_ne_of_mem_restrict hc (sub _ used)
      simp [pairNames,diffX,diffY] at hidden
  · contradiction

def entry (p : CNF Nat × List Nat) : Option (CNF Nat) :=
  if p.2.length == 2 then compile (p.1,p.2.getD 0 0,p.2.getD 1 0) else none

def find (f : CNF Nat) : Option (List Nat) := (IncidenceAutarky.zones f).find? (fun ns => (entry (f,ns)).isSome)

def reduce (f : CNF Nat) : Option (CNF Nat) := ((find f).map (fun ns => entry (f,ns))).getD none

theorem reduce_sat {f g : CNF Nat} (got : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  cases h : find f with
  | none => simp [reduce,h] at got
  | some ns =>
    have hit : entry (f,ns) = some g := by simpa [reduce,h] using got
    unfold entry at hit
    split at hit
    · exact compile_sat hit
    · contradiction

end CanonicalResidual.IncidenceSaturated
