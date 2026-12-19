import ResidualLinearTwoPinPathNative

/-! A cut in a layered guarded implication system is exactly a layer whose
guards are all true. The cut representation shares the private chain. -/
namespace CanonicalResidual.GuardedLayerCut

open Cslib.Logic.PL

abbrev Plan := List (Clause Nat)
abbrev Assignment := Nat → Bool

def exterior (v : Nat) : Nat := 2*v

def wire (i : Nat) : Nat := 2*i+1

def arm (i : Nat) (l : Literal Nat) : Clause Nat :=
  [(exterior l.1,l.2),(wire i,false),(wire (i+1),true)]

def arms (p : Plan) : CNF Nat := p.zipIdx.flatMap (fun q => q.1.map (arm q.2))

def frame (p : Plan) : CNF Nat := [[(wire 0,true)],[(wire p.length,false)]] ++ arms p

def source (p : Plan) (context : CNF Nat) : CNF Nat := frame p ++ context.relabel exterior

def Cut (p : Plan) (a : Assignment) : Prop := ∃ r ∈ p, ∀ l ∈ r, l.eval a = true

def checkedCut (p : Plan) (a : Assignment) : Bool := p.any (fun r => r.all (Literal.eval a))

theorem checkedCut_exact (p : Plan) (a : Assignment) : checkedCut p a = true ↔ Cut p a := by
  simp only [checkedCut,Cut,List.any_eq_true,List.all_eq_true]

private theorem falls {w : Nat → Bool} {n : Nat} (first : w 0 = true) (last : w n = false) :
    ∃ i < n, w i = true ∧ w (i+1) = false := by
  induction n with
  | zero => exact (Bool.false_ne_true (last.symm.trans first)).elim
  | succ n ih =>
    cases h : w n
    · obtain ⟨i,hi,bit,next⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt hi,bit,next⟩
    · exact ⟨n,Nat.lt_succ_self n,h,last⟩

private theorem arm_mem {p : Plan} {r : Clause Nat} {i : Nat} (here : p[i]? = some r) {l : Literal Nat} (hit : l ∈ r) :
    arm i l ∈ frame p := List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(r,i),List.mk_mem_zipIdx_iff_getElem?.mpr here,List.mem_map_of_mem hit⟩)

private def bridge (a : Assignment) (k : Nat) (x : Nat) : Bool :=
  if x % 2 = 0 then a (x/2) else decide (x/2 ≤ k)

private theorem bridge_ext (a : Assignment) (k v : Nat) : bridge a k (exterior v) = a v := by
  have even : (2*v) % 2 = 0 := by omega
  have half : (2*v)/2 = v := by omega
  simp [bridge,exterior,even,half]

private theorem bridge_wire (a : Assignment) (k i : Nat) : bridge a k (wire i) = decide (i ≤ k) := by
  have half : (2*i+1)/2 = i := by omega
  simp [bridge,wire,half]

theorem frame_exact (p : Plan) (a : Assignment) :
    (∃ w : Assignment, (∀ v, w (exterior v) = a v) ∧ (frame p).eval w = true) ↔ Cut p a := by
  constructor
  · rintro ⟨w,same,model⟩
    have every := (CNF.eval_eq_true_iff ..).mp model
    have initial : w (wire 0) = true := by
      have h := every [(wire 0,true)] (by simp [frame])
      simpa [Clause.eval_cons,Literal.eval] using h
    have final : w (wire p.length) = false := by
      have h := every [(wire p.length,false)] (by simp [frame])
      simpa [Clause.eval_cons,Literal.eval] using h
    obtain ⟨i,inside,before,after⟩ := falls (w := w ∘ wire) initial final
    let r := p[i]
    have located : p[i]? = some r := List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩
    refine ⟨r,List.mem_iff_getElem?.mpr ⟨i,located⟩,?_⟩
    intro l hit
    have valid := every _ (arm_mem located hit)
    change w (wire i) = true at before
    change w (wire (i+1)) = false at after
    simpa [arm,Clause.eval_cons,Literal.eval,same,before,after] using valid
  · rintro ⟨r,listed,good⟩
    obtain ⟨k,located⟩ := List.mem_iff_getElem?.mp listed
    have inside := (List.getElem?_eq_some_iff.mp located).1
    refine ⟨bridge a k,bridge_ext a k,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with pin | edge
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at pin
      rcases pin with rfl | rfl
      · simp [Clause.eval_cons,Literal.eval,bridge_wire]
      · have never : ¬p.length ≤ k := by omega
        simp [Clause.eval_cons,Literal.eval,bridge_wire,never]
    · obtain ⟨⟨guard,i⟩,slot,here⟩ := List.mem_flatMap.mp edge
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp here
      by_cases eq : i = k
      · subst i
        obtain rfl := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp slot).symm.trans located)
        have pass := good l hl
        simp [arm,Clause.eval_cons,Literal.eval,bridge_ext,show (a l.1 == l.2) = true from pass]
      · by_cases low : i ≤ k
        · have next : i+1 ≤ k := by omega
          simp [arm,Clause.eval_cons,Literal.eval,bridge_wire,next]
        · simp [arm,Clause.eval_cons,Literal.eval,bridge_wire,low]

theorem source_exact (p : Plan) (context : CNF Nat) (a : Assignment) :
    (∃ w : Assignment, (∀ v, w (exterior v) = a v) ∧ (source p context).eval w = true) ↔
      context.eval a = true ∧ Cut p a := by
  have same (w : Assignment) (held : ∀ v, w (exterior v) = a v) : (context.relabel exterior).eval w = context.eval a := by
    rw [CNF.eval_relabel]
    exact congrArg (fun σ => context.eval σ) (funext held)
  constructor
  · rintro ⟨w,held,model⟩
    have both : (frame p).eval w = true ∧ (context.relabel exterior).eval w = true := by
      simpa only [source,CNF.eval_append,Bool.and_eq_true] using model
    exact ⟨(same w held) ▸ both.2,(frame_exact p a).mp ⟨w,held,both.1⟩⟩
  · rintro ⟨keep,cut⟩
    obtain ⟨w,held,localModel⟩ := (frame_exact p a).mpr cut
    exact ⟨w,held,by simp [source,CNF.eval_append,localModel,same w held,keep]⟩

def unitRows (r : Clause Nat) : CNF Nat := r.map fun l => [l]

theorem unitRows_exact (r : Clause Nat) (a : Assignment) : (unitRows r).eval a = true ↔ ∀ l ∈ r, l.eval a = true := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all l hit
    have good := all [l] (List.mem_map_of_mem hit)
    simpa [Clause.eval_cons] using good
  · intro all row hit
    obtain ⟨l,inside,rfl⟩ := List.mem_map.mp hit
    simpa [Clause.eval_cons] using all l inside

theorem source_sat (p : Plan) (context : CNF Nat) :
    (source p context).Satisfiable ↔ ∃ r ∈ p, (context ++ unitRows r : CNF Nat).Satisfiable := by
  constructor
  · rintro ⟨w,model⟩
    obtain ⟨ext,r,hr,pass⟩ := (source_exact p context (w ∘ exterior)).mp ⟨w,fun _ => rfl,model⟩
    exact ⟨r,hr,w ∘ exterior,by simp [CNF.eval_append,ext,(unitRows_exact r _).mpr pass]⟩
  · rintro ⟨r,hr,a,model⟩
    have both : context.eval a = true ∧ (unitRows r).eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using model
    obtain ⟨w,_,good⟩ := (source_exact p context a).mpr ⟨both.1,r,hr,(unitRows_exact r a).mp both.2⟩
    exact ⟨w,good⟩

end CanonicalResidual.GuardedLayerCut
