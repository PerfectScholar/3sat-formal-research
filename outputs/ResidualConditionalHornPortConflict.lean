import ResidualConditionalHornPortHull

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts

open Cslib.Logic.PL
open PinSummary.ExteriorScope.BinaryComponentInterface (majority vote)

set_option maxRecDepth 19500
set_option maxHeartbeats 3500000

def Feasible (f : Rows) (pins : List Lit) : Prop :=
  ∃ b : Nat → Bool,(∀ l ∈ pins,b l.1 = l.2) ∧ f.eval b = true

private theorem feasible_subset {f : Rows} {p q : List Lit} (sub : p ⊆ q) :
    Feasible f q → Feasible f p := by
  rintro ⟨a,keeps,model⟩
  exact ⟨a,fun l hl => keeps l (sub hl),model⟩

def without (pins : List Lit) (l : Lit) : List Lit := pins.filter (· != l)

theorem mem_without {pins : List Lit} {l k : Lit} : k ∈ without pins l ↔ k ∈ pins ∧ k ≠ l := by
  simp [without,List.mem_filter]

def dropIfImpossible (f : Rows) (pins : List Lit) (l : Lit) : List Lit :=
  let fewer := without pins l
  if probe f fewer == some false then fewer else pins

theorem drop_sublist (f : Rows) (pins : List Lit) (l : Lit) :
    (dropIfImpossible f pins l).Sublist pins := by
  simp only [dropIfImpossible]
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

private theorem drop_spec {f : Rows} (width : WidthThree f) (fit : Fits 2 f)
    {pins : List Lit} (unique : (pins.map Prod.fst).Nodup)
    (impossible : ¬ Feasible f pins) (l : Lit) :
    let next := dropIfImpossible f pins l
    (¬ Feasible f next) ∧ (l ∈ next → Feasible f (without next l)) := by
  change (¬ Feasible f (dropIfImpossible f pins l)) ∧
    (l ∈ dropIfImpossible f pins l → Feasible f (without (dropIfImpossible f pins l) l))
  have sub : (without pins l).Sublist pins := List.filter_sublist
  have distinct : ((without pins l).map Prod.fst).Nodup := (sub.map Prod.fst).nodup unique
  have ready := all_port_queries_decide width fit (without pins l)
  change (probe f (without pins l)).isSome = true at ready
  cases h : probe f (without pins l) with
  | none => simp [h] at ready
  | some b =>
    have law := probe_exact width distinct h
    cases b with
    | false =>
      have next : dropIfImpossible f pins l = without pins l := by simp [dropIfImpossible,h]
      rw [next]
      exact ⟨fun model => Bool.noConfusion (law.mpr model),
        fun found => ((mem_without.mp found).2 rfl).elim⟩
    | true =>
      have next : dropIfImpossible f pins l = pins := by simp [dropIfImpossible,h]
      rw [next]
      exact ⟨impossible,fun _ => law.mp rfl⟩

private theorem sweep_conflict {f : Rows} (width : WidthThree f) (fit : Fits 2 f)
    (scan : List Lit) {pins : List Lit} (unique : (pins.map Prod.fst).Nodup)
    (impossible : ¬ Feasible f pins) :
    let final := scan.foldl (dropIfImpossible f) pins
    final.Sublist pins ∧ (¬ Feasible f final) ∧
      ∀ l ∈ scan,l ∈ final → Feasible f (without final l) := by
  induction scan generalizing pins with
  | nil => exact ⟨List.Sublist.refl _,impossible,fun l used => (List.not_mem_nil used).elim⟩
  | cons l scan ih =>
    let next := dropIfImpossible f pins l
    have part := drop_sublist f pins l
    obtain ⟨no,keep⟩ := drop_spec width fit unique impossible l
    obtain ⟨less,still,rest⟩ := ih ((part.map Prod.fst).nodup unique) no
    refine ⟨less.trans part,still,?_⟩
    intro k visited present
    rcases List.mem_cons.mp visited with rfl | later
    · apply feasible_subset _ (keep (less.subset present))
      intro t ht
      have mem := mem_without.mp ht
      exact mem_without.mpr ⟨less.subset mem.1,mem.2⟩
    · exact rest k later present

def explain (f : Rows) (pins : List Lit) : Option (List Lit) :=
  if probe f pins == some false then some (pins.foldl (dropIfImpossible f) pins) else none

theorem explain_exact {f : Rows} {pins core : List Lit} (width : WidthThree f) (fit : Fits 2 f)
    (unique : (pins.map Prod.fst).Nodup) (hit : explain f pins = some core) :
    core.Sublist pins ∧ (¬ Feasible f core) ∧ ∀ l ∈ core,Feasible f (without core l) := by
  simp only [explain] at hit
  split at hit
  next yes =>
    obtain rfl := (Option.some.inj hit).symm
    have verdict := probe_exact width unique (beq_iff_eq.mp yes)
    obtain ⟨sub,impossible,least⟩ := sweep_conflict width fit pins unique
      (fun model => Bool.noConfusion (verdict.mpr model))
    exact ⟨sub,impossible,fun l hl => least l (sub.subset hl) hl⟩
  next => contradiction

theorem explain_large {f g : Rows} {p : Names} {a : Nat → Bool} {core : List Lit}
    (width : WidthThree f) (fit : Fits 2 f) (unique : p.Nodup)
    (hullHit : hull f p = some g) (consistent : g.eval a = true)
    (hit : explain f (readPins p a) = some core) : 3 ≤ core.length := by
  have names : ((readPins p a).map Prod.fst).Nodup := by
    simpa [readPins,List.map_map,Function.comp_def] using unique
  obtain ⟨sub,no,_⟩ := explain_exact width fit names hit
  by_contra! tooSmall
  have within : core.map Prod.fst ⊆ p := by
    intro v used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (sub.subset hl)
    exact hw
  obtain ⟨b,model,agree⟩ := (hull_eval width hullHit a).mp consistent _ within (by simpa using Nat.le_of_lt_succ tooSmall)
  refine no ⟨b,fun l hl => ?_,model⟩
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (sub.subset hl)
  exact agree w (List.mem_map_of_mem hl)

theorem explain_majority_witness {f : Rows} {p : Names} {a : Nat → Bool} {core : List Lit}
    (width : WidthThree f) (fit : Fits 2 f) (unique : p.Nodup)
    (large : 3 ≤ core.length) (hit : explain f (readPins p a) = some core) :
    ∃ x y z,Extends f p x ∧ Extends f p y ∧ Extends f p z ∧ ¬ Extends f p (majority x y z) := by
  have names : ((readPins p a).map Prod.fst).Nodup := by
    simpa [readPins,List.map_map,Function.comp_def] using unique
  obtain ⟨sub,no,minimal⟩ := explain_exact width fit names hit
  rcases core with _ | ⟨r,_ | ⟨s,_ | ⟨t,rest⟩⟩⟩
  all_goals simp at large
  have nd := ((sub.nodup (names.of_map (f := Prod.fst))))
  have hRS : r ≠ s := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_self)
  have hRT : r ≠ t := fun eq =>
    (List.nodup_cons.mp nd).1 (eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hST : s ≠ t := fun eq =>
    (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (eq ▸ List.mem_cons_self)
  obtain ⟨x,hx,xSat⟩ := minimal r List.mem_cons_self
  obtain ⟨y,hy,ySat⟩ := minimal s (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨z,hz,zSat⟩ := minimal t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨x,y,z,⟨x,xSat,fun _ _ => rfl⟩,⟨y,ySat,fun _ _ => rfl⟩,⟨z,zSat,fun _ _ => rfl⟩,?_⟩
  rintro ⟨b,model,agree⟩
  apply no
  refine ⟨b,fun l used => ?_,model⟩
  have onPorts : l.1 ∈ p := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (sub.subset used)
    exact hv
  rw [agree l.1 onPorts]
  change vote (x l.1) (y l.1) (z l.1) = l.2
  by_cases one : l = r
  · subst l
    rw [hy r (mem_without.mpr ⟨used,hRS⟩),hz r (mem_without.mpr ⟨used,hRT⟩)]
    cases r.2 <;> cases x r.1 <;> rfl
  · by_cases two : l = s
    · subst l
      rw [hx s (mem_without.mpr ⟨used,one⟩),hz s (mem_without.mpr ⟨used,hST⟩)]
      cases s.2 <;> cases y s.1 <;> rfl
    · rw [hx l (mem_without.mpr ⟨used,one⟩),hy l (mem_without.mpr ⟨used,two⟩)]
      cases l.2 <;> cases z l.1 <;> rfl

#print axioms explain_exact
#print axioms explain_large
#print axioms explain_majority_witness

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts
