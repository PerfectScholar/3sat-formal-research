import ResidualNAESharedSelectors

/-! Commit one choice position on one side of a bipartite conflict component.
Once those choices are fixed, all rows on the other side can be completed independently. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite

open Cslib.Logic.PL Cslib.Complexity

abbrev Row := List Nat
abbrev Rows := List Row
abbrev Edge := Nat × Nat
abbrev Edges := List Edge

def adjacent (es : Edges) (x y : Nat) : Bool :=
  es.contains (x,y) || es.contains (y,x)

def allowed (es : Edges) (committed : Row) (y : Nat) : Bool :=
  committed.all (fun x => !(adjacent es x y))

def pick (es : Edges) (committed : Row) (r : Row) : Option Nat :=
  r.find? (allowed es committed)

def greedy (es : Edges) (committed : Row) (rs : Rows) : Row :=
  rs.flatMap (fun r => (pick es committed r).toList)

def Independent (es : Edges) (chosen : Row) : Prop :=
  ∀ e ∈ es, ¬ (e.1 ∈ chosen ∧ e.2 ∈ chosen)

def Meets (rs : Rows) (chosen : Row) : Prop := ∀ r ∈ rs, ∃ v ∈ r, v ∈ chosen

private theorem pick_data {es : Edges} {as : Row} {r : Row} {v : Nat}
    (found : pick es as r = some v) : v ∈ r ∧ allowed es as v = true :=
  ⟨List.mem_of_find?_eq_some found,List.find?_some found⟩

private theorem pick_exists {es : Edges} {as : Row} {r : Row} :
    (pick es as r).isSome = true ↔ ∃ v ∈ r, allowed es as v = true := by
  cases h : pick es as r with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    rintro ⟨v,vr,ok⟩
    exact List.find?_eq_none.mp h v vr ok
  | some v => exact ⟨fun _ => ⟨v,(pick_data h).1,(pick_data h).2⟩,fun _ => rfl⟩

private theorem greedy_bound (es : Edges) (as : Row) (rs : Rows) :
    (greedy es as rs).length ≤ rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : pick es as r <;> simp [greedy,h] at ih ⊢ <;> omega

theorem greedy_full {es : Edges} {as : Row} {rs : Rows} :
    (greedy es as rs).length = rs.length ↔ ∀ r ∈ rs, ∃ v ∈ r, allowed es as v = true := by
  induction rs with
  | nil => simp [greedy]
  | cons r tail ih =>
    cases h : pick es as r with
    | none =>
      have cap := greedy_bound es as tail
      constructor
      · intro impossible
        change ((pick es as r).toList ++ greedy es as tail).length = tail.length+1 at impossible
        simp [h] at impossible
        omega
      · intro complete
        obtain ⟨v,vr,ok⟩ := complete r List.mem_cons_self
        exact (List.find?_eq_none.mp h v vr ok).elim
    | some v =>
      have just : (greedy es as (r :: tail)).length = tail.length+1 ↔
          (greedy es as tail).length = tail.length := by
        change ((pick es as r).toList ++ greedy es as tail).length = tail.length+1 ↔ _
        simp only [h,Option.toList,List.length_append,List.length_cons,List.length_nil]
        omega
      rw [show (r :: tail).length = tail.length+1 from rfl,just,ih]
      constructor
      · intro later q hq
        rcases List.mem_cons.mp hq with rfl | used
        · exact ⟨v,(pick_data h).1,(pick_data h).2⟩
        · exact later q used
      · exact fun linked q hq => linked q (List.mem_cons_of_mem _ hq)

private theorem greedy_used {es : Edges} {as : Row} {rs : Rows} {v : Nat}
    (used : v ∈ greedy es as rs) : v ∈ rs.flatten ∧ allowed es as v = true := by
  obtain ⟨r,hr,t⟩ := List.mem_flatMap.mp used
  cases h : pick es as r with
  | none => simp [h] at t
  | some w =>
    have eq : v = w := by simpa [h] using t
    subst v
    exact ⟨List.mem_flatten.mpr ⟨r,hr,(pick_data h).1⟩,(pick_data h).2⟩

theorem greedy_meets {es : Edges} {as : Row} {rs : Rows}
    (full : (greedy es as rs).length = rs.length) : Meets rs (greedy es as rs) := by
  intro r hr
  have found := pick_exists.mpr (greedy_full.mp full r hr)
  cases pickAt : pick es as r with
  | none => simp [pickAt] at found
  | some v =>
    exact ⟨v,(pick_data pickAt).1,List.mem_flatMap.mpr ⟨r,hr,by simp [pickAt]⟩⟩

theorem allowed_iff {es : Edges} {as : Row} {v : Nat} :
    allowed es as v = true ↔ ∀ ⦃u⦄, u ∈ as → (u,v) ∉ es ∧ (v,u) ∉ es := by
  simp [allowed,adjacent,List.all_eq_true]

theorem greedy_independent {es : Edges} {as : Row} {rs : Rows}
    (fixed : Independent es as) (free : Independent es rs.flatten) :
    Independent es (as ++ greedy es as rs) := by
  rintro ⟨x,y⟩ he ⟨hx,hy⟩
  rcases List.mem_append.mp hx with ax | fx <;> rcases List.mem_append.mp hy with ay | fy
  · exact fixed _ he ⟨ax,ay⟩
  · exact (allowed_iff.mp (greedy_used fy).2 ax).1 he
  · exact (allowed_iff.mp (greedy_used fx).2 ay).2 he
  · exact free _ he ⟨(greedy_used fx).1,(greedy_used fy).1⟩

theorem free_completion_exact {es : Edges} {as : Row} {rs : Rows}
    (fixed : Independent es as) (free : Independent es rs.flatten) :
    (greedy es as rs).length = rs.length ↔
      ∃ extra : Row, extra ⊆ rs.flatten ∧ Meets rs extra ∧ Independent es (as ++ extra) := by
  constructor
  · intro done
    exact ⟨_,fun _ used => (greedy_used used).1,greedy_meets done,greedy_independent fixed free⟩
  · rintro ⟨extra,_,meets,independent⟩
    apply greedy_full.mpr
    intro r hr
    obtain ⟨v,vr,chosen⟩ := meets r hr
    refine ⟨v,vr,allowed_iff.mpr (fun u hu => ⟨?_,?_⟩)⟩
    · exact fun edge => independent (u,v) edge ⟨List.mem_append_left _ hu,List.mem_append_right _ chosen⟩
    · exact fun edge => independent (v,u) edge ⟨List.mem_append_right _ chosen,List.mem_append_left _ hu⟩

def lock (rs : Rows) (j : Nat) : Row := rs.map (fun r => r.getD j 0)

def coversPosition (rs : Rows) (j : Nat) : Bool := rs.all (fun r => decide (j < r.length))

def trial (es : Edges) (left right : Rows) (j : Nat) : Option Row :=
  if coversPosition left j then
    let as := lock left j
    let bs := greedy es as right
    if bs.length = right.length then some (as ++ bs) else none
  else none

theorem trial_some_exact {es : Edges} {left right : Rows} {j : Nat}
    (placed : coversPosition left j = true)
    (fixed : Independent es (lock left j)) (free : Independent es right.flatten) :
    (trial es left right j).isSome = true ↔
      ∃ extra : Row, extra ⊆ right.flatten ∧ Meets right extra ∧
        Independent es (lock left j ++ extra) := by
  rw [← free_completion_exact fixed free]
  simp [trial,placed]

def choiceRows (f : CNF Nat) : Rows :=
  (f.filter (fun r => !r.isEmpty && r.all Prod.snd)).map (List.map Prod.fst)

def denialRows (f : CNF Nat) : CNF Nat :=
  f.filter (fun r => decide (r.length = 2) && r.all (fun l => !l.2))

def denial (r : Clause Nat) : Edge := ((r.getD 0 (0,false)).1,(r.getD 1 (0,false)).1)

def denials (f : CNF Nat) : Edges := (denialRows f).map denial

def owner (rs : Rows) (v : Nat) : Nat := rs.findIdx (fun r => r.contains v)

def rowArc (rs : Rows) (e : Edge) : ParityReach.Edge := (owner rs e.1,owner rs e.2,true)

def onRows (rs : Rows) (e : ParityReach.Edge) : Bool :=
  decide (e.1 < rs.length) && decide (e.2.1 < rs.length)

def rowGraph (rs : Rows) (es : Edges) : List ParityReach.Edge :=
  ((es.map (rowArc rs)).filter (onRows rs)).dedup

abbrev Context := Rows × (Edges × List ParityReach.Edge)

def context (f : CNF Nat) : Context :=
  let rs := choiceRows f
  let es := denials f
  (rs,es,rowGraph rs es)

def side (marks : List ParityReach.Mark) (rs : Rows) (b : Bool) : Rows :=
  (rs.zipIdx.filter (fun p => marks.contains (p.2,b))).map Prod.fst

abbrev Choices := Edges × (Rows × Rows)
abbrev Schedule := Bool × Nat

def schedules : List Schedule := [(false,0),(false,1),(false,2),(true,0),(true,1),(true,2)]

def play (p : Choices) (s : Schedule) : Option Row :=
  if s.1 then trial p.1 p.2.2 p.2.1 s.2 else trial p.1 p.2.1 p.2.2 s.2

def choose (p : Choices) : Row :=
  (((schedules.map (play p)).find? Option.isSome).getD none).getD []

def atRoot (marks : List ParityReach.Mark) (i : Nat) : Bool :=
  marks.all (fun m => decide (i ≤ m.1))

def visit (p : Context) (i : Nat) : Row :=
  let marks := ParityReach.anchored (p.2.2,[(i,false)])
  if atRoot marks i then choose (p.2.1,side marks p.1 false,side marks p.1 true)
  else []

def candidate (f : CNF Nat) : Row :=
  let p := context f
  p.1.zipIdx.flatMap (fun q => visit p q.2)

def verifies (f : CNF Nat) (xs : Row) : Bool :=
  NAE.SharedSelectors.widthCheck f && f.eval (fun v => xs.contains v)

def solve (f : CNF Nat) : Option Row :=
  let xs := candidate f
  if verifies f xs then some xs else none

theorem solve_verified {f : CNF Nat} {xs : Row} (hit : solve f = some xs) :
    verifies f xs = true := by
  unfold solve at hit
  dsimp only at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    assumption
  · simp at hit

theorem solve_model {f : CNF Nat} {xs : Row} (hit : solve f = some xs) :
    f.eval (fun v => xs.contains v) = true :=
  ((Bool.and_eq_true _ _).mp (solve_verified hit)).2

theorem solve_sound {f : CNF Nat} {xs : Row} (hit : solve f = some xs) : f ∈ ThreeSAT := by
  have checked := (Bool.and_eq_true _ _).mp (solve_verified hit)
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp checked.1 r hr),
    fun v => xs.contains v,checked.2⟩

def liftWitness (f : CNF Nat) (xs : Row) : Row :=
  (NAE.SharedSelectors.compile f).distinctVars.filter
    (NAE.SharedSelectors.extend (xs.contains ·) (NAE.SharedSelectors.keys f))

theorem liftWitness_full_score {f : CNF Nat} {xs : Row} (valid : verifies f xs = true) :
    NAE.GlobalCut.score (fun l => l.eval (fun v => (liftWitness f xs).contains v))
      (NAE.SharedSelectors.cutInstance f).1 = (NAE.SharedSelectors.cutInstance f).2 := by
  let q := NAE.SharedSelectors.compile f
  let extend := NAE.SharedSelectors.extend (xs.contains ·) (NAE.SharedSelectors.keys f)
  have info := (Bool.and_eq_true _ _).mp valid
  have model : q.evalNAE extend = true := by
    simpa only [q,extend,NAE.SharedSelectors.compile,ite_eq_left info.1] using
      NAE.SharedSelectors.source_to_raw info.1 info.2
  have agreement : ∀ v ∈ q.vars, (liftWitness f xs).contains v = extend v := by
    intro v seen
    apply Bool.eq_iff_iff.mpr
    simp [liftWitness,q,extend,CNF.mem_distinctVars.mpr seen]
  exact (NAE.SharedSelectors.signed_score_exact (NAE.SharedSelectors.compile_width f) _).mpr
    ((CNF.evalNAE_congr agreement).trans model)

def solveCut (f : CNF Nat) : Option Row := (solve f).map (liftWitness f)

theorem solveCut_full_score {f : CNF Nat} {ys : Row} (hit : solveCut f = some ys) :
    NAE.GlobalCut.score (fun l => l.eval (ys.contains ·))
      (NAE.SharedSelectors.cutInstance f).1 = (NAE.SharedSelectors.cutInstance f).2 := by
  unfold solveCut at hit
  cases res : solve f with
  | none => simp [res] at hit
  | some xs =>
    simp only [res,Option.map_some,Option.some.injEq] at hit
    rw [← hit]
    exact liftWitness_full_score (solve_verified res)

end CanonicalResidual.ProjectionWidth.ChoiceBipartite
