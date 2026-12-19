import ResidualJointBoundaryTwoSharedEncode
import ResidualIncidenceSaturatedNative
import ResidualPairUniversalEraseNative

namespace CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared

open Cslib.Logic.PL
open IncidenceSaturated (Input retained pairNames)

set_option maxHeartbeats 950000
set_option maxRecDepth 12500

private def blank : Cell := (0,false)

def decode (fs : CNF Nat) : Layout :=
  let first := fs.getD 0 []
  let second := fs.getD 1 []
  let third := fs.getD 2 []
  let fourth := fs.getD 3 []
  let u := first.getD 1 blank
  let v := first.getD 2 blank
  (((u,v),(second.getD 1 blank,second.getD 2 blank),(fourth.getD 1 blank,fourth.getD 2 blank)),
    u.2 != (third.getD 1 blank).2,v.2 != (third.getD 2 blank).2)

theorem decode_two (p : Layout) (x y : Nat) : decode (two p x y) = p := by
  rcases p with ⟨w,first,second⟩
  rcases w with ⟨⟨⟨u,us⟩,⟨v,vs⟩⟩,left,right⟩
  cases us <;> cases vs <;> cases first <;> cases second <;> rfl

def names (p : Layout) : List Nat := (List.finRange 6).map (name p)

def shapeCheck (p : Layout) : Bool := (names p).dedup.length == 6

def freshCheck (p : Layout) (x : Nat) : Bool := !(names p).contains x

theorem shape_check (p : Layout) : shapeCheck p = true ↔ Shape p := by
  rw [shapeCheck,beq_iff_eq]
  have count : (names p).length = 6 := by simp [names]
  rw [← count,← List.nodup_iff_length_dedup_eq]
  unfold names Shape
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange 6)]
  simp [Function.Injective]

theorem fresh_check (p : Layout) (x : Nat) : freshCheck p x = true ↔ Fresh p x := by
  have present : x ∈ names p ↔ ∃ i,name p i = x := by
    simp [names]
  constructor
  · intro outside i eq
    have off : x ∉ names p := by simpa [freshCheck] using outside
    exact off (present.mpr ⟨i,eq.symm⟩)
  · intro fresh
    have off : x ∉ names p := by
      intro listed
      obtain ⟨i,same⟩ := present.mp listed
      exact fresh i same.symm
    simp [freshCheck,off]

abbrev Candidate := Input × Layout

def validAgainst (d : Candidate) (rows : CNF Nat) : Bool :=
  let (x,y) := d.1.2
  let q := d.2
  (x != y) && shapeCheck q && freshCheck q x && freshCheck q y &&
    (q.2.1 == q.2.2) && (rows == two q x y)

def valid (d : Candidate) : Bool := validAgainst d (IncidenceSaturated.touched d.1)

def replacement (d : Candidate) : CNF Nat :=
  retained d.1 ++ one d.2 d.1.2.1

def checkAgainst (d : Candidate) (rows : CNF Nat) : Option (CNF Nat) :=
  if validAgainst d rows then some (replacement d) else none

def check (d : Candidate) : Option (CNF Nat) := checkAgainst d (IncidenceSaturated.touched d.1)

def compile (p : Input) : Option (CNF Nat) :=
  let rows := IncidenceSaturated.touched p
  checkAgainst (p,decode rows) rows

theorem valid_exact (p : Input) (q : Layout) :
    valid (p,q) = true ↔ p.2.1 ≠ p.2.2 ∧ Shape q ∧ Fresh q p.2.1 ∧ Fresh q p.2.2 ∧
      q.2.1 = q.2.2 ∧ IncidenceSaturated.touched p = two q p.2.1 p.2.2 := by
  simp [valid,validAgainst,Bool.and_eq_true,shape_check,fresh_check,and_assoc]

private theorem models_with_frame (p : Input) (f : CNF Nat) (aux : Finset Nat)
    (included : ∀ v ∈ aux,v ∈ pairNames p) (a : Assignment) :
    ExtendsBy (retained p ++ f) aux a ↔ (retained p).eval a = true ∧ ExtendsBy f aux a := by
  have keeps (b : Assignment) (agree : ∀ v ∉ aux,b v = a v) : (retained p).eval b = (retained p).eval a :=
    IncidenceSaturated.retained_agree p (fun v off => agree v (fun used => off (included v used)))
  constructor
  · rintro ⟨b,agrees,yes⟩
    rw [CNF.eval_append,Bool.and_eq_true] at yes
    exact ⟨(keeps b agrees).symm.trans yes.1,b,agrees,yes.2⟩
  · rintro ⟨known,b,agrees,yes⟩
    refine ⟨b,agrees,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    exact ⟨(keeps b agrees).trans known,yes⟩

private theorem original_with_frame {p : Input} {q : Layout} (views : IncidenceSaturated.touched p = two q p.2.1 p.2.2)
    (aux : Finset Nat) (a : Assignment) :
    ExtendsBy p.1 aux a ↔ ExtendsBy (retained p ++ two q p.2.1 p.2.2) aux a := by
  unfold ExtendsBy
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [CNF.eval_append,Bool.and_eq_true,← views,IncidenceSaturated.eval_parts]

theorem check_exact {p : Input} {q : Layout} {g : CNF Nat} (hit : check (p,q) = some g)
    (a : Assignment) :
    ExtendsBy g {p.2.1} a ↔ ExtendsBy p.1 {p.2.1,p.2.2} a := by
  change (if valid (p,q) then some (replacement (p,q)) else none) = some g at hit
  split at hit
  · rename_i ok
    cases Option.some.inj hit
    obtain ⟨diff,_,fx,fy,same,views⟩ := (valid_exact p q).mp ok
    have left : ∀ v ∈ ({p.2.1} : Finset Nat),v ∈ pairNames p := by intro v h; simp [pairNames,Finset.mem_singleton.mp h]
    have right : ∀ v ∈ ({p.2.1,p.2.2} : Finset Nat),v ∈ pairNames p := by
      simp [pairNames]
    change ExtendsBy (retained p ++ one q p.2.1) {p.2.1} a ↔ _
    rw [original_with_frame views,models_with_frame p _ _ left,models_with_frame p _ _ right,
      one_exact fx same a,two_exact diff fx fy a]
  · contradiction

theorem check_width {p : Input} {q : Layout} {g : CNF Nat} (hit : check (p,q) = some g)
    (width : ∀ r ∈ p.1,r.length ≤ 3) : ∀ r ∈ g,r.length ≤ 3 := by
  change (if valid (p,q) then some (replacement (p,q)) else none) = some g at hit
  split at hit
  · cases Option.some.inj hit
    intro r used
    rcases List.mem_append.mp used with old | new
    · exact width r (List.mem_filter.mp old).1
    · exact one_width q p.2.1 r new
  · contradiction

theorem check_removes {p : Input} {q : Layout} {g : CNF Nat} (hit : check (p,q) = some g) :
    p.2.2 ∉ g.vars := by
  change (if valid (p,q) then some (replacement (p,q)) else none) = some g at hit
  split at hit
  · rename_i ok
    cases Option.some.inj hit
    obtain ⟨diff,_,_,fresh,_,_⟩ := (valid_exact p q).mp ok
    intro used
    change p.2.2 ∈ (retained p ++ one q p.2.1).vars at used
    rw [CNF.vars_append,List.mem_append] at used
    rcases used with old | new
    · obtain ⟨r,hr,b,hello⟩ := CNF.mem_vars.mp old
      have h : IncidenceAutarky.touch (pairNames p) r = true :=
        List.any_eq_true.mpr ⟨(p.2.2,b),hello,by simp [pairNames]⟩
      have no := (List.mem_filter.mp hr).2
      simp [h] at no
    · exact one_avoids diff fresh new
  · contradiction

theorem compile_exact {p : Input} {g : CNF Nat} (hit : compile p = some g) (a : Assignment) :
    ExtendsBy g {p.2.1} a ↔ ExtendsBy p.1 {p.2.1,p.2.2} a :=
  check_exact hit a

theorem compile_sat {p : Input} {g : CNF Nat} (hit : compile p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (compile_exact hit a).mp ⟨a,fun _ _ => rfl,yes⟩
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (compile_exact hit a).mpr ⟨a,fun _ _ => rfl,yes⟩
    exact ⟨b,model⟩

theorem compile_on_shape {p : Input} {q : Layout} (diff : p.2.1 ≠ p.2.2) (shape : Shape q)
    (fx : Fresh q p.2.1) (fy : Fresh q p.2.2) (same : q.2.1 = q.2.2)
    (views : IncidenceSaturated.touched p = two q p.2.1 p.2.2) :
    compile p = some (retained p ++ one q p.2.1) := by
  change check (p,decode (IncidenceSaturated.touched p)) = _
  have found : decode (IncidenceSaturated.touched p) = q := by rw [views,decode_two]
  rw [found]
  change (if valid (p,q) then some (replacement (p,q)) else none) = _
  rw [ite_eq_left ((valid_exact p q).mpr ⟨diff,shape,fx,fy,same,views⟩)]
  rfl

theorem compile_declines_mixed {p : Input} {q : Layout} (views : IncidenceSaturated.touched p = two q p.2.1 p.2.2)
    (mixed : q.2.1 ≠ q.2.2) : compile p = none := by
  change check (p,decode (IncidenceSaturated.touched p)) = _
  have found : decode (IncidenceSaturated.touched p) = q := by rw [views,decode_two]
  have no : ¬ valid (p,q) = true := fun ok => mixed ((valid_exact p q).mp ok).2.2.2.2.1
  rw [found]
  change (if valid (p,q) then some (replacement (p,q)) else none) = _
  rw [ite_eq_right no]

end CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared
