import ResidualHornSharedProductAliasTable

/-! Transfer the binary side's affine consequences, then substitute signed classes before lifting. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames Joint)
open AffineRows (Equations)
open Cofactor (Assignment AgreesOutside)
open AffineClauseLearning (pin)
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone (lookup rewrite rewrite_exact view residual)

local notation "backboneRow" => CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone.row
local notation "backboneRestore" => CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone.restore

set_option maxHeartbeats 2000000
set_option maxRecDepth 19000

def transfer (p : Frames) : Frames := (p.1,(AffineFrameFeedback.enrich (p.2,p.1)).1)

theorem transfer_exact (p : Frames) : Joint (transfer p) ↔ Joint p :=
  exists_congr (fun a => and_comm.trans ((AffineFrameFeedback.enrich_exact (p.2,p.1) a).trans and_comm))

def scope (F : Equations) : Scope := (F,XORSAT.labels F)

def affineQuotient (F : Equations) : Equations := AffineRows.project F (hidden (scope F))

def compact (p : Frames) : Frames := (rewrite (table (scope p.2),p.1),affineQuotient p.2)

theorem compact_exact (p : Frames) : Joint (compact p) ↔ Joint p := by
  let q := scope p.2
  constructor
  · rintro ⟨a,clauses,rows⟩
    obtain ⟨w,agrees,original⟩ := (AffineRows.project_exact ..).mp rows
    have reads : backboneRestore (table q) a = w := restore_agrees original agrees
    refine ⟨w,?_,original⟩
    have check := (rewrite_exact (table q) p.1 a).symm.trans clauses
    rw [reads] at check
    exact check
  · rintro ⟨a,clauses,rows⟩
    have reads : backboneRestore (table q) a = a := restore_agrees rows (fun _ _ => rfl)
    refine ⟨a,?_,(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,rows⟩⟩
    have rule := rewrite_exact (table q) p.1 a
    rw [reads] at rule
    exact rule.trans clauses

private theorem retained_choice {q : Scope} {x : Nat} (known : x ∈ q.2) (keep : x ∉ hidden q) :
    constant q.1 x = none ∧ (representative (q,x)).1 = x := by
  have no : unnecessary (q,x) = false := Bool.eq_false_iff.mpr fun yes => keep (List.mem_filter.mpr ⟨known,yes⟩)
  cases h : constant q.1 x with
  | none => exact ⟨rfl,by simpa [unnecessary,choose,h] using no⟩
  | some b => simp [unnecessary,choose,h] at no

private theorem retained_first {q : Scope} {x : Nat} (known : x ∈ q.2) (keep : x ∉ hidden q) :
    firstOf (q,x) = some x := by
  have retained := (retained_choice known keep).2
  cases h : firstOf (q,x) with
  | none => exact False.elim (List.find?_eq_none.mp h x known (class_refl ..))
  | some y => simp [representative,h] at retained; simp [retained]

private theorem original_affine_label {F : Equations} {x : Nat} (used : x ∈ XORSAT.labels (affineQuotient F)) :
    x ∈ XORSAT.labels F ∧ x ∉ hidden (scope F) := by
  obtain ⟨e,he,hx⟩ := XORSAT.mem_labels.mp used
  refine ⟨(AffineRows.project_board F (hidden (scope F)) e he).subset hx,?_⟩
  exact fun off => AffineRows.project_omits _ _ off e he hx

theorem quotient_affine_no_constant {F : Equations} {x : Nat} (used : x ∈ XORSAT.labels (affineQuotient F)) (b : Bool) :
    AffineWidthTwo.implies (affineQuotient F,pin (x,b)) = false := by
  have scope := original_affine_label used
  have non := (retained_choice scope.1 scope.2).1
  apply Bool.eq_false_iff.mpr
  intro forced
  have law : ∀ a,F.Holds a → (pin (x,b)).Holds a := fun a on =>
    (AffineWidthTwo.implies_exact ..).mp forced a ((AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,on⟩)
  exact constant_none (show constant F x = none from non) b
    (fun a on => (AffineClauseVolume.pin_holds a (x,b)).mp (law a on))

theorem quotient_affine_no_alias {F : Equations} {x y : Nat} (hx : x ∈ XORSAT.labels (affineQuotient F))
    (hy : y ∈ XORSAT.labels (affineQuotient F)) (distinct : x ≠ y) :
    sameClass (affineQuotient F) x y = false := by
  apply Bool.eq_false_iff.mpr
  intro forced
  obtain ⟨c,relation⟩ := (class_exact ..).mp forced
  have same : sameClass F x y = true := (class_exact ..).mpr ⟨c,fun a on =>
    relation a ((AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,on⟩)⟩
  have xs := original_affine_label hx
  have ys := original_affine_label hy
  exact distinct (Option.some.inj ((retained_first xs.1 xs.2).symm.trans
    ((same_first same).trans (retained_first ys.1 ys.2))))

private theorem rewrite_row {q : Scope} {f : CNF Nat} {r : Clause Nat} (used : r ∈ rewrite (table q,f)) :
    ∃ old ∈ f,r = (((old.map fun l => view (table q,l)).filter fun d => !d.1.isSome).map Prod.snd).dedup := by
  obtain ⟨old,inside,mark⟩ := List.mem_filterMap.mp (List.mem_filter.mp used).1
  change backboneRow (table q,old) = some r at mark
  unfold CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone.row
    CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone.residual at mark
  split at mark
  · contradiction
  · exact ⟨old,inside,(Option.some.inj mark).symm⟩

theorem compact_thin {p : Frames} (thin : Thin p.1) : Thin (compact p).1 := by
  intro r used
  obtain ⟨old,inside,rfl⟩ := rewrite_row used
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map]
  exact (List.length_filter_le ..).trans (by simpa only [List.length_map] using thin old inside)

theorem compact_omits_hidden (p : Frames) : ∀ x ∈ coordinateNames (compact p),x ∉ hidden (scope p.2) := by
  classical
  let q := scope p.2
  intro x used
  rcases List.mem_append.mp (List.mem_dedup.mp used) with bin | equ
  · obtain ⟨c,hc,b,hl⟩ := CNF.mem_vars.mp bin
    obtain ⟨r,_,rfl⟩ := rewrite_row hc
    obtain ⟨d,dd,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
    obtain ⟨original,free⟩ := List.mem_filter.mp dd
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp original
    have nonconstant : (lookup (table q,l.1)).1 = none := by
      change !(view (table q,l)).1.isSome = true at free
      cases h : (lookup (table q,l.1)).1 <;> simp [view,h] at free ⊢
    have newName : x = (lookup (table q,l.1)).2.1 := by
      have eq := congrArg Prod.fst eq
      change (view (table q,l)).2.1 = x at eq
      rw [← eq]
      rcases l with ⟨v,sign⟩
      cases sign <;> rfl
    rw [lookup_table] at newName nonconstant
    by_cases known : l.1 ∈ q.2
    · rw [ite_eq_left known] at newName nonconstant
      cases h : constant q.1 l.1 with
      | some bit => simp [choose,h] at nonconstant
      | none =>
        rw [choose,h] at newName
        exact newName ▸ (representative_home known h).2
    · rw [ite_eq_right known] at newName
      exact fun h => known (newName ▸ (List.mem_filter.mp h).1)
  · exact (original_affine_label equ).2

def quotient (p : Frames) : Frames :=
  let q := transfer p
  if XORSAT.solve q.2 then compact q else ([[]],[])

theorem quotient_exact (p : Frames) : Joint (quotient p) ↔ Joint p := by
  by_cases live : XORSAT.solve (transfer p).2 = true
  · simpa only [quotient,live,ite_true] using (compact_exact (transfer p)).trans (transfer_exact p)
  · have impossible : ¬ Joint p := by
      intro h
      obtain ⟨a,_,on⟩ := (transfer_exact p).mpr h
      exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩)
    have rejects : ¬ Joint (quotient p) := by simp [quotient,live,Joint,CNF.eval_cons,Clause.eval_nil]
    exact iff_of_false rejects impossible

theorem quotient_thin {p : Frames} (thin : Thin p.1) : Thin (quotient p).1 := by
  by_cases live : XORSAT.solve (transfer p).2 = true
  · simpa only [quotient,live,ite_true] using compact_thin (p := transfer p) thin
  · simp [quotient,live,Thin]

def Separated (F : Equations) : Prop :=
  (∀ x ∈ XORSAT.labels F,∀ b,AffineWidthTwo.implies (F,pin (x,b)) = false) ∧
    ∀ x ∈ XORSAT.labels F,∀ y ∈ XORSAT.labels F,x ≠ y → sameClass F x y = false

private theorem otherBit {b c : Bool} (different : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem separated_pairs_survive {F : Equations} (sep : Separated F) {x y : Nat}
    (hx : x ∈ XORSAT.labels F) (hy : y ∈ XORSAT.labels F) (distinct : x ≠ y) (b c : Bool) :
    ∃ a,F.Holds a ∧ a x = b ∧ a y = c := by
  classical
  have one (v : Nat) (live : v ∈ XORSAT.labels F) (s : Bool) : ∃ a,F.Holds a ∧ a v = s := by
    by_contra no
    have forced : AffineWidthTwo.implies (F,pin (v,!s)) = true := (AffineWidthTwo.implies_exact ..).mpr
      fun a on => (AffineClauseVolume.pin_holds a (v,!s)).mpr (otherBit fun h => no ⟨a,on,h⟩)
    exact Bool.false_ne_true ((sep.1 v live (!s)).symm.trans forced)
  by_contra absent
  obtain ⟨l,lon,lx⟩ := one x hx b
  obtain ⟨r,ron,ry⟩ := one y hy c
  have ly := otherBit fun h => absent ⟨l,lon,lx,h⟩
  have rx := otherBit fun h => absent ⟨r,ron,h,ry⟩
  have far (a : Assignment) (on : F.Holds a) (ax : a x = !b) (ay : a y = !c) : False := by
    refine absent ⟨fun v => l v + r v + a v,AffineWidthTwo.mix3 lon ron on,?_ ,?_⟩
    · dsimp only; rw [lx,rx,ax]; cases b <;> rfl
    · dsimp only; rw [ly,ry,ay]; cases c <;> rfl
  have law (a : Assignment) (on : F.Holds a) : a x + a y = b + !c := by
    by_cases eq : a x = b
    · rw [eq,otherBit (fun h => absent ⟨a,on,eq,h⟩)]
    · have off := otherBit eq
      have h : a y = c := by
        by_contra miss
        exact far a on off (otherBit miss)
      rw [off,h]
      cases b <;> cases c <;> rfl
  have same := (class_exact F x y).mpr ⟨b + !c,law⟩
  exact Bool.false_ne_true ((sep.2 x hx y hy distinct).symm.trans same)

theorem quotient_separated (p : Frames) : Separated (quotient p).2 := by
  by_cases live : XORSAT.solve (transfer p).2 = true
  · have h : Separated (compact (transfer p)).2 :=
      ⟨fun _ hx => quotient_affine_no_constant hx,fun _ hx _ hy => quotient_affine_no_alias hx hy⟩
    simpa only [quotient,live,ite_true] using h
  · change Separated (if XORSAT.solve (transfer p).2 then compact (transfer p) else ([[]],[])).2
    simp only [live,Separated]
    constructor
    · intro x hx
      obtain ⟨_,impossible,_⟩ := XORSAT.mem_labels.mp hx
      exact (List.not_mem_nil impossible).elim
    · intro x hx
      obtain ⟨_,impossible,_⟩ := XORSAT.mem_labels.mp hx
      exact (List.not_mem_nil impossible).elim

private theorem separation_preserved {F G : Equations} (separated : Separated F)
    (scope : XORSAT.labels G ⊆ XORSAT.labels F) (keep : ∀ a,F.Holds a → G.Holds a) : Separated G := by
  constructor
  · intro x hx b
    apply Bool.eq_false_iff.mpr
    intro yes
    have forced := (AffineWidthTwo.implies_exact ..).mpr (fun a on => (AffineWidthTwo.implies_exact ..).mp yes a (keep a on))
    exact Bool.false_ne_true ((separated.1 x (scope hx) b).symm.trans forced)
  · intro x hx y hy distinct
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨b,rule⟩ := (class_exact ..).mp yes
    have same : sameClass F x y = true := (class_exact ..).mpr ⟨b,fun a on => rule a (keep a on)⟩
    exact Bool.false_ne_true ((separated.2 x (scope hx) y (scope hy) distinct).symm.trans same)

private theorem reduce_affine_inherits (p : Frames) (a : Assignment) (on : p.2.Holds a) :
    (Frontier.reduce p).2.Holds a := by
  have one (q : Frames) (holds : q.2.Holds a) : (Frontier.step q).2.Holds a := by
    by_cases small : Frontier.size (Frontier.candidate q) < Frontier.size q
    · have next : (Frontier.candidate q).2.Holds a :=
        (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,holds⟩
      simpa [Frontier.step,small] using next
    · simpa only [Frontier.step,small,ite_false] using holds
  suffices ∀ n,(Prod.snd ((Frontier.step^[n]) p)).Holds a from this _
  intro n
  induction n with
  | zero => exact on
  | succ n ih => rw [Function.iterate_succ_apply']; exact one _ ih

def normal (p : Frames) : Frames := Frontier.reduce (quotient p)

theorem normal_exact {p : Frames} (thin : Thin p.1) : Joint (normal p) ↔ Joint p :=
  (Frontier.reduce_exact (quotient_thin thin)).trans (quotient_exact p)

theorem normal_ready (p : Frames) : Frontier.step (normal p) = normal p ∧ Separated (normal p).2 := by
  refine ⟨Frontier.reduce_fixed _,?_⟩
  exact separation_preserved (quotient_separated p) (Frontier.reduce_affine_scope _) (reduce_affine_inherits _)

def solve (p : Frames) : Option Bool := (Frontier.solve (quotient p)).orElse fun _ => Frontier.solve p

theorem solve_exact {p : Frames} {b : Bool} (hit : solve p = some b) : b = true ↔ Joint p := by
  cases first : Frontier.solve (quotient p) with
  | none => exact Frontier.solve_exact (by simpa [solve,first] using hit)
  | some v =>
    have eq : v = b := by simpa [solve,first] using hit
    subst b
    exact (Frontier.solve_exact first).trans (quotient_exact p)

theorem solve_extends {p : Frames} {b : Bool} (prior : Frontier.solve p = some b) : solve p = some b := by
  cases first : Frontier.solve (quotient p) with
  | none => simp [solve,first,prior]
  | some v =>
    have same := (Frontier.solve_exact first).trans ((quotient_exact p).trans (Frontier.solve_exact prior).symm)
    have equal : v = b := by cases v <;> cases b <;> simp_all
    simp [solve,first,equal]

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.AliasQuotient
