import ResidualAffineObservationRankPrivateGroupPhaseQuotientNative

/-! If the private clause observations have low rank, quantify over their
possible shifts and seek a compatible denial for each shift. The exterior
rank places no restriction on this procedure. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable deny deny_exact)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)
open AffineTriangularPivots (cold_exact)
open PrivateGroupMass (directions locked locked_exact remainder mem_remainder dropGroup)
open Phases (Input words words_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)
open ClosedComponentSqueeze (assignments_count assignments_of_fits)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Hardness (kernel_xor_exact)

set_option maxHeartbeats 1800000
set_option maxRecDepth 17500

abbrev Denials := List Equations
abbrev Tests := List Denials
abbrev Frame := Query × List Nat
abbrev Mask := List Nat × List Bool

def frame (p : Input) : Frame :=
  let H := directions p.1.1 p.1.2
  ((H,p.2),cutBasis H p.2.distinctVars)

private theorem zero_directions (F : Equations) (outside : List Nat) :
    (directions F outside).Holds (fun _ => false) := by
  refine (holds_append ..).mpr ⟨(cold_exact ..).mpr (fun _ _ => rfl),?_⟩
  apply AffineTriangularPivots.zero_model
  intro e he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
  rfl

private theorem quiet_model {F : Equations} {outside : List Nat}
    {a d : Assignment} (ha : F.Holds a) (hd : (directions F outside).Holds d) :
    F.Holds (FlipNormalization.xor a d) ∧ ∀ v ∈ outside, (FlipNormalization.xor a d) v = a v := by
  obtain ⟨pins,hom⟩ := (holds_append ..).mp hd
  refine ⟨AffineTriangularPivots.xor_board ha (fun e he => hom ⟨e.vars,false⟩ (List.mem_map_of_mem he)),?_⟩
  intro v hv
  change (a v ^^ d v) = a v
  rw [(cold_exact ..).mp pins v hv,Bool.xor_false]

private theorem difference_dir {F : Equations} {outside : List Nat} {a b : Assignment}
    (ha : F.Holds a) (hb : F.Holds b) (agree : ∀ v ∈ outside, b v = a v) :
    (directions F outside).Holds (FlipNormalization.xor a b) := by
  refine (holds_append ..).mpr ⟨(cold_exact ..).mpr ?_,(kernel_xor_exact ha b).mpr hb⟩
  intro v hv
  change (a v ^^ b v) = false
  rw [agree v hv]
  cases a v <;> rfl

def phaseValue (F : Equations) (v : Nat) : Bool := XORSAT.solve (pin (v,true) :: F)

def phaseMask (f : Frame) (w : List Bool) : Mask :=
  let ns := f.1.2.distinctVars
  (ns,ns.map (phaseValue (phaseBoard f.1 f.2 w)))

def shift (m : Mask) (l : Literal Nat) : Literal Nat :=
  (l.1,l.2 ^^ SameScopeTrim.value m.1 m.2 l.1)

def shiftedDenials (f : Frame) (w : List Bool) : Denials :=
  let m := phaseMask f w
  (f.1.2.map fun c => deny (c.map (shift m))).dedup

def tests (cap : Nat) (f : Frame) : Tests :=
  ((words cap f.2).map (shiftedDenials f)).dedup

private theorem phase_value_exact {p : Input} {w : List Bool} (size : w.length = (frame p).2.length)
    {d : Assignment} (hd : (phaseBoard (frame p).1 (frame p).2 w).Holds d)
    {v : Nat} (used : v ∈ p.2.distinctVars) :
    phaseValue (phaseBoard (frame p).1 (frame p).2 w) v = d v := by
  apply Bool.eq_iff_iff.mpr
  rw [phaseValue,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨pinE,phaseE⟩ := (AffineClauseVolume.cons_holds ..).mp he
    have together := ((phase_scope_exact (q := (frame p).1) (cut := p.2.distinctVars) size hd e).mp phaseE).2 v used
    exact together.symm.trans pinE
  · intro yes
    exact ⟨d,(AffineClauseVolume.cons_holds ..).mpr ⟨yes,hd⟩⟩

private theorem mask_exact {p : Input} {w : List Bool} (width : w.length = (frame p).2.length)
    {d : Assignment} (hd : (phaseBoard (frame p).1 (frame p).2 w).Holds d)
    {v : Nat} (used : v ∈ p.2.distinctVars) :
    SameScopeTrim.value (phaseMask (frame p) w).1 (phaseMask (frame p) w).2 v = d v := by
  have named : v ∈ (frame p).1.2.distinctVars := used
  have lookup := List.idxOf_lt_length_iff.mpr named
  simpa [phaseMask,SameScopeTrim.value,lookup] using phase_value_exact width hd used

private theorem shift_clause_exact {p : Input} {w : List Bool} (width : w.length = (frame p).2.length)
    {d : Assignment} (hd : (phaseBoard (frame p).1 (frame p).2 w).Holds d) (a : Assignment)
    {c : Clause Nat} (used : c ∈ p.2) :
    Clause.eval a (c.map (shift (phaseMask (frame p) w))) = c.eval (FlipNormalization.xor a d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,yes⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    have seen : j.1 ∈ p.2.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,used,j.2,hj⟩)
    have bit := mask_exact width hd seen
    refine ⟨j,hj,?_⟩
    change a j.1 = (j.2 ^^ SameScopeTrim.value (phaseMask (frame p) w).1 (phaseMask (frame p) w).2 j.1) at yes
    change (a j.1 ^^ d j.1) = j.2
    rw [yes,bit]
    cases j.2 <;> cases d j.1 <;> rfl
  · rintro ⟨j,hj,yes⟩
    have seen : j.1 ∈ p.2.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,used,j.2,hj⟩)
    have bit := mask_exact width hd seen
    refine ⟨_,List.mem_map_of_mem hj,?_⟩
    change (a j.1 ^^ d j.1) = j.2 at yes
    change a j.1 = (j.2 ^^ SameScopeTrim.value (phaseMask (frame p) w).1 (phaseMask (frame p) w).2 j.1)
    rw [bit,← yes]
    cases a j.1 <;> cases d j.1 <;> rfl

theorem oneWord_exact {p : Input} {w : List Bool} (width : w.length = (frame p).2.length)
    {d : Assignment} (hd : (phaseBoard (frame p).1 (frame p).2 w).Holds d) (a : Assignment) :
    (∃ D ∈ shiftedDenials (frame p) w, D.Holds a) ↔ p.2.eval (FlipNormalization.xor a d) = false := by
  simp only [shiftedDenials,List.mem_dedup]
  constructor
  · rintro ⟨D,seen,denied⟩
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp seen
    have bad := (deny_exact ..).mp denied
    rw [shift_clause_exact width hd a hc] at bad
    apply Bool.eq_false_iff.mpr
    exact fun all => Bool.false_ne_true (bad.symm.trans ((CNF.eval_eq_true_iff ..).mp all c hc))
  · intro bad
    by_contra none
    have yes : p.2.eval (FlipNormalization.xor a d) = true := (CNF.eval_eq_true_iff ..).mpr (by
      intro c hc
      apply Bool.eq_true_of_not_eq_false
      intro failed
      have denyHere := (deny_exact (c.map (shift (phaseMask (frame p) w))) a).mpr
        ((shift_clause_exact width hd a hc).trans failed)
      exact none ⟨_,List.mem_map_of_mem hc,denyHere⟩)
    exact Bool.false_ne_true (bad.symm.trans yes)

def WitnessesAll (tests : Tests) (a : Assignment) : Prop :=
  ∀ ds ∈ tests, ∃ D ∈ ds, D.Holds a

theorem tests_exact {cap : Nat} {p : Input} (fits : (frame p).2.length ≤ cap)
    {a : Assignment} (ha : p.1.1.Holds a) :
    WitnessesAll (tests cap (frame p)) a ↔ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  constructor
  · intro testsHold
    rintro ⟨b,hb,sat⟩
    obtain ⟨baseB,agree⟩ := (locked_exact ..).mp hb
    let d := FlipNormalization.xor a b
    let w := (frame p).2.map d
    have width : w.length = (frame p).2.length := List.length_map _
    have listed : w ∈ words cap (frame p).2 := by
      rw [words_of_fits fits]
      exact (mem_bitWords ..).mpr width
    have testsMember : shiftedDenials (frame p) w ∈ tests cap (frame p) :=
      List.mem_dedup.mpr (List.mem_map_of_mem listed)
    have phaseD : (phaseBoard (frame p).1 (frame p).2 w).Holds d :=
      (holds_append ..).mpr ⟨(phasePins_exact width d).mpr rfl,difference_dir ha baseB agree⟩
    have no := (oneWord_exact width phaseD a).mp (testsHold _ testsMember)
    have flipBack : FlipNormalization.xor a d = b := by
      funext v
      change (a v ^^ (a v ^^ b v)) = b v
      cases a v <;> cases b v <;> rfl
    rw [flipBack,sat] at no
    contradiction
  · intro blocked ds used
    obtain ⟨w,listed,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    rw [words_of_fits fits] at listed
    have width := (mem_bitWords ..).mp listed
    have live : XORSAT.Satisfiable (frame p).1.1 := ⟨_,zero_directions p.1.1 p.1.2⟩
    obtain ⟨d,hd⟩ := phase_realizes (q := (frame p).1) live p.2.distinctVars width
    have dir : (directions p.1.1 p.1.2).Holds d := ((holds_append ..).mp hd).2
    have stays := quiet_model ha dir
    apply (oneWord_exact width hd a).mpr
    apply Bool.eq_false_iff.mpr
    exact fun yes => blocked ⟨_, (locked_exact ..).mpr stays,yes⟩

theorem test_count_bound {cap : Nat} {p : Input} (fits : (frame p).2.length ≤ cap) :
    (tests cap (frame p)).length ≤ 2^(frame p).2.length := by
  unfold tests
  apply (List.dedup_sublist _).length_le.trans
  simpa only [List.length_map,words_of_fits fits,assignments_of_fits fits] using (assignments_count fits).le

private theorem test_width {cap : Nat} {p : Input} {ds : Denials}
    (h : ds ∈ tests cap (frame p)) : ds.length ≤ p.2.length := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  exact (List.dedup_sublist _).length_le.trans (List.length_map _).le

/-- Depth-first simultaneous denial selection. Repeat tables and denials have
already been shared, and an inconsistent prefix needs no descendants. -/
def search : Nat → Equations → Tests → Bool
  | 0, F, tests => tests.isEmpty && XORSAT.solve F
  | fuel+1, F, tests =>
    if XORSAT.solve F then
      if tests.isEmpty then true else
        (tests.headD []).any (fun D => search fuel (D ++ F) tests.tail)
    else false

theorem search_exact {fuel : Nat} {F : Equations} {ts : Tests} (fits : ts.length ≤ fuel) :
    search fuel F ts = true ↔ ∃ a : Assignment, F.Holds a ∧ WitnessesAll ts a := by
  induction fuel generalizing F ts with
  | zero =>
    have nil : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst ts
    simp [search,WitnessesAll,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable]
  | succ fuel ih =>
    cases ts with
    | nil =>
      simp [search,WitnessesAll,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable]
    | cons ds rest =>
      have fewer : rest.length ≤ fuel := Nat.le_of_succ_le_succ fits
      have more (a : Assignment) : WitnessesAll (ds::rest) a ↔
          (∃ D ∈ ds, D.Holds a) ∧ WitnessesAll rest a := List.forall_mem_cons
      by_cases live : XORSAT.solve F = true
      · simp only [search,live,ite_true,List.isEmpty_cons,Bool.false_eq_true,ite_false,
          List.headD_cons,List.tail_cons,List.any_eq_true,more]
        constructor
        · rintro ⟨D,hD,found⟩
          obtain ⟨a,held,other⟩ := (ih fewer).mp found
          have parts := (holds_append ..).mp held
          exact ⟨a,parts.2,⟨D,hD,parts.1⟩,other⟩
        · rintro ⟨a,base,⟨D,hD,denied⟩,rest⟩
          exact ⟨D,hD,(ih fewer).mpr ⟨a,(holds_append ..).mpr ⟨denied,base⟩,rest⟩⟩
      · simp only [search,ite_eq_right live,Bool.false_eq_true,false_iff]
        rintro ⟨a,ha,_⟩
        exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)

/-- Count all complete choices before any affine prefix is rejected. -/
def choices : Tests → Nat
  | [] => 1
  | ds::ts => ds.length * choices ts

theorem choices_le (ts : Tests) (m : Nat) (fits : ∀ ds ∈ ts, ds.length ≤ m) :
    choices ts ≤ m^ts.length := by
  induction ts with
  | nil => rfl
  | cons ds ts ih =>
    simp only [choices,List.length_cons,pow_succ]
    rw [Nat.mul_comm _ m]
    exact Nat.mul_le_mul (fits ds List.mem_cons_self) (ih (fun r hr => fits r (List.mem_cons_of_mem _ hr)))

theorem count_controls (cap : Nat) (p : Input) (fits : (frame p).2.length ≤ cap) :
    (tests cap (frame p)).length ≤ 2^(frame p).2.length ∧
    choices (tests cap (frame p)) ≤ (max 1 p.2.length)^(2^(frame p).2.length) := by
  have count := test_count_bound fits
  refine ⟨count,(choices_le (tests cap (frame p)) (max 1 p.2.length) (fun _ h => (test_width h).trans (le_max_right 1 _))).trans ?_⟩
  exact Nat.pow_le_pow_right (by omega : 0 < max 1 p.2.length) count

def decideBlock (cap : Nat) (p : Input) : Option Bool :=
  let f := frame p
  if f.2.length ≤ cap then some (search (2^cap) p.1.1 (tests cap f)) else none

theorem decideBlock_exact {cap : Nat} {p : Input} {b : Bool} (hit : decideBlock cap p = some b) :
    b = true ↔ ∃ a : Assignment, p.1.1.Holds a ∧ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  by_cases fits : (frame p).2.length ≤ cap
  · have eq : search (2^cap) p.1.1 (tests cap (frame p)) = b := by
      simpa [decideBlock,fits] using hit
    have count := (test_count_bound fits).trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) fits)
    rw [← eq,search_exact count]
    exact exists_congr fun a => and_congr_right fun ha => tests_exact fits ha
  · simp [decideBlock,fits] at hit

theorem decideBlock_total (cap : Nat) (p : Input) :
    (decideBlock cap p).isSome = true ↔ (frame p).2.length ≤ cap := by
  by_cases h : (frame p).2.length ≤ cap <;> simp [decideBlock,h]

def eligible (cap : Nat) (q : Query) (g : CNF Nat) : Bool :=
  decideBlock cap ((q.1,(remainder q.2 g).distinctVars),g) == some false

theorem eligible_exact {cap : Nat} {q : Query} {g : CNF Nat} :
    eligible cap q g = true ↔ (frame ((q.1,(remainder q.2 g).distinctVars),g)).2.length ≤ cap ∧
      ∀ a : Assignment, q.1.Holds a → Satisfiable (locked q.1 (remainder q.2 g).distinctVars a,g) := by
  let p : Input := ((q.1,(remainder q.2 g).distinctVars),g)
  constructor
  · intro ready
    have found : decideBlock cap p = some false := beq_iff_eq.mp ready
    have total := (decideBlock_total cap p).mp (by simp [found])
    exact ⟨total,fun a ha => Classical.byContradiction fun no =>
      Bool.false_ne_true ((decideBlock_exact found).mpr ⟨a,ha,no⟩)⟩
  · rintro ⟨fits,lifts⟩
    have total := (decideBlock_total cap p).mpr fits
    cases answer : decideBlock cap p with
    | none => simp [answer] at total
    | some b =>
      cases b
      · exact beq_iff_eq.mpr answer
      · obtain ⟨a,ha,dead⟩ := (decideBlock_exact answer).mp rfl
        exact (dead (lifts a ha)).elim

theorem drop_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : eligible cap q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group⟩ := eligible_exact.mp hit |>.2 a ha
    obtain ⟨base,same⟩ := (locked_exact ..).mp hb
    refine ⟨b,base,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases inside : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c inside
    · have keep := mem_remainder.mpr ⟨hc,inside⟩
      have values : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,keep,l.2,hl⟩))
      exact values.trans ((CNF.eval_eq_true_iff ..).mp old _ keep)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

def offer (cap : Nat) (q : Query) (g : CNF Nat) : Option Query :=
  if eligible cap q g then some (dropGroup q g) else none

theorem offer_exact {cap : Nat} {q t : Query} {g : CNF Nat} (hit : offer cap q g = some t) :
    Satisfiable t ↔ Satisfiable q := by
  by_cases yes : eligible cap q g = true
  · have equal : dropGroup q g = t := by simpa [offer,yes] using hit
    exact equal ▸ drop_exact yes
  · simp [offer,yes] at hit

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank

