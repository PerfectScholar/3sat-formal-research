import ResidualAffineObservationRankPrivateGroupDirectionComponentsNative
import ResidualAffineObservationRankPrivateGroupJointWidth

/-! Eliminate a clause group by retaining every blocked exterior region.
Independent private parts are projected separately rather than combined. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable deny deny_exact)
open AffineRelativeBasis (holds_append select)
open PrivateGroupMass (locked locked_exact remainder mem_remainder)
open PrivateRank (Tests Denials WitnessesAll)
open Phases (Input)

set_option maxHeartbeats 2200000
set_option maxRecDepth 17500

/-- Collect one denial from each direction. The already collected suffixes
are shared by all choices for the next direction. -/
def joinDenials : Nat → Tests → Denials
  | 0, ts => if ts.isEmpty then [[]] else []
  | depth+1, ts => if ts.isEmpty then [[]] else
      let suffixes := joinDenials depth ts.tail
      (ts.headD []).flatMap fun D => suffixes.map (D ++ ·)

theorem join_exact {depth : Nat} {ts : Tests} (fits : ts.length ≤ depth) (a : Assignment) :
    (∃ D ∈ joinDenials depth ts, D.Holds a) ↔ WitnessesAll ts a := by
  induction depth generalizing ts with
  | zero =>
    have empty : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst ts
    simp [joinDenials,WitnessesAll,AffineSystem.Holds]
  | succ depth ih =>
    cases ts with
    | nil => simp [joinDenials,WitnessesAll,AffineSystem.Holds]
    | cons ds rest =>
      have fitsRest : rest.length ≤ depth := Nat.le_of_succ_le_succ fits
      simp only [joinDenials,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
        List.tail_cons,WitnessesAll,List.forall_mem_cons]
      constructor
      · rintro ⟨D,selected,holds⟩
        obtain ⟨d,hd,added⟩ := List.mem_flatMap.mp selected
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp added
        obtain ⟨on,tail⟩ := (holds_append ..).mp holds
        exact ⟨⟨d,hd,on⟩,(ih fitsRest).mp ⟨r,hr,tail⟩⟩
      · rintro ⟨⟨d,hd,one⟩,restOK⟩
        obtain ⟨r,hr,tail⟩ := (ih fitsRest).mpr restOK
        exact ⟨d ++ r,List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem hr⟩,(holds_append ..).mpr ⟨one,tail⟩⟩

theorem join_length {depth : Nat} {ts : Tests} (fits : ts.length ≤ depth) :
    (joinDenials depth ts).length = PrivateRank.choices ts := by
  induction depth generalizing ts with
  | zero =>
    have empty : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst ts
    rfl
  | succ d ih =>
    cases ts with
    | nil => rfl
    | cons ds rest =>
      simp [joinDenials,PrivateRank.choices,List.length_flatMap,ih (Nat.le_of_succ_le_succ fits)]

theorem joined_width {depth width : Nat} {ts : Tests} (fits : ts.length ≤ depth)
    (small : ∀ ds ∈ ts, ∀ D ∈ ds, D.length ≤ width) {D : Equations}
    (used : D ∈ joinDenials depth ts) : D.length ≤ width*ts.length := by
  induction depth generalizing ts D with
  | zero =>
    have empty : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst ts
    simp [joinDenials] at used
    simp [used]
  | succ depth ih =>
    cases ts with
    | nil =>
      simp [joinDenials] at used
      simp [used]
    | cons ds rest =>
      simp only [joinDenials,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,List.tail_cons] at used
      obtain ⟨row,hr,found⟩ := List.mem_flatMap.mp used
      obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp found
      have one := small ds List.mem_cons_self row hr
      have many := ih (Nat.le_of_succ_le_succ fits) (fun _ k => small _ (List.mem_cons_of_mem _ k)) ht
      simp only [List.length_append,List.length_cons,Nat.mul_succ]
      omega

def partDenials (cap : Nat) (p : Input) : Denials :=
  joinDenials (2^cap) (PrivateRank.tests cap (PrivateRank.frame p))

theorem partDenials_exact {cap : Nat} {p : Input} (fits : (PrivateRank.frame p).2.length ≤ cap)
    {a : Assignment} (base : p.1.1.Holds a) :
    (∃ D ∈ partDenials cap p, D.Holds a) ↔ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  have count := (PrivateRank.test_count_bound fits).trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) fits)
  exact (join_exact count a).trans (PrivateRank.tests_exact fits base)

theorem partDenials_bound {cap : Nat} {p : Input} (fits : (PrivateRank.frame p).2.length ≤ cap) :
    (partDenials cap p).length ≤ (max 1 p.2.length)^(2^(PrivateRank.frame p).2.length) := by
  obtain ⟨depth,size⟩ := PrivateRank.count_controls cap p fits
  have count := depth.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) fits)
  exact (join_length count).trans_le size

theorem partDenials_width {cap width : Nat} {p : Input} (fits : (PrivateRank.frame p).2.length ≤ cap)
    (small : ∀ c ∈ p.2, c.length ≤ width) {D : Equations} (used : D ∈ partDenials cap p) :
    D.length ≤ width*2^(PrivateRank.frame p).2.length := by
  have count := PrivateRank.test_count_bound fits
  have each : ∀ ds ∈ PrivateRank.tests cap (PrivateRank.frame p), ∀ d ∈ ds, d.length ≤ width := by
    intro ds seen d named
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp named)
    simpa only [deny,List.length_map] using small c hc
  exact (joined_width (count.trans (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) fits)) each used).trans
    (Nat.mul_le_mul_left _ count)

def partRegions (cap : Nat) (p : Input) : List Equations :=
  (partDenials cap p).map fun D => image (p.1.1 ++ D) p.1.2

private theorem fibre_agrees {F : Equations} {ns : List Nat} {g : CNF Nat} {a b : Assignment}
    (same : ∀ v ∈ ns, b v = a v) :
    Satisfiable (locked F ns b,g) ↔ Satisfiable (locked F ns a,g) := by
  unfold Satisfiable
  apply exists_congr
  intro w
  simp only [locked_exact]
  exact and_congr_left fun _ => and_congr_right fun _ =>
    forall₂_congr fun v hv => by rw [same v hv]

theorem partRegions_exact {cap : Nat} {p : Input} (fits : (PrivateRank.frame p).2.length ≤ cap)
    {a : Assignment} (base : p.1.1.Holds a) :
    (∃ O ∈ partRegions cap p, O.Holds a) ↔ ¬ Satisfiable (locked p.1.1 p.1.2 a,p.2) := by
  constructor
  · rintro ⟨O,member,held⟩
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp member
    obtain ⟨b,hb,views⟩ := (image_exact ..).mp held
    obtain ⟨fb,d⟩ := (holds_append ..).mp hb
    have blocked := (partDenials_exact fits fb).mp ⟨D,hd,d⟩
    exact fun lift => blocked ((fibre_agrees views).mpr lift)
  · intro blocked
    obtain ⟨D,hd,holds⟩ := (partDenials_exact fits base).mpr blocked
    exact ⟨_,List.mem_map_of_mem hd,(image_exact ..).mpr ⟨a,
      (holds_append ..).mpr ⟨base,holds⟩,fun _ _ => rfl⟩⟩

theorem partRegions_rank_bound {cap : Nat} {p : Input} {O : Equations}
    (seen : O ∈ partRegions cap p) (live : XORSAT.Satisfiable (O ++ image p.1.1 p.1.2)) :
    ∃ D ∈ partDenials cap p, (select (image p.1.1 p.1.2) O).length ≤ D.length := by
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp seen
  obtain ⟨R,len,repr⟩ := image_extension p.1.1 D p.1.2
  refine ⟨D,hd,?_⟩
  exact (AffineRelativeBasis.select_minimal _ _ R live (fun a ha =>
    ((repr a).trans (and_iff_right ha)).symm)).trans len

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate

