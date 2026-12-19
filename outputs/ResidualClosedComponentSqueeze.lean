import ResidualSignedIncidenceProjectionNative
import ResidualOneTerminalBatch
import ResidualSemanticSupportForcedFloodDetachNative
import ResidualClosedComponentWords

/-! Test closed small components once, including when no forced port is known. -/
namespace CanonicalResidual.ClosedComponentSqueeze

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows mem_local mem_outside)
open TwoTerminal.SignedIncidence.Components
  (discover discover_mem discover_nodup discover_count catalogue_closed discover_poly atSeed seed_hit seed_catalogued)
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel)
open SemanticSupport.ForcedFlood.Detach (squeeze squeeze_sat squeeze_origin squeeze_poly)

set_option maxHeartbeats 1500000

def allNames (f : CNF Nat) : Trim.Query := (f,f.distinctVars)

def components (f : CNF Nat) : List Names := discover (allNames f)

def small (cap : Nat) (f : CNF Nat) : List Names :=
  (components f).filter (fun b => decide (b.length ≤ cap))

def rejects (cap : Nat) (p : CNF Nat × List Names) : Bool :=
  p.2.any (fun b => !localAccepts cap (localRows p.1 b,b))

def trimWith (cap : Nat) (p : CNF Nat × List Names) : CNF Nat :=
  if rejects cap p then [[]] else outsideRows p.1 p.2.flatten

def trim (cap : Nat) (f : CNF Nat) : CNF Nat := trimWith cap (f,small cap f)

def normalize (cap : Nat) (f : CNF Nat) : CNF Nat :=
  trim cap (squeeze cap (trim cap f))

private theorem active_all (f : CNF Nat) : Blocks.active (allNames f) = f.distinctVars := by
  apply List.filter_eq_self.mpr
  intro v hit
  exact List.contains_iff_mem.mpr hit

theorem components_closed {f : CNF Nat} {b : Names} (seen : b ∈ components f)
    {r : Clause Nat} (hr : r ∈ localRows f b) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ b := by
  have catalog := discover_mem.mp seen
  have active : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩)
  exact catalogue_closed catalog r hr l hl active

theorem components_count (f : CNF Nat) :
    (components f).Nodup ∧ (components f).length ≤ f.numVars := by
  refine ⟨discover_nodup _,?_⟩
  simpa only [components,active_all,CNF.length_distinctVars] using discover_count (allNames f)

theorem small_exact {cap : Nat} {f : CNF Nat} {b : Names} :
    b ∈ small cap f ↔ b ∈ components f ∧ b.length ≤ cap := by
  simp [small]

theorem small_once (cap : Nat) (f : CNF Nat) :
    (small cap f).Nodup ∧ (small cap f).length ≤ f.numVars :=
  ⟨(components_count f).1.filter _,(List.length_filter_le ..).trans (components_count f).2⟩

private theorem part_names {f : CNF Nat} {b : Names} (part : b ∈ components f) :
    (localRows f b).vars ⊆ b := by
  intro v hit
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp hit
  exact components_closed part hr hl

theorem word_test_budget (cap : Nat) (f : CNF Nat) :
    ((small cap f).map (fun b => (assignments cap b).length)).sum ≤ f.numVars * 2^cap := by
  have total (bs : List Names) (sub : bs ⊆ small cap f) :
      (bs.map (fun b => (assignments cap b).length)).sum ≤ bs.length * 2^cap := by
    induction bs with
    | nil => simp
    | cons b tail ih =>
      have fits := (small_exact.mp (sub List.mem_cons_self)).2
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [assignments_count fits,Nat.add_comm (tail.length * 2^cap)]
      exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) fits)
        (ih (fun _ used => sub (List.mem_cons_of_mem _ used)))
  exact (total _ (fun _ h => h)).trans (Nat.mul_le_mul_right _ (small_once cap f).2)

theorem component_free {f : CNF Nat} {b : Names} (part : b ∈ components f)
    (sat : (localRows f b).Satisfiable) : OneTerminalBatch.Free f b := by
  classical
  intro a
  obtain ⟨w,m⟩ := sat
  let t (v : Nat) := if v ∈ b then w v else a v
  refine ⟨t,fun _ away => by simp [t,away],?_⟩
  apply (CNF.eval_congr (τ := w) (fun v seen => ?_)).trans m
  obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp seen
  have belongs : v ∈ b := components_closed part hr used
  simp [t,belongs]

private theorem bad_global {cap : Nat} {f : CNF Nat}
    (bad : rejects cap (f,small cap f) = true) : ¬ f.Satisfiable := by
  obtain ⟨b,used,refuted⟩ := List.any_eq_true.mp bad
  rintro ⟨a,model⟩
  have sat : (localRows f b).Satisfiable :=
    ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1)⟩
  obtain ⟨part,fits⟩ := small_exact.mp used
  have good := local_model_complete (p := (localRows f b,b)) fits (part_names part) sat
  change (!localAccepts cap (localRows f b,b)) = true at refuted
  rw [good] at refuted
  contradiction

theorem trim_exact (cap : Nat) (f : CNF Nat) (a : Nat → Bool) : (trim cap f).eval a = true ↔
    ∃ b : Nat → Bool,(∀ v ∉ (small cap f).flatten,b v = a v) ∧ f.eval b = true := by
  cases test : rejects cap (f,small cap f) with
  | false =>
    have safe (area : Names) (used : area ∈ small cap f) : OneTerminalBatch.Free f area := by
      have pass : localAccepts cap (localRows f area,area) = true := by
        by_contra failure
        have no := Bool.eq_false_iff.mpr failure
        have bad : (!localAccepts cap (localRows f area,area)) = true := by simp [no]
        have hit : rejects cap (f,small cap f) = true := List.any_eq_true.mpr ⟨area,used,bad⟩
        rw [test] at hit
        contradiction
      exact component_free (small_exact.mp used).1 (local_model_sound pass)
    simpa only [trim,trimWith,test,Bool.false_eq_true,ite_false] using OneTerminalBatch.batch_exact safe a
  | true =>
    have no := bad_global test
    rw [trim,trimWith,ite_eq_left test]
    simp only [CNF.eval_cons,Clause.eval_nil,Bool.false_and,Bool.false_eq_true,false_iff]
    exact fun ⟨b,_,model⟩ => no ⟨b,model⟩

theorem trim_sat (cap : Nat) (f : CNF Nat) : (trim cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (trim_exact cap f a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(trim_exact cap f a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem trim_origin {cap : Nat} {f : CNF Nat} {r : Clause Nat} (used : r ∈ trim cap f) (nonempty : r ≠ []) :
    r ∈ f ∧ ∀ l ∈ r, l.1 ∉ (small cap f).flatten := by
  cases test : rejects cap (f,small cap f) with
  | false => exact mem_outside.mp (by simpa only [trim,trimWith,test,ite_false,Bool.false_eq_true] using used)
  | true => exact False.elim (nonempty (List.mem_singleton.mp (by simpa only [trim,trimWith,ite_eq_left test] using used)))

theorem trim_removes {cap : Nat} {f : CNF Nat} {b : Names} (part : b ∈ components f)
    (smallEnough : b.length ≤ cap) {v : Nat} (inside : v ∈ b) : v ∉ (trim cap f).vars := by
  intro remains
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp remains
  have notEmpty := List.ne_nil_of_mem hl
  exact (trim_origin hr notEmpty).2 (v,bit) hl
    (List.mem_flatten.mpr ⟨b,small_exact.mpr ⟨part,smallEnough⟩,inside⟩)

theorem component_within {f : CNF Nat} {area : Names} {v : Nat}
    (active : v ∈ f.distinctVars) (inside : v ∈ area)
    (closed : ∀ r ∈ localRows f area,∀ l ∈ r,l.1 ∈ area) :
    ∃ b ∈ components f,v ∈ b ∧ b ⊆ area ∧ b.Nodup := by
  let q := allNames f
  have use : v ∈ Blocks.active q := by rwa [active_all]
  have reaches (k : Nat) : Blocks.reach k q v ⊆ area := by
    induction k with
    | zero => intro x hx; exact (List.mem_singleton.mp hx).symm ▸ inside
    | succ k ih =>
      intro x hx
      rw [Blocks.reach_succ] at hx
      rcases (Blocks.mem_grow.mp hx).2 with old | near
      · exact ih old
      · obtain ⟨r,hr,bit,hit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp near)
        obtain ⟨fromF,w,atW,previous⟩ := mem_local.mp hr
        exact closed r (mem_local.mpr ⟨fromF,w,atW,ih previous⟩) (x,bit) hit
  let b := atSeed q v
  exact ⟨b,discover_mem.mpr (seed_catalogued use),seed_hit use,
    fun x hx => reaches (fuel q) (Blocks.offer_mem use |>.mp hx),
    (Blocks.block_unique (seed_catalogued use))⟩

theorem trim_removes_closed {cap : Nat} {f : CNF Nat} {area : Names} (bounded : area.length ≤ cap)
    (closed : ∀ r ∈ localRows f area,∀ l ∈ r,l.1 ∈ area) :
    ∀ v ∈ area,v ∉ (trim cap f).vars := by
  intro v inArea atEnd
  obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp atEnd
  have mem : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,(trim_origin hr (List.ne_nil_of_mem hl)).1,bit,hl⟩)
  obtain ⟨b,chosen,atB,contained,unique⟩ := component_within mem inArea closed
  exact trim_removes chosen ((unique.length_le_of_subset contained).trans bounded) atB atEnd

theorem normalize_sat (cap : Nat) (f : CNF Nat) : (normalize cap f).Satisfiable ↔ f.Satisfiable :=
  (trim_sat _ _).trans ((squeeze_sat _ _).trans (trim_sat _ _))

theorem normalize_origin {cap : Nat} {f : CNF Nat} {r : Clause Nat} (used : r ∈ normalize cap f)
    (nonempty : r ≠ []) : ∃ q ∈ f,r.Sublist q := by
  obtain ⟨q,hq,sub⟩ := squeeze_origin (trim_origin used nonempty).1 nonempty
  have hasName : q ≠ [] := fun eq => nonempty (by simpa [eq] using sub)
  exact ⟨q,(trim_origin hq hasName).1,sub⟩

private abbrev C := encCNF
private abbrev N := encNat
private abbrev K := encList N
private abbrev Z := encList K
private abbrev R := encPair C Z
private abbrev B := encBool

theorem components_poly : ComputableInPolyTime components C Z :=
  discover_poly.comp (id'.prod (CNF.computableInPolyTime_distinctVars N))

theorem small_poly (cap : Nat) : ComputableInPolyTime (small cap) C Z :=
  (filter (unary_le' (length_list N) (const cap))).comp components_poly

theorem rejects_poly (cap : Nat) : ComputableInPolyTime (rejects cap) R B := by
  let frame := fst R K
  let part := snd R K
  have localQuery := (TwoTerminal.localRows_poly.comp (frame.fst'.prod part)).prod part
  have test := bool_not.comp ((localAccepts_poly cap).comp localQuery)
  exact anyWithInput (snd C Z) test

theorem trim_poly (cap : Nat) : ComputableInPolyTime (trim cap) C C := by
  have remainder := TwoTerminal.outsideRows_poly.comp ((fst C Z).prod ((flatten N).comp (snd C Z)))
  exact ((rejects_poly cap).ite (const [[]]) remainder).comp (id'.prod (small_poly cap))

attribute [local irreducible] trim squeeze in
theorem normalize_poly (cap : Nat) : ComputableInPolyTime (normalize cap) C C :=
  ((trim_poly cap).comp ((squeeze_poly cap).comp (trim_poly cap))).of_enc_eq
    (fun f => by rw [normalize]; rfl)

end CanonicalResidual.ClosedComponentSqueeze
