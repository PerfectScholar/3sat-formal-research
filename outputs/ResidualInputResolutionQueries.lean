import ResidualBoundedInputResolution
import ResidualAffineCertificateNative
import ResidualConsequenceClosureNative

/-! A direct reverse-unit-propagation query subsumes any number of original-premise resolution rounds. -/
namespace CanonicalResidual.BoundedInputResolution

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open AffineCertificate (assumptions)

def normalizeRows (f : CNF Nat) : CNF Nat := f.map List.dedup

theorem normalizeRows_eval (f : CNF Nat) (a : Nat → Bool) : (normalizeRows f).eval a = f.eval a := by
  have row (r : Clause Nat) : Clause.eval a r.dedup = r.eval a := by
    rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    simp only [List.mem_dedup]
  rw [Bool.eq_iff_iff,normalizeRows,CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [row]

private theorem opposite_twice (l : Literal Nat) : opposite (opposite l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

private theorem opposite_inj : Function.Injective opposite := fun l t h => by
  simpa only [opposite_twice] using congrArg opposite h

private theorem opposite_ne (l : Literal Nat) : opposite l ≠ l := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [opposite]

private def remains (ps : List (Literal Nat)) (l : Literal Nat) : Bool := !ps.contains (opposite l)

private theorem remains_iff {ps : List (Literal Nat)} {l : Literal Nat} :
    remains ps l = true ↔ opposite l ∉ ps := by simp [remains]

private theorem row_survives {g : CNF Nat} {r : Clause Nat} (used : r ∈ g) (ps : List (Literal Nat))
    (noTrue : ∀ l ∈ r, l ∉ ps) : r.filter (remains ps) ∈ g.restrictList ps := by
  induction ps generalizing g r with
  | nil =>
    have all : r.filter (remains []) = r := List.filter_eq_self.mpr (fun _ _ => rfl)
    simpa only [CNF.restrictList_nil,all] using used
  | cons l ps ih =>
    have noHit : (l.1,l.2) ∉ r := by
      simpa only [Prod.eta] using fun h => noTrue l h List.mem_cons_self
    have now : r.filter (· ≠ opposite l) ∈ g.restrict l.1 l.2 := CNF.mem_restrict.mpr ⟨r,used,noHit,rfl⟩
    have then_ := ih now (fun p hp seen => noTrue p (List.mem_filter.mp hp).1 (List.mem_cons_of_mem _ seen))
    rw [List.filter_filter] at then_
    have same (p : Literal Nat) : (remains ps p && decide (p ≠ opposite l)) = remains (l::ps) p := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,remains_iff,List.mem_cons,not_or]
      have link : p = opposite l ↔ opposite p = l :=
        ⟨fun h => by simp only [h,opposite_twice],fun h => opposite_inj (by rw [opposite_twice,h])⟩
      exact ⟨fun ⟨tail,head⟩ => ⟨fun h => head (link.mpr h),tail⟩,
        fun ⟨head,tail⟩ => ⟨tail,fun h => head (link.mp h)⟩⟩
    simpa only [same,CNF.restrictList_cons] using then_

private theorem paired_absent {g : CNF Nat} {l : Literal Nat} (taken : opposite l ∈ g.unitTrail) :
    l ∉ g.unitTrail := by
  intro also
  have same := List.inj_on_of_nodup_map (CNF.unitTrail_nodup_vars g) taken also
    (show (opposite l).1 = l.1 from rfl)
  exact opposite_ne l same

private theorem trail_nonempty {g : CNF Nat} (quiet : Probe.scan 0 g = false) {r : Clause Nat} (used : r ∈ g) :
    ¬ ∀ l ∈ r, opposite l ∈ g.unitTrail := by
  intro all
  have survives := row_survives used g.unitTrail (fun l hl => paired_absent (all l hl))
  rw [← CNF.unitPropagate_eq_restrictList] at survives
  have none : r.filter (remains g.unitTrail) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    obtain ⟨live,left⟩ := List.mem_filter.mp hl
    exact (remains_iff.mp left) (all l live)
  rw [none] at survives
  have contradiction_ := (Probe.emptyRow_iff _).mpr survives
  change Probe.emptyRow g.unitPropagate = false at quiet
  rw [quiet] at contradiction_
  contradiction

private theorem trail_forces {g : CNF Nat} (quiet : Probe.scan 0 g = false) {r : Clause Nat}
    (used : r ∈ g) (unique : r.Nodup) {p : Literal Nat} (on : p ∈ r)
    (others : ∀ l ∈ r, l ≠ p → opposite l ∈ g.unitTrail) : p ∈ g.unitTrail := by
  by_contra absent
  have notFalse : opposite p ∉ g.unitTrail := by
    intro yes
    refine trail_nonempty quiet used (fun l hl => ?_)
    by_cases eq : l = p
    · simpa only [eq] using yes
    · exact others l hl eq
  have survives := row_survives used g.unitTrail (fun l hl yes => by
    by_cases eq : l = p
    · exact absent (eq ▸ yes)
    · exact paired_absent (others l hl eq) yes)
  rw [← CNF.unitPropagate_eq_restrictList] at survives
  have listed : p ∈ r.filter (remains g.unitTrail) := List.mem_filter.mpr ⟨on,remains_iff.mpr notFalse⟩
  have one : (r.filter (remains g.unitTrail)).Perm [p] := by
    apply (List.perm_ext_iff_of_nodup (unique.filter _) (List.nodup_singleton _)).mpr
    intro l
    constructor
    · intro live
      obtain ⟨hl,keep⟩ := List.mem_filter.mp live
      exact List.mem_singleton.mpr (by
        by_contra different
        exact (remains_iff.mp keep) (others l hl different))
    · intro live
      obtain rfl := List.mem_singleton.mp live
      exact listed
  rw [List.perm_singleton.mp one] at survives
  exact (CNF.length_ne_one_of_mem_unitPropagate survives) rfl

private theorem learned_not_false {f g : CNF Nat} (inside : normalizeRows f ⊆ g)
    (quiet : Probe.scan 0 g = false) (k : Nat) {r : Clause Nat} (used : r ∈ learn f k) :
    ¬ ∀ l ∈ r, opposite l ∈ g.unitTrail := by
  induction k generalizing r with
  | zero =>
    intro all
    have visible : r.dedup ∈ g := inside (List.mem_map_of_mem used)
    exact trail_nonempty quiet visible (fun l hl => all l (List.mem_dedup.mp hl))
  | succ k ih =>
    intro all
    rcases List.mem_append.mp used with previous | fresh
    · exact ih previous all
    · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp fresh
      obtain ⟨q,hq,step⟩ := List.mem_flatMap.mp h
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp step
      have pLive : p.dedup ∈ g := inside (List.mem_map_of_mem hp)
      have pivot : b ∈ p.dedup := List.mem_dedup.mpr (List.mem_filter.mp hb).1
      have yes := trail_forces quiet pLive (List.nodup_dedup _) pivot (fun l hl ne => all l
        (List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_dedup.mp hl,bne_iff_ne.mpr ne⟩)))
      apply ih hq
      intro l hl
      by_cases eq : l = opposite b
      · simpa only [eq,opposite_twice] using yes
      · exact all l (List.mem_append_right _ (List.mem_filter.mpr ⟨hl,bne_iff_ne.mpr eq⟩))

private def checkNormalized (f : CNF Nat) (r : Clause Nat) : Bool := Probe.scan 0 (assumptions r ++ f)

def check (f : CNF Nat) (r : Clause Nat) : Bool := checkNormalized (normalizeRows f) r

theorem check_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (checked : check f r = true) (model : f.eval a = true) : r.eval a = true := by
  cases value : r.eval a with
  | true => rfl
  | false =>
    exact (Probe.scan_sound checked ⟨a,by
      rw [CNF.eval_append,AffineCertificate.assumptions_false value,normalizeRows_eval,model]
      rfl⟩).elim

theorem check_of_learned {f : CNF Nat} {k : Nat} {r target : Clause Nat}
    (derived : r ∈ learn f k) (sub : r ⊆ target) : check f target = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  let g : CNF Nat := assumptions target ++ normalizeRows f
  apply learned_not_false (g := g) (fun _ hr => List.mem_append_right _ hr) no k derived
  intro l hl
  have unit : [opposite l] ∈ g := List.mem_append_left _ (List.mem_map_of_mem (sub hl))
  exact trail_forces no unit (List.nodup_singleton _) List.mem_cons_self (by simp)

def checkedRows (f pool : CNF Nat) : CNF Nat :=
  let normal := normalizeRows f
  f ++ pool.filter (checkNormalized normal)

theorem checkedRows_eval (f pool : CNF Nat) (a : Nat → Bool) : (checkedRows f pool).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [checkedRows,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun yes => ⟨yes,(CNF.eval_eq_true_iff ..).mpr fun _ used => check_sound (List.mem_filter.mp used).2 yes⟩⟩

def query (f pool : CNF Nat) : Option Bool := ParityCatalog.attempt (checkedRows f pool)

theorem query_sound {f pool : CNF Nat} {b : Bool} (got : query f pool = some b) :
    b = true ↔ f.Satisfiable :=
  (ParityCatalog.attempt_sound got).trans (exists_congr fun a => by rw [checkedRows_eval])

theorem query_reject_of_covered {f pool core : CNF Nat} (offers : ParityCatalog.RowsInto core pool)
    (proofs : ∀ r ∈ core, ∃ k s, s ∈ learn f k ∧ s ⊆ r)
    (rejected : ParityCatalog.attempt core = some false) : query f pool = some false := by
  apply ParityCatalog.reject_mono _ rejected
  intro r hr
  obtain ⟨s,hs,perm⟩ := offers r hr
  obtain ⟨_,t,derived,sub⟩ := proofs r hr
  have yes := check_of_learned derived (fun _ hit => perm.mem_iff.mp (sub hit))
  exact ⟨s,List.mem_append_right _ (List.mem_filter.mpr ⟨hs,yes⟩),perm⟩

theorem query_reject_of_learn {f pool : CNF Nat} {k : Nat}
    (offers : ParityCatalog.RowsInto (learn f k) pool) (rejected : attempt k f = some false) :
    query f pool = some false := by
  exact query_reject_of_covered offers (fun r hr => ⟨k,r,hr,List.Subset.refl _⟩) rejected

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit

theorem normalizeRows_poly : ComputableInPolyTime normalizeRows C C :=
  map (AutarkyProfile.dedup_poly L)

private theorem checkNormalized_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => checkNormalized p.1 p.2)
    (encPair C R) encBool :=
  (Probe.scan_poly 0).comp (listAppend' (AffineCertificate.assumptions_poly.comp (snd C R)) (fst C R))

theorem check_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => check p.1 p.2)
    (encPair C R) encBool :=
  checkNormalized_poly.comp ((normalizeRows_poly.comp (fst C R)).prod (snd C R))

theorem query_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => query p.1 p.2)
    (encPair C C) (encOption encBool) := by
  have collected : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.2.filter (checkNormalized p.1)) (encPair C C) C :=
    filterWithInput (snd C C) (checkNormalized_poly.comp ((fst (encPair C C) R).fst'.prod (snd (encPair C C) R)))
  let source := fst C C
  exact ParityCatalog.attempt_poly.comp (listAppend' source
    (collected.comp ((normalizeRows_poly.comp source).prod (snd C C))))

section Automatic

open ConsequenceClosure (shortWords signedNames mem_shortWords signedNames_mem)

def wordPool (width : Nat) (f : CNF Nat) : CNF Nat := shortWords (signedNames f.distinctVars) width

private theorem learned_names {f : CNF Nat} {k : Nat} {r : Clause Nat} (used : r ∈ learn f k) :
    ∀ l ∈ r, l.1 ∈ f.distinctVars := by
  induction k generalizing r with
  | zero =>
    rintro ⟨v,b⟩ live
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,b,live⟩)
  | succ k ih =>
    rintro ⟨v,b⟩ live
    rcases List.mem_append.mp used with previous | fresh
    · exact ih previous _ live
    · obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp fresh
      obtain ⟨q,hq,step⟩ := List.mem_flatMap.mp h
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp step
      rcases List.mem_append.mp live with left | right
      · exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨p,hp,b,(List.mem_filter.mp left).1⟩)
      · exact ih hq _ (List.mem_filter.mp right).1

theorem pool_covers {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) (k : Nat) :
    learn f k ⊆ wordPool (3+k) f := by
  intro r hr
  apply mem_shortWords.mpr
  exact ⟨learn_width width k r hr,fun ⟨_,_⟩ hl => signedNames_mem.mpr (learned_names hr _ hl)⟩

theorem pool_length (f : CNF Nat) (w : Nat) :
    (wordPool w f).length ≤ (1+2*f.distinctVars.length)^w := by
  have count : (signedNames f.distinctVars).length = 2*f.distinctVars.length := by
    simp [signedNames,List.length_flatMap,Nat.mul_comm]
  induction w with
  | zero => simp [wordPool,shortWords]
  | succ w ih =>
    change (shortWords (signedNames f.distinctVars) (w+1)).length ≤ _
    rw [ConsequenceClosure.length_shortWords_succ,count,pow_succ,Nat.mul_add,Nat.mul_one]
    have bounded := Nat.mul_le_mul_left (2*f.distinctVars.length) ih
    have positive : 1 ≤ (1+2*f.distinctVars.length)^w := Nat.one_le_pow w _ (by omega)
    exact Nat.add_le_add positive (bounded.trans_eq (Nat.mul_comm _ _))

def autoQuery (w : Nat) (f : CNF Nat) : Option Bool := query f (wordPool w f)

theorem autoQuery_sound {w : Nat} {f : CNF Nat} {b : Bool} (got : autoQuery w f = some b) :
    b = true ↔ f.Satisfiable := query_sound got

theorem autoQuery_dominates {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {k : Nat}
    (rejected : attempt k f = some false) : autoQuery (3+k) f = some false :=
  query_reject_of_learn (fun r hr => ⟨r,pool_covers width k hr,List.Perm.refl r⟩) rejected

theorem autoQuery_poly (w : Nat) : ComputableInPolyTime (autoQuery w) C (encOption encBool) := by
  let N := encList encNat
  have one (b : Bool) : ComputableInPolyTime (fun p : List Nat × Nat => (p.2,b)) (encPair N encNat) L :=
    (snd N encNat).prod (const b)
  have signed : ComputableInPolyTime signedNames N R :=
    flatMapWithInput (f := fun (_ : List Nat) v => [(v,false),(v,true)]) id'
      (cons' (one false) (cons' (one true) (const [])))
  have pool : ComputableInPolyTime (wordPool w) C C :=
    (ConsequenceClosure.shortWords_poly L w).comp (signed.comp (CNF.computableInPolyTime_distinctVars encNat))
  exact query_poly.comp (id'.prod pool)

end Automatic

private def repeatedUnits : CNF Nat := [[(0,false),(0,false)],[(0,true),(0,true)]]

theorem repeated_literals_control : Probe.scan 0 repeatedUnits = false ∧
    [] ∈ learn repeatedUnits 1 ∧ check repeatedUnits [] = true := by
  have live : [] ∈ learn repeatedUnits 1 := by decide +kernel
  exact ⟨by decide +kernel,live,check_of_learned live (List.Subset.refl _)⟩

end CanonicalResidual.BoundedInputResolution
