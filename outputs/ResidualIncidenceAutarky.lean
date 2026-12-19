import ResidualSemanticSupportParityCatalogNative
import ResidualGuardedParityDelayedFactoredSyndrome

/-! Delete all rows incident to a class with a missing local falsifying word. -/
namespace CanonicalResidual.IncidenceAutarky

open Cslib.Logic.PL
open SemanticSupport.ParityCatalog (quota quota_eq fitsScope fingerprint fingerprint_exact)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome (words words_exact words_nodup words_length)

abbrev Names := List Nat

def hasName (r : Clause Nat) (v : Nat) : Bool := r.any fun l => l.1 == v

def same (f : CNF Nat) (v w : Nat) : Bool := f.all fun r => hasName r v == hasName r w

theorem same_exact (f : CNF Nat) (v w : Nat) :
    same f v w = true ↔ ∀ r ∈ f, hasName r v = hasName r w := by
  simp [same,List.all_eq_true]

def zone (f : CNF Nat) (v : Nat) : Names := f.distinctVars.filter (same f v)

def zones (f : CNF Nat) : List Names := (f.distinctVars.map (zone f)).dedup

def touch (ns : Names) (r : Clause Nat) : Bool := r.any fun l => ns.contains l.1

def inside (ns : Names) (r : Clause Nat) : Clause Nat := r.filter fun l => ns.contains l.1

def patterns (f : CNF Nat) (ns : Names) : List (List Bool) :=
  ((((f.filter (touch ns)).map (inside ns)).filter (fitsScope ns)).map (fingerprint ns)).dedup

def missing (f : CNF Nat) (ns : Names) : Bool :=
  decide ((patterns f ns).length < quota ns.length)

def selected (f : CNF Nat) : List Names := (zones f).filter (missing f)

def kept (hot : List Names) (r : Clause Nat) : Bool := !(hot.any fun ns => touch ns r)

def erase (f : CNF Nat) : CNF Nat := f.filter (kept (selected f))

def Covers (f : CNF Nat) (ns : Names) : Prop :=
  ∀ r ∈ f, touch ns r = true → ∀ v ∈ ns, hasName r v = true

theorem zone_nodup (f : CNF Nat) (v : Nat) : (zone f v).Nodup := (CNF.nodup_distinctVars f).filter _

private theorem mem_zone {f : CNF Nat} {v w : Nat} (inZone : w ∈ zone f v) :
    ∀ r ∈ f, hasName r v = hasName r w :=
  (same_exact f v w).mp (List.mem_filter.mp inZone).2

theorem zone_covers (f : CNF Nat) (v : Nat) : Covers f (zone f v) := by
  intro r hr touched w hw
  obtain ⟨l,hl,used⟩ := List.any_eq_true.mp touched
  have seen : hasName r l.1 = true := List.any_eq_true.mpr ⟨l,hl,by simp⟩
  exact (mem_zone hw r hr).symm ▸ (mem_zone (List.contains_iff_mem.mp used) r hr).trans seen

theorem zones_eq_of_common {f : CNF Nat} {ns ms : Names}
    (first : ns ∈ zones f) (second : ms ∈ zones f) {w : Nat} (one : w ∈ ns) (two : w ∈ ms) : ns = ms := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp first)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp second)
  have equal (r : Clause Nat) (hr : r ∈ f) : hasName r v = hasName r u :=
    (mem_zone one r hr).trans (mem_zone two r hr).symm
  unfold zone
  apply List.filter_congr
  intro n _
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  exact ⟨fun h r hr => (equal r hr).symm.trans (h r hr),fun h r hr => (equal r hr).trans (h r hr)⟩

theorem mem_patterns {f : CNF Nat} {ns : Names} {word : List Bool} :
    word ∈ patterns f ns ↔ ∃ r ∈ f, touch ns r = true ∧
      fitsScope ns (inside ns r) = true ∧ fingerprint ns (inside ns r) = word := by
  constructor
  · intro mem
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp mem)
    obtain ⟨h,fit⟩ := List.mem_filter.mp used
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp h
    obtain ⟨hr,touched⟩ := List.mem_filter.mp seen
    exact ⟨r,hr,touched,fit,rfl⟩
  · rintro ⟨r,hr,touched,fit,rfl⟩
    exact List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,touched⟩),fit⟩))

theorem patterns_le_touched (f : CNF Nat) (ns : Names) :
    (patterns f ns).length ≤ (f.filter (touch ns)).length := by
  let raw := f.filter (touch ns)
  let fitted := (raw.map (inside ns)).filter (fitsScope ns)
  change ((fitted.map (fingerprint ns)).dedup).length ≤ raw.length
  calc
    _ ≤ (fitted.map (fingerprint ns)).length := (List.dedup_sublist _).length_le
    _ = fitted.length := List.length_map _
    _ ≤ (raw.map (inside ns)).length := List.length_filter_le ..
    _ = raw.length := List.length_map _

theorem missing_if_fewer_rows (f : CNF Nat) (ns : Names) (small : f.length < 2^ns.length) :
    missing f ns = true := by
  rw [missing,decide_eq_true_eq,quota_eq]
  exact ((patterns_le_touched f ns).trans (List.length_filter_le ..)).trans_lt small

private theorem inside_has {ns : Names} {r : Clause Nat} {v : Nat} (hv : v ∈ ns)
    (has : hasName r v = true) : ∃ b, (v,b) ∈ inside ns r := by
  obtain ⟨⟨w,b⟩,used,same⟩ := List.any_eq_true.mp has
  have eq : w = v := beq_iff_eq.mp same
  subst w
  exact ⟨b,List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr hv⟩⟩

private theorem failed_inside {f : CNF Nat} {ns : Names} (cover : Covers f ns)
    {r : Clause Nat} (hr : r ∈ f) (hit : touch ns r = true) {a : Nat → Bool}
    (off : (inside ns r).eval a = false) : fitsScope ns (inside ns r) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun l hl => (List.mem_filter.mp hl).2),?_⟩
  apply List.all_eq_true.mpr
  intro v hv
  have no : (v,a v) ∉ inside ns r := by
    intro yes
    have on := (Clause.eval_eq_true_iff ..).mpr ⟨(v,a v),yes,rfl⟩
    exact Bool.false_ne_true (off.symm.trans on)
  obtain ⟨b,present⟩ := inside_has hv (cover r hr hit v hv)
  cases bit : a v <;> cases b <;> simp_all

theorem word_is_missing {f : CNF Nat} {ns : Names} (cover : Covers f ns) (a : Nat → Bool) :
    ns.map a ∉ patterns f ns ↔ ∀ r ∈ f, touch ns r = true → (inside ns r).eval a = true := by
  constructor
  · intro absent r hr hit
    cases eq : (inside ns r).eval a
    · have fit := failed_inside cover hr hit eq
      exact (absent (mem_patterns.mpr ⟨r,hr,hit,fit,((fingerprint_exact fit a).mp eq).symm⟩)).elim
    · rfl
  · intro ok member
    obtain ⟨r,hr,hit,fit,sameWord⟩ := mem_patterns.mp member
    exact Bool.false_ne_true (((fingerprint_exact fit a).mpr sameWord.symm).symm.trans (ok r hr hit))

private theorem patterns_words (f : CNF Nat) (ns : Names) : patterns f ns ⊆ words ns.length := by
  intro w present
  obtain ⟨r,_,_,_,rfl⟩ := mem_patterns.mp present
  exact (words_exact _ _).mpr (List.length_map _)

theorem missing_word (f : CNF Nat) (ns : Names) : missing f ns = true ↔
    ∃ w ∈ words ns.length, w ∉ patterns f ns := by
  rw [missing,decide_eq_true_eq,quota_eq]
  constructor
  · intro small
    by_contra none
    have complete : words ns.length ⊆ patterns f ns := fun w hw => by
      by_contra off
      exact none ⟨w,hw,off⟩
    have bound := (words_nodup ns.length).length_le_of_subset complete
    rw [words_length] at bound
    omega
  · rintro ⟨w,hw,notYet⟩
    have all : w::patterns f ns ⊆ words ns.length := fun p hp =>
      (List.mem_cons.mp hp).elim (fun eq => eq.symm ▸ hw) (fun hm => patterns_words f ns hm)
    have nd := List.nodup_cons.mpr ⟨notYet,List.nodup_dedup _⟩
    have bound := nd.length_le_of_subset all
    rw [words_length,List.length_cons] at bound
    omega

private theorem list_assignment {ns : Names} {w : List Bool} (nd : ns.Nodup) (len : w.length = ns.length) :
    ∃ a : Nat → Bool, ns.map a = w := by
  let a (v : Nat) := (w[ns.idxOf v]?).getD false
  refine ⟨a,List.ext_getElem (by simp [len]) (fun i hi hv => ?_)⟩
  have iNS : i < ns.length := by simpa using hi
  simp only [List.getElem_map,a,nd.idxOf_getElem i iNS,List.getElem?_eq_getElem hv,Option.getD_some]

theorem missing_exact {f : CNF Nat} {ns : Names} (nd : ns.Nodup) (cover : Covers f ns) :
    missing f ns = true ↔ ∃ a : Nat → Bool, ∀ r ∈ f, touch ns r = true → (inside ns r).eval a = true := by
  constructor
  · intro yes
    obtain ⟨w,hw,absent⟩ := (missing_word f ns).mp yes
    obtain ⟨a,repr⟩ := list_assignment nd ((words_exact _ _).mp hw)
    exact ⟨a,(word_is_missing cover a).mp (by rwa [repr])⟩
  · rintro ⟨a,pass⟩
    exact (missing_word f ns).mpr ⟨ns.map a,(words_exact _ _).mpr (List.length_map _),
      (word_is_missing cover a).mpr pass⟩

def outside (ns : Names) (r : Clause Nat) : Clause Nat := r.filter fun l => !ns.contains l.1

def active (f : CNF Nat) (ns : Names) (a : Nat → Bool) : CNF Nat :=
  f.filter fun r => !(outside ns r).eval a

def cofactor (f : CNF Nat) (ns : Names) (a : Nat → Bool) : Bool := missing (active f ns a) ns

theorem cofactor_exact {f : CNF Nat} {ns : Names} (nd : ns.Nodup) (cover : Covers f ns) (a : Nat → Bool) :
    cofactor f ns a = true ↔
      ∃ b : Nat → Bool, (∀ v ∉ ns, b v = a v) ∧ ∀ r ∈ f, touch ns r = true → r.eval b = true := by
  classical
  have next : Covers (active f ns a) ns := fun r hr => cover r (List.mem_filter.mp hr).1
  rw [cofactor,missing_exact nd next]
  constructor
  · rintro ⟨internal,passes⟩
    let b (v : Nat) := if v ∈ ns then internal v else a v
    refine ⟨b,fun v hv => by simp [b,hv],fun r hr used => ?_⟩
    cases outsideOK : (outside ns r).eval a
    · have witness := passes r (List.mem_filter.mpr ⟨hr,by simp [outsideOK]⟩) used
      obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp witness
      obtain ⟨original,hit⟩ := List.mem_filter.mp hl
      have inScope := List.contains_iff_mem.mp hit
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,original,by simpa [b,inScope] using value⟩
    · obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp outsideOK
      obtain ⟨original,off⟩ := List.mem_filter.mp hl
      have notIn : l.1 ∉ ns := by simpa using off
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,original,by simpa [b,notIn] using value⟩
  · rintro ⟨b,fixed,passes⟩
    refine ⟨b,fun r hr used => ?_⟩
    obtain ⟨original,off⟩ := List.mem_filter.mp hr
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp (passes r original used)
    have inScope : l.1 ∈ ns := by
      by_contra no
      have outsideLit : l ∈ outside ns r := List.mem_filter.mpr ⟨hl,by simpa using no⟩
      have possible := (Clause.eval_eq_true_iff a (outside ns r)).mpr ⟨l,outsideLit,(fixed l.1 no).symm.trans value⟩
      simp [possible] at off
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,List.contains_iff_mem.mpr inScope⟩,value⟩

theorem selected_witness {f : CNF Nat} {ns : Names} (used : ns ∈ selected f) :
    ∃ a : Nat → Bool, ∀ r ∈ f, touch ns r = true → (inside ns r).eval a = true := by
  obtain ⟨p,inZones⟩ := List.mem_filter.mp used
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp p)
  exact (missing_exact (zone_nodup f v) (zone_covers f v)).mp inZones

theorem erase_exact (f : CNF Nat) (a : Nat → Bool) : (erase f).eval a = true ↔
    ∃ b : Nat → Bool, (∀ v, (∀ ns ∈ selected f, v ∉ ns) → b v = a v) ∧ f.eval b = true := by
  classical
  let value (ns : Names) := if h : ns ∈ selected f then Classical.choose (selected_witness h) else a
  have satisfies (ns : Names) (h : ns ∈ selected f) :
      ∀ r ∈ f, touch ns r = true → (inside ns r).eval (value ns) = true := by
    simp only [value,dite_eq_left h]
    exact Classical.choose_spec (selected_witness h)
  let b (v : Nat) := if h : ∃ ns ∈ selected f, v ∈ ns then value (Classical.choose h) v else a v
  have outside (v : Nat) (free : ∀ ns ∈ selected f, v ∉ ns) : b v = a v := by
    have no : ¬ ∃ ns ∈ selected f, v ∈ ns := fun ⟨ns,used,atNS⟩ => free ns used atNS
    simp only [b,dite_eq_right no]
  have owned (ns : Names) (used : ns ∈ selected f) {v : Nat} (inNS : v ∈ ns) : b v = value ns v := by
    have existsNS : ∃ ms ∈ selected f, v ∈ ms := ⟨ns,used,inNS⟩
    obtain ⟨inSelected,inChosen⟩ := Classical.choose_spec existsNS
    have eq := zones_eq_of_common (List.mem_filter.mp inSelected).1 (List.mem_filter.mp used).1 inChosen inNS
    simp only [b,dite_eq_left existsNS,eq]
  have freeRow {r : Clause Nat} (live : kept (selected f) r = true) {l : Literal Nat} (used : l ∈ r) :
      ∀ ns ∈ selected f, l.1 ∉ ns := by
    intro ns h mem
    have touched : touch ns r = true := List.any_eq_true.mpr ⟨l,used,List.contains_iff_mem.mpr mem⟩
    have bad : (selected f).any (fun ns => touch ns r) = true := List.any_eq_true.mpr ⟨ns,h,touched⟩
    simp [kept,bad] at live
  constructor
  · intro keepModel
    refine ⟨b,outside,(CNF.eval_eq_true_iff ..).mpr (fun r hr => ?_)⟩
    cases hit : (selected f).any (fun ns => touch ns r)
    · have live : kept (selected f) r = true := by simp [kept,hit]
      have sat := (CNF.eval_eq_true_iff ..).mp keepModel r (List.mem_filter.mpr ⟨hr,live⟩)
      obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp sat
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(outside l.1 (freeRow live used)).trans yes⟩
    · obtain ⟨ns,used,touching⟩ := List.any_eq_true.mp hit
      obtain ⟨l,internal,yes⟩ := (Clause.eval_eq_true_iff ..).mp (satisfies ns used r hr touching)
      obtain ⟨original,inNS⟩ := List.mem_filter.mp internal
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,original,(owned ns used (List.contains_iff_mem.mp inNS)).trans yes⟩
  · rintro ⟨c,agrees,model⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨original,live⟩ := List.mem_filter.mp hr
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r original)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(agrees l.1 (freeRow live used)).symm.trans yes⟩

theorem erase_sat (f : CNF Nat) : (erase f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (erase_exact f a).mp yes
    exact ⟨b,model⟩
  · rintro ⟨a,yes⟩
    exact ⟨a,(erase_exact f a).mpr ⟨a,fun _ _ => rfl,yes⟩⟩

theorem erase_sublist (f : CNF Nat) : (erase f).Sublist f := List.filter_sublist

def prepare (f : CNF Nat) : CNF Nat := erase^[f.length+1] f

private theorem iterate_stable {f : CNF Nat} (same : erase f = f) (n : Nat) : erase^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,same]

private theorem stable_after (n : Nat) (f : CNF Nat) (enough : f.length < n) :
    erase (erase^[n] f) = erase^[n] f := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    by_cases same : erase f = f
    · rw [iterate_stable same, same]
    · have shorter : (erase f).length < f.length := lt_of_le_of_ne (erase_sublist f).length_le
        (fun eq => same ((erase_sublist f).eq_of_length eq))
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem prepare_stable (f : CNF Nat) : erase (prepare f) = prepare f :=
  stable_after _ _ (Nat.lt_succ_self _)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  have exactAt (n : Nat) : (erase^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',erase_sat,ih]
  exact exactAt _

end CanonicalResidual.IncidenceAutarky
