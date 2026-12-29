import Init

/-!
Lossless transfer of public test records. Labels and octets are opaque.
The input is an ordered list of source rows and an observed list of groups
of fragments. The checker never sorts, fills gaps or deduplicates its input.
-/

namespace MlDsa.Transfer

abbrev Octet := Fin 256

/-- Little-endian literals keep long certificates small. Width counts every
byte, including zeroes at the end of the original file. -/
structure Blob where
  width : Nat
  word : Nat
  bound : word < 256 ^ width

def unpack : Nat → Nat → List Octet
  | 0, _ => []
  | n + 1, w => ⟨w % 256, Nat.mod_lt _ (by decide)⟩ :: unpack n (w / 256)

def pack : List Octet → Nat
  | [] => 0
  | x :: xs => x.val + 256 * pack xs

def Blob.bytes (b : Blob) : List Octet := unpack b.width b.word

@[simp] theorem unpack_length (n w : Nat) : (unpack n w).length = n := by
  induction n generalizing w <;> simp [unpack, *]

@[simp] theorem Blob.bytes_length (b : Blob) : b.bytes.length = b.width := unpack_length ..

theorem pack_unpack {n w : Nat} (h : w < 256 ^ n) : pack (unpack n w) = w := by
  induction n generalizing w with
  | zero =>
    have : w = 0 := by simpa using h
    simp [pack, unpack, this]
  | succ n ih =>
    have hdiv : w / 256 < 256 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by simpa only [Nat.pow_succ] using h)
    rw [unpack, pack, ih hdiv]
    exact Nat.mod_add_div w 256

theorem unpack_pack (xs : List Octet) : unpack xs.length (pack xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, pack, unpack, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt x.isLt, Nat.zero_add, ih]
    congr 1
    exact Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt])

theorem pack_append (xs ys : List Octet) :
    pack (xs ++ ys) = pack xs + 256 ^ xs.length * pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [List.cons_append, pack, pack, List.length_cons, ih, Nat.left_distrib,
      Nat.pow_succ', Nat.mul_assoc, Nat.add_assoc]

structure Label where
  level : Nat
  testId : Nat
  deriving DecidableEq

structure Row where
  label : Label
  data : Blob

structure Part where
  label : Label
  offset : Nat
  data : Blob

structure Batch where
  source : List Row
  stream : List (List Part)

def Row.view (r : Row) : Label × List Octet := (r.label, r.data.bytes)

def labelOf : List Part → Label
  | [] => ⟨0, 0⟩
  | p :: _ => p.label

def payload (ps : List Part) : List Octet := ps.flatMap (·.data.bytes)

def restore (ps : List Part) : Label × List Octet := (labelOf ps, payload ps)

/-- A layout specification quantified over *every* split of the observed
group. Even a fragment carrying the right bytes must have the right address. -/
def Located (label : Label) (start : Nat) (ps : List Part) : Prop :=
  ∀ left p right, ps = left ++ p :: right →
    p.label = label ∧ p.offset = start + (payload left).length ∧ p.data.width ≠ 0

/-- Each source row is recovered with its original label, contents and position.
Labels are unique and each observed group has an unambiguous layout. -/
def Lossless (t : Batch) : Prop :=
  t.stream.map restore = t.source.map Row.view ∧
  t.source ≠ [] ∧ (t.source.map Row.label).Nodup ∧
  ∀ ps ∈ t.stream, ps ≠ [] ∧ Located (labelOf ps) 0 ps

def total : List Part → Nat
  | [] => 0
  | p :: ps => p.data.width + total ps

def combined : List Part → Nat
  | [] => 0
  | p :: ps => p.data.word + 256 ^ p.data.width * combined ps

theorem total_eq (ps : List Part) : total ps = (payload ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [total, ih, payload]

theorem combined_eq (ps : List Part) : combined ps = pack (payload ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : pack p.data.bytes = p.data.word := pack_unpack p.data.bound
    simp [combined, payload, pack_append, h, ih]

theorem contents_iff (ps : List Part) (b : Blob) :
    total ps = b.width ∧ combined ps = b.word ↔ payload ps = b.bytes := by
  rw [total_eq, combined_eq]
  constructor
  · rintro ⟨hlen, hword⟩
    exact (unpack_pack (payload ps)).symm.trans (by rw [hlen, hword]; rfl)
  · intro h
    rw [h]
    exact ⟨b.bytes_length, pack_unpack b.bound⟩

/-- A separate byte-only comparison deliberately ignores labels and offsets. -/
def sameBytes : List Row → List (List Part) → Bool
  | [], [] => true
  | r :: rs, ps :: rest =>
    decide (total ps = r.data.width ∧ combined ps = r.data.word) && sameBytes rs rest
  | _, _ => false

theorem sameBytes_iff (rs : List Row) (stream : List (List Part)) :
    sameBytes rs stream = true ↔ stream.map payload = rs.map (·.data.bytes) := by
  induction rs generalizing stream with
  | nil => cases stream <;> simp [sameBytes]
  | cons r rs ih => cases stream <;> simp [sameBytes, ih, contents_iff]

structure Counts where
  rows : Nat
  groups : Nat
  fragments : Nat
  sourceBytes : Nat
  observedBytes : Nat
  bytesMatch : Bool
  deriving DecidableEq

def counts (t : Batch) : Counts :=
  ⟨t.source.length, t.stream.length, (t.stream.map List.length).sum,
    (t.source.map (·.data.width)).sum, (t.stream.map total).sum,
    sameBytes t.source t.stream⟩

theorem bytes_differ {t : Batch} (h : (counts t).bytesMatch = false) :
    t.stream.map payload ≠ t.source.map (·.data.bytes) := by
  intro eq
  have hn := (sameBytes_iff _ _).mpr eq
  change sameBytes t.source t.stream = false at h
  rw [h] at hn
  contradiction

theorem located_cons (label : Label) (start : Nat) (p : Part) (ps : List Part) :
    Located label start (p :: ps) ↔
      p.label = label ∧ p.offset = start ∧ p.data.width ≠ 0 ∧
      Located label (start + p.data.width) ps := by
  constructor
  · intro h
    have hp := h [] p ps rfl
    refine ⟨hp.1, by simpa [payload] using hp.2.1, hp.2.2, ?_⟩
    intro left q right eq
    simpa [payload, Nat.add_assoc] using h (p :: left) q right (by simp [eq])
  · rintro ⟨hl, ho, hw, h⟩ left q right eq
    cases left with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      simpa [payload] using And.intro hl (And.intro ho hw)
    | cons x left =>
      obtain ⟨rfl, hx⟩ := List.cons.inj eq
      simpa [payload, Nat.add_assoc] using h left q right hx

/-- Row and fragment numbers are zero-based. The first discrepancy wins. -/
inductive Fault where
  | emptyBatch
  | duplicateLabel
  | missingRow (row : Nat)
  | extraRow (row : Nat)
  | emptyRow (row : Nat)
  | wrongLabel (row part : Nat)
  | badOffset (row part expected actual : Nat)
  | emptyPart (row part : Nat)
  | byteCount (row expected actual : Nat)
  | content (row : Nat)
  deriving DecidableEq

def inspectParts (row : Nat) (label : Label) : Nat → Nat → List Part → Option Fault
  | _, _, [] => none
  | j, start, p :: ps =>
    if p.label ≠ label then some (.wrongLabel row j)
    else if p.offset ≠ start then some (.badOffset row j start p.offset)
    else if p.data.width = 0 then some (.emptyPart row j)
    else inspectParts row label (j + 1) (start + p.data.width) ps

def first : Option Fault → Option Fault → Option Fault
  | some f, _ => some f
  | none, y => y

def inspectRow (i : Nat) (r : Row) (ps : List Part) : Option Fault :=
  if ps.isEmpty then some (.emptyRow i)
  else first (inspectParts i r.label 0 0 ps)
    (if total ps ≠ r.data.width then some (.byteCount i r.data.width (total ps))
     else if combined ps ≠ r.data.word then some (.content i) else none)

def inspectRows : Nat → List Row → List (List Part) → Option Fault
  | _, [], [] => none
  | i, [], _ :: _ => some (.extraRow i)
  | i, _ :: _, [] => some (.missingRow i)
  | i, r :: rs, ps :: rest => first (inspectRow i r ps) (inspectRows (i + 1) rs rest)

def inspect (t : Batch) : Option Fault :=
  if t.source.isEmpty then some .emptyBatch
  else if (t.source.map Row.label).Nodup then inspectRows 0 t.source t.stream
  else some .duplicateLabel

@[simp] theorem first_none (x y : Option Fault) :
    first x y = none ↔ x = none ∧ y = none := by
  cases x <;> simp [first]

private theorem if_fault (p : Prop) [Decidable p] (f : Fault) (x : Option Fault) :
    (if p then some f else x) = none ↔ ¬p ∧ x = none := by
  by_cases h : p <;> simp [h]

private theorem else_fault (p : Prop) [Decidable p] (f : Fault) (x : Option Fault) :
    (if p then x else some f) = none ↔ p ∧ x = none := by
  by_cases h : p <;> simp [h]

theorem inspectParts_iff (row j start : Nat) (label : Label) (ps : List Part) :
    inspectParts row label j start ps = none ↔ Located label start ps := by
  induction ps generalizing j start with
  | nil => simp [inspectParts, Located]
  | cons p ps ih => simp [inspectParts, located_cons, ih, if_fault, else_fault]

theorem inspectRow_iff (i : Nat) (r : Row) (ps : List Part) :
    inspectRow i r ps = none ↔
      restore ps = r.view ∧ ps ≠ [] ∧ Located (labelOf ps) 0 ps := by
  have step : inspectRow i r ps = none ↔
      ps ≠ [] ∧ Located r.label 0 ps ∧ payload ps = r.data.bytes := by
    simp [inspectRow, inspectParts_iff, ← contents_iff, if_fault, else_fault]
  rw [step]
  constructor
  · rintro ⟨hne, hloc, hdata⟩
    have hl : labelOf ps = r.label := by
      cases ps with
      | nil => exact (hne rfl).elim
      | cons p ps => exact (hloc [] p ps rfl).1
    exact ⟨Prod.ext hl hdata, hne, hl.symm ▸ hloc⟩
  · rintro ⟨h, hne, hloc⟩
    have hl : labelOf ps = r.label := congrArg Prod.fst h
    exact ⟨hne, hl ▸ hloc, congrArg Prod.snd h⟩

theorem inspectRows_iff (i : Nat) (rs : List Row) (stream : List (List Part)) :
    inspectRows i rs stream = none ↔
      stream.map restore = rs.map Row.view ∧
      ∀ ps ∈ stream, ps ≠ [] ∧ Located (labelOf ps) 0 ps := by
  induction rs generalizing i stream with
  | nil => cases stream <;> simp [inspectRows]
  | cons r rs ih =>
    cases stream <;> simp [inspectRows, inspectRow_iff, ih, and_assoc, and_left_comm, and_comm]

theorem inspect_iff (t : Batch) : inspect t = none ↔ Lossless t := by
  simp [inspect, inspectRows_iff, Lossless, if_fault, else_fault, and_left_comm]

theorem sound {t : Batch} (checked : inspect t = none) : Lossless t :=
  (inspect_iff t).mp checked

theorem refused {t : Batch} {f : Fault} (fault : inspect t = some f) : ¬Lossless t := by
  intro h
  have := (inspect_iff t).mpr h
  rw [fault] at this
  contradiction

/-- Locate an arbitrary observed part in the corresponding original row.
Both the claimed offset and the returned byte slice follow from the check. -/
theorem slice {t : Batch} (h : Lossless t) {i : Nat} {r : Row} {ps : List Part}
    (src : t.source[i]? = some r) (obs : t.stream[i]? = some ps)
    (left : List Part) (p : Part) (right : List Part) (eq : ps = left ++ p :: right) :
    p.label = r.label ∧ p.offset = (payload left).length ∧ 0 < p.data.width ∧
    p.offset + p.data.width ≤ r.data.width ∧
    (r.data.bytes.drop p.offset).take p.data.width = p.data.bytes := by
  have row : restore ps = r.view := by
    simpa [List.getElem?_map, src, obs] using
      congrArg (fun xs : List (Label × List Octet) => xs[i]?) h.1
  have hl : labelOf ps = r.label := congrArg Prod.fst row
  have hd : payload ps = r.data.bytes := congrArg Prod.snd row
  obtain ⟨name, offset, pos⟩ :=
    (h.2.2.2 ps (List.mem_of_getElem? obs)).2 left p right eq
  rw [Nat.zero_add] at offset
  have split : r.data.bytes = payload left ++ (p.data.bytes ++ payload right) := by
    rw [← hd, eq]
    simp [payload]
  refine ⟨name.trans hl, offset, Nat.pos_of_ne_zero pos, ?_, ?_⟩
  · rw [offset, ← r.data.bytes_length, split]
    simp only [List.length_append, Blob.bytes_length]
    omega
  · rw [offset, split, List.drop_left, ← p.data.bytes_length, List.take_left]

/-- Half-open byte interval, using the offset recorded by the receiver. -/
def Part.covers (p : Part) (j : Nat) : Prop :=
  p.offset ≤ j ∧ j < p.offset + p.data.width

/-- A well-placed group partitions its interval. Uniqueness refers to the
position in the list, so even two identical entries cannot both cover a byte. -/
theorem Located.partition {label : Label} {start j : Nat} {ps : List Part}
    (h : Located label start ps) (lo : start ≤ j) (hi : j < start + (payload ps).length) :
    ∃ (k : Nat) (p : Part), ps[k]? = some p ∧ p.covers j ∧
      ∀ (k' : Nat) (q : Part), ps[k']? = some q → q.covers j → k' = k := by
  induction ps generalizing start with
  | nil =>
    simp [payload] at hi
    omega
  | cons p ps ih =>
    obtain ⟨_, offset, _, tail⟩ := (located_cons ..).mp h
    rw [← total_eq, total, total_eq] at hi
    by_cases inHead : j < start + p.data.width
    · refine ⟨0, p, rfl, by simpa [Part.covers, offset] using And.intro lo inHead, ?_⟩
      intro k q idx cov
      cases k with
      | zero => rfl
      | succ k =>
        have mem : q ∈ ps := List.mem_of_getElem? (show ps[k]? = some q from idx)
        obtain ⟨left, right, eq⟩ := List.mem_iff_append.mp mem
        have := (tail left q right eq).2.1
        unfold Part.covers at cov
        omega
    · obtain ⟨k, q, idx, cov, unique⟩ := ih tail (by omega) (by omega)
      refine ⟨k + 1, q, idx, cov, ?_⟩
      intro k' q' idx' cov'
      cases k' with
      | zero =>
        have eq : p = q' := Option.some.inj idx'
        subst q'
        unfold Part.covers at cov'
        omega
      | succ k' => exact congrArg Nat.succ (unique k' q' idx' cov')

/-- Every byte of every source row is covered by exactly one observed
fragment position. Reading at the translated local index returns that byte. -/
theorem byte_at {t : Batch} (h : Lossless t) {i : Nat} {r : Row}
    (src : t.source[i]? = some r) (j : Nat) (inside : j < r.data.width) :
    ∃ (ps : List Part) (k : Nat) (p : Part), t.stream[i]? = some ps ∧ ps[k]? = some p ∧ p.label = r.label ∧
      p.covers j ∧ p.data.bytes[j - p.offset]? = r.data.bytes[j]? ∧
      ∀ (k' : Nat) (q : Part), ps[k']? = some q → q.covers j → k' = k := by
  have found : (t.stream[i]?).map restore = some r.view := by
    simpa [List.getElem?_map, src] using
      congrArg (fun xs : List (Label × List Octet) => xs[i]?) h.1
  obtain ⟨ps, obs, row⟩ := Option.map_eq_some_iff.mp found
  have hd : payload ps = r.data.bytes := congrArg Prod.snd row
  have layout := (h.2.2.2 ps (List.mem_of_getElem? obs)).2
  obtain ⟨k, p, idx, cov, unique⟩ :=
    Located.partition layout (Nat.zero_le j) (by simpa [hd] using inside)
  obtain ⟨left, right, eq⟩ := List.mem_iff_append.mp (List.mem_of_getElem? idx)
  obtain ⟨label, _, _, _, segment⟩ := slice h src obs left p right eq
  refine ⟨ps, k, p, obs, idx, label, cov, ?_, unique⟩
  have localIndex : j - p.offset < p.data.width := by
    unfold Part.covers at cov
    omega
  rw [← segment, List.getElem?_take_of_lt localIndex, List.getElem?_drop, Nat.add_sub_of_le cov.1]

end MlDsa.Transfer
