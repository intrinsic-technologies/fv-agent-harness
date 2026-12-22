import Harness.Proofs.Broker.Point
import Harness.Proofs.Startup.Dispatch
import Harness.Proofs.Transfer.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

structure Region where
  base : Nat
  bytes : Bytes

def Region.found (c : Region) (img : ByteArray) := Slice img c.base c.bytes
instance (c : Region) (img : ByteArray) : Decidable (c.found img) := by
  unfold Region.found
  infer_instance

def Region.code (c : Region) := codeRange (pcAt c.base) c.bytes

variable {c : Region} {origin : X86.State σ} {i j : Nat} {img : ByteArray}

structure Site (c : Region) (s : X86.State σ) (i : Nat) : Prop where
  ready : ReadyToStep s
  rip : s.RIP = pcAt i
  wide : 0x100100000 ≤ memoryLimit σ
  text : CodeIn c.code s

theorem found (file : EntryImage img) (mapped : Mapped img s) (part : c.found img)
    (ok : ReadyToStep s) (ip : s.RIP = pcAt i) (wide : 0x100100000 ≤ memoryLimit σ) :
    Site c s i := ⟨ok,ip,wide,slice_code file mapped part⟩

theorem Site.part (h : Site c s i) (bs : Bytes)
    (base : pcAt c.base + BitVec.ofNat 64 (i - c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs) :
    CodeIn (codeRange (pcAt i) bs) s := by
  have cp := Wrapper.slice (p := pcAt c.base) (bytes := c.bytes) h.text (i-c.base) _ bytes
  rw [base] at cp
  exact cp

def Walk (s t : X86.State σ) : Prop := ∃ n, Steps s t n

omit [MemoryModel σ] in
theorem Walk.join (h : Walk s t) (k : Walk t u) : Walk s u := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,Steps.append h k⟩

omit [MemoryModel σ] in
theorem walk_one (a : stepTo s t) : Walk s t := ⟨1,.cons a (.nil _)⟩

def Member (c : Region) (s : X86.State σ) :=
  (pcAt c.base).toNat ≤ s.RIP.toNat ∧ s.RIP.toNat < (pcAt c.base).toNat + c.bytes.length

inductive LocalPath (c : Region) : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : LocalPath c s s
  | cons {s t u : X86.State σ} : Member c s → stepTo s t → LocalPath c t u → LocalPath c s u

section
omit [MemoryModel σ]

theorem LocalPath.path (p : LocalPath c s t) : Walk s t := by
  induction p with
  | nil => exact ⟨0,.nil _⟩
  | cons _ st _ ih => exact (walk_one st).join ih

theorem LocalPath.join (p : LocalPath c s t) (q : LocalPath c t u) : LocalPath c s u := by
  induction p with
  | nil => exact q
  | cons m step _ ih => exact .cons m step (ih q)

theorem LocalPath.unique (p : LocalPath c s t) (q : LocalPath c s u)
    (a : ¬ Member c t) (b : ¬ Member c u) : t = u := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h => exact False.elim (a h)
  | cons hp step _ ih =>
    cases q with
    | nil => exact False.elim (b hp)
    | cons _ other tail =>
      cases CoreTransfer.deterministic step other
      exact ih tail a

end

structure Cursor (c : Region) (origin s : X86.State σ) (i : Nat) : Prop extends Site c s i where
  route : LocalPath c origin s
  mem : s.external = origin.external

theorem Cursor.path (h : Cursor c origin s i) : Walk origin s := h.route.path

theorem Site.start (h : Site c s i) : Cursor c s s i := ⟨h,.nil _,rfl⟩

theorem Cursor.join (h : Cursor c origin s i) (k : Cursor c s t j) : Cursor c origin t j :=
  ⟨k.toSite,h.route.join k.route,k.mem.trans h.mem⟩

theorem exec {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Cursor c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide) :
    ∃ t, Cursor c origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  refine ⟨t,⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons (by rw [Member,h.rip]; exact range) step (.nil _)),eq.trans h.mem⟩,e⟩

end Binary

end JobChannel.Broker.Linked
