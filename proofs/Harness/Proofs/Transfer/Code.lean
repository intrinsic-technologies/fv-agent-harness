import Harness.Proofs.Startup.Sites
import Harness.Proofs.Startup.Arguments
import Harness.Spec.Channel.Harness.Transfer
import X86Proofs.Lift.Footprint
import X86Proofs.Refine.Lemma.Norm

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

abbrev Word := BitVec 64
abbrev Reg := BitVec 5
def imageOffset := 0xb00
def code : Bytes :=
  [0x55,0x48,0x89,0xe5,0x41,0x89,0xd0,0x41,0x89,0xf9,0x89,0xff,
   0x41,0x83,0xe1,0xfd,0x45,0x31,0xd2,0xeb,0x38,0x66,0x66,0x2e,
   0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00,0x31,0xc0,0x0f,0x05,
   0x48,0x85,0xc0,0x0f,0x9e,0xc1,0x48,0x39,0xd0,0x0f,0x9f,0xc2,
   0x08,0xca,0x89,0xc1,0x41,0x0f,0x45,0xca,0x41,0xbb,0x00,0x00,
   0x00,0x00,0x4c,0x0f,0x44,0xd8,0x41,0x29,0xc8,0x4c,0x01,0xde,
   0x80,0xfa,0x01,0x74,0x24,0x45,0x85,0xc0,0x74,0x25,0x41,0x81,
   0xf8,0x00,0x10,0x00,0x00,0xba,0x00,0x10,0x00,0x00,0x41,0x0f,
   0x42,0xd0,0x41,0x83,0xf9,0x01,0x75,0xb8,0xb8,0x01,0x00,0x00,
   0x00,0x0f,0x05,0xeb,0xb3,0x41,0xba,0x02,0x00,0x00,0x00,0x44,
   0x89,0xd0,0x5d,0xc3]

omit [Bindings] in
theorem size : code.length = 124 := by decide

def pc (i : Nat) : Word := pcAt imageOffset + BitVec.ofNat 64 i
def installed (img : ByteArray) := Slice img imageOffset code

instance (img : ByteArray) : Decidable (installed img) := by
  unfold installed
  infer_instance

def status (s : X86.State σ) := StatusFlags.ofRFLAGS s.RFLAGS
def dword (s : X86.State σ) (j : Reg) := (gpr s j).setWidth 32
def octet (s : X86.State σ) (j : Reg) := (gpr s j).setWidth 8
def cond (s : X86.State σ) (cc : BitVec 4) := condHolds cc (status s)

structure Here (s : X86.State σ) (i : Nat) : Prop where
  ready : ReadyToStep s
  ip : s.RIP = pc i
  wide : 0x100100000 ≤ memoryLimit σ
  text : CodeIn (codeRange (pcAt imageOffset) code) s

theorem from_image {img : ByteArray} (image : EntryImage img) (mapped : Mapped img s)
    (bytes : installed img) (ready : ReadyToStep s) (pos : s.RIP = pc 0)
    (wide : 0x100100000 ≤ memoryLimit σ) : Here s 0 :=
  ⟨ready,pos,wide,slice_code image mapped bytes⟩

variable {i m : Nat}

theorem Here.part (h : Here s i) (bs : Bytes)
    (eq : (code.drop i).take bs.length = bs) : CodeIn (codeRange (pc i) bs) s :=
  Wrapper.slice h.text i bs eq

def internalSites : List Nat :=
  [0,1,4,7,0xa,0xc,0x10,0x13,0x20,0x24,0x27,0x2a,0x2d,0x30,0x32,0x34,0x38,
   0x3e,0x42,0x45,0x48,0x4b,0x4d,0x50,0x52,0x59,0x5e,0x62,0x66,0x68,0x6f,0x71,0x77,
   0x7a,0x7b]

def StackWord (s : X86.State σ) (x : Word) : Prop :=
  x.toNat + 8 ≤ memoryLimit σ ∧
    ∀ i < 8, (PhysicalMemory.read s.external (x + BitVec.ofNat 64 i)).isSome

def StackUse (s : X86.State σ) (i : Nat) : Prop :=
  (i = 0 → StackWord s (pushAddr s)) ∧
  (i = 0x7a ∨ i = 0x7b → StackWord s (stackPtr s)) ∧
  (i = 0x7b → (stackTop s).toNat < memoryLimit σ)

structure Internal (s t : X86.State σ) : Prop where
  site : ∃ i ∈ internalSites, Here s i ∧ StackUse s i
  step : stepTo s t
  footprint : t.external = s.external ∨
    (s.RIP = pc 0 ∧ t.external = memStore s.external (pushAddr s) (gpr s 5))

inductive Path : X86.State σ → X86.State σ → Nat → Prop where
  | nil (s : X86.State σ) : Path s s 0
  | cons {s t u : X86.State σ} {n : Nat} : Internal s t → Path t u n → Path s u (n+1)

theorem Path.append {n k : Nat} (a : Path s t n) (b : Path t u k) :
    Path s u (k+n) := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem Path.machine {n : Nat} (a : Path s t n) : Steps s t n := by
  induction a with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h.step ih

structure Next (s t : X86.State σ) (m : Nat) : Prop where
  step : Internal s t
  atNext : Here t m
  mem : t.external = s.external

theorem one {bs : Bytes} {op : X86.State σ → Effect} (h : Here s i) (m : Nat)
    (run : StepEffect (fun z => z.RIP = pc i) (codeRange (pc i) bs) op)
    (same : StepExact (fun z => z.RIP = pc i) (codeRange (pc i) bs) op)
    (bytes : (code.drop i).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pc m) (internal : i ∈ internalSites := by decide)
    (reg : i ≠ 0 ∧ i ≠ 0x7a ∧ i ≠ 0x7b := by decide) :
    ∃ t, Next s t m ∧ (op s).Holds s t := by
  have text := h.part bs bytes
  obtain ⟨t,step,ready,e⟩ := run s h.ready text h.ip
  have eq := (same s h.ready text h.ip t step).trans mem
  have free : StackUse s i :=
    ⟨fun e => (reg.1 e).elim, fun e => (e.elim reg.2.1 reg.2.2).elim, fun e => (reg.2.2 e).elim⟩
  exact ⟨t,⟨⟨⟨i,internal,h,free⟩,step,.inl eq⟩,⟨ready,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,eq⟩,e⟩

def Keep (s t : X86.State σ) (changed : List Reg) :=
  ∀ j, j ∉ changed → gpr t j = gpr s j

structure Edit (s t : X86.State σ) (m : Nat) (dst : Reg) (v : Word) : Prop extends Next s t m where
  val : gpr t dst = v
  keep : ∀ j, j ≠ dst → gpr t j = gpr s j

structure Same (s t : X86.State σ) (m : Nat) : Prop extends Next s t m where
  keep : ∀ j, gpr t j = gpr s j

omit [Bindings] translation events [MemoryModel σ] in
theorem Keep.dword {js : List Reg} (h : Keep s t js) (j : Reg) (ok : j ∉ js) :
    dword t j = dword s j := congrArg (BitVec.setWidth 32) (h j ok)

end JobChannel.CoreTransfer
