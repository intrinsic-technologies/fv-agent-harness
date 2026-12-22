import Harness.Proofs.SpecSupport.Channel.Broker.Program
import Harness.Proofs.Transfer.Frame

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
def image : Bytes :=
  [0x55,0x41,0x57,0x41,0x56,0x41,0x55,0x41,0x54,0x53,0x50,0x85,0xff,0x0f,
   0x84,0xb6,0x00,0x00,0x00,0x89,0xf3,0x89,0xfd,0x45,0x31,0xf6,0x45,0x31,
   0xe4,0x31,0xc9,0x85,0xc9,0x74,0x07,0x45,0x31,0xed,0x31,0xf6,0xeb,0x26,
   0xe8,0x74,0xfb,0xff,0xff,0x85,0xc0,0x7e,0x07,0x89,0xc6,0x41,0xb5,0x01,
   0xeb,0x16,0x0f,0x95,0xc0,0x45,0x31,0xed,0x44,0x0f,0xb6,0xe0,0xbe,0x00,
   0x00,0x00,0x00,0x45,0x89,0xe7,0x85,0xdb,0x74,0x7c,0x44,0x89,0xf7,0xe8,
   0x3f,0xfc,0xff,0xff,0xe8,0xe5,0xfd,0xff,0xff,0x41,0xbf,0x01,0x00,0x00,
   0x00,0x85,0xc0,0x74,0x65,0x44,0x89,0xf7,0xe8,0xfa,0xfd,0xff,0xff,0x85,
   0xc0,0x74,0x59,0xe8,0x92,0xfe,0xff,0xff,0x85,0xc0,0x74,0x50,0xe8,0x96,
   0xfe,0xff,0xff,0x85,0xc0,0x78,0x47,0x74,0x25,0x45,0x84,0xed,0x74,0x40,
   0x89,0xc7,0xe8,0xf6,0xfe,0xff,0xff,0x31,0xc9,0x85,0xc0,0x0f,0x94,0xc2,
   0x41,0xbf,0x01,0x00,0x00,0x00,0x45,0x0f,0x44,0xe7,0x09,0xd8,0x74,0x24,
   0x88,0xd1,0xeb,0x0c,0x45,0x84,0xed,0xb9,0x01,0x00,0x00,0x00,0x44,0x0f,
   0x45,0xe1,0x41,0xff,0xc6,0x45,0x89,0xe7,0x44,0x39,0xf5,0x0f,0x85,0x58,
   0xff,0xff,0xff,0xeb,0x03,0x45,0x31,0xff,0x44,0x89,0xf8,0x48,0x83,0xc4,
   0x08,0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]

def installed (elf : ByteArray) := Slice elf 0x50a image

instance (elf : ByteArray) : Decidable (installed elf) := by
  unfold installed
  infer_instance

def pc (i : Nat) := pcAt 0x50a + BitVec.ofNat 64 i
def text := codeRange (pcAt 0x50a) image

structure Here (s : X86.State σ) (i : Nat) : Prop where
  ready : ReadyToStep s
  rip : s.RIP = pc i
  wide : 0x100100000 ≤ memoryLimit σ
  bytes : CodeIn text s

variable {i j : Nat}

theorem from_image {elf : ByteArray} (elf_ok : EntryImage elf) (mapped : Mapped elf s)
    (linked : installed elf) (ready : ReadyToStep s) (ip : s.RIP = pc i)
    (wide : 0x100100000 ≤ memoryLimit σ) : Here s i :=
  ⟨ready,ip,wide,slice_code elf_ok mapped linked⟩

theorem Here.part (h : Here s i) (bs : Bytes) (found : (image.drop i).take bs.length = bs) :
    CodeIn (codeRange (pc i) bs) s :=
  Wrapper.slice (p := pcAt 0x50a) (bytes := image) h.bytes i bs found

def actionAt (ip : Word) (di si : Word32) : Option Action :=
  if ip = pcAt 0xad then some .input
  else if ip = pcAt 0x1a1 then some (.protect di.toNat si)
  else if ip = pcAt 0x34c then some .send
  else if ip = pcAt 0x373 then some (.receive di.toNat)
  else if ip = pcAt 0x414 then some .authenticate
  else if ip = pcAt 0x421 then some .size
  else if ip = pcAt 0x493 then some (.deliver di)
  else none

def called (s : X86.State σ) := actionAt s.RIP (dword s 7) (dword s 6)

def inside (s : X86.State σ) := 0x100000515 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x1000005d9

omit [Bindings] translation events [MemoryModel σ] in
theorem aboveHelpers (h : 0x100000515 ≤ s.RIP.toNat) : called s = none := by
  have skip (n : Nat) (lo : n < 0x515) (hi : n ≤ 0x1000) : s.RIP ≠ pcAt n := by
    intro eq
    rw [eq] at h
    change 0x100000515 ≤ (0x100000000 + n % 2^64) % 2^64 at h
    omega
  simp only [called,actionAt,skip 0xad (by decide) (by decide),
    skip 0x1a1 (by decide) (by decide),
    skip 0x34c (by decide) (by decide),
    skip 0x373 (by decide) (by decide),
    skip 0x414 (by decide) (by decide),
    skip 0x421 (by decide) (by decide),
    skip 0x493 (by decide) (by decide),↓reduceIte]

omit [Bindings] translation events [MemoryModel σ] in
theorem elsewhere (h : inside s) : called s = none := aboveHelpers h.1

def preserved : List Reg := [3,5,12,13,14,15]

variable [DataModel σ]

structure Back (s t : X86.State σ) : Prop where
  ready : ReadyToStep t
  rip : t.RIP = stackTop s
  rsp : stackPtr t = stackPtr s + 8
  saved : ∀ r ∈ preserved, gpr t r = gpr s r
  loaded : CodeIn text t
  slot : DataWritable t (pushAddr t) 8

inductive Motion (s t : X86.State σ) : Prop
  | next : t.external = s.external → stackPtr t = stackPtr s → called t = none → Motion s t
  | push (ra : Word) : t.external = memStore s.external (pushAddr s) ra →
      stackPtr t = pushAddr s → called t ≠ none → stackTop t = ra →
      0x100000515 ≤ ra.toNat → ra.toNat < 0x1000005d9 → Motion s t

def TotalReturn (s : X86.State σ) := ∀ v : Word32, ∃ t, Back s t ∧ dword t 0 = v

inductive Matches : X86.State σ → Program → Prop
  | step {s t p} : inside s → stepTo s t → Motion s t → Matches t p → Matches s p
  | call {s a} {k : Word32 → Program} : ReadyToStep s → called s = some a → TotalReturn s →
      (∀ t, Back s t → Matches t (k (dword t 0))) → Matches s (.invoke a k)
  | stop {s b} : ReadyToStep s → s.RIP = pc 0xcf → dword s 0 = bit b → Matches s (.finish b)

end JobChannel.Broker.Linked
