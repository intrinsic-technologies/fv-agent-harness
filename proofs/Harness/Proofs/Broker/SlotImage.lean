import Harness.Proofs.Broker.SlotModel
import Harness.Proofs.Broker.CrtEntry

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Broker.Linked.Binary.Slot3
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open Harness.Proofs.KernelSupport.PagingFixture (platform)
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b : Bytes}

open Kernel.Spec.Elf

def segment (img : ByteArray) (p flags off address disk ram : Nat) :=
  baU32LE img p = 1 ∧ baU32LE img (p+4) = flags ∧ baU64LE img (p+8) = off ∧
    baU64LE img (p+16) = address ∧ baU64LE img (p+32) = disk ∧ baU64LE img (p+40) = ram

instance (img : ByteArray) (i flags off address disk ram : Nat) :
    Decidable (segment img i flags off address disk ram) := by
  unfold segment
  infer_instance

def ImageFile (img : ByteArray) :=
  CheckedFile img ∧ baU16LE img 56 = 4 ∧
  segment img (ph img) 5 0x1000 0x100000000 0x12af 0x12af ∧
  segment img (ph img+56) 4 0x3000 0x100002000 0x91 0x91 ∧
  segment img (ph img+112) 6 0x4000 0x100003000 0 0x20006a ∧
  baU32LE img (ph img + 168) = 0x6474e551

instance (img : ByteArray) : Decidable (ImageFile img) := by
  unfold ImageFile
  infer_instance

def roBase : Word := 0x100002000

def program (img : ByteArray) : Bytes :=
  List.ofFn fun i : Fin (fileSize img) => baByte img (Startup.offset img + i.val)

def constants (img : ByteArray) : Bytes :=
  List.ofFn fun i : Fin 0x91 => baByte img (0x3000+i.val)

def blank : Bytes := List.replicate 0x20006a 0

def args : Bytes :=
  [1,0,0,0,0,0,0,0, 0xf0,0xff,0xfe,3,1,0,0,0] ++
  List.replicate 32 0 ++ [98,114,111,107,101,114,0] ++ List.replicate 9 0

def pageData := List.replicate 4032 (0 : UInt8) ++ args

theorem pageLen : pageData.length = 4096 := by
  rw [pageData,List.length_append,List.length_replicate]; decide

theorem blankLen : blank.length = 0x20006a := List.length_replicate

theorem codeLen (img : ByteArray) : (program img).length = fileSize img := List.length_ofFn

theorem constLen (img : ByteArray) : (constants img).length = 0x91 := List.length_ofFn

theorem ImageFile.size (h : ImageFile img) : fileSize img = 0x12af :=
  h.2.2.1.2.2.2.2.1

theorem ImageFile.span (h : ImageFile img) : Span pages Startup.entry.toNat (program img).length :=
  textSpan (by rw [codeLen,h.size]; decide)

theorem roSpan (img : ByteArray) : Span pages roBase.toNat (constants img).length := by
  rw [constLen]
  change Span pages 0x100002000 0x91
  intro k lt
  simp only [IsMapped,startVA,extent,pages,decide_eq_true_eq]
  omega

theorem blankSpan : Span pages keyBase.toNat blank.length := by
  rw [blankLen]; exact globalSpan

theorem pageSpan : Span pages stackPage.toNat pageData.length := by
  rw [pageLen]; exact stackSpan

end JobChannel.Broker.Linked.Binary.Slot3
