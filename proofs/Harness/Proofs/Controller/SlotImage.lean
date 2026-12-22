import Harness.Proofs.Controller.File
import Harness.Proofs.Controller.SlotCopy

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace JobChannel.Controller.Slot2
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Kernel.Spec.Layout
open JobChannel.Startup.RingThree JobChannel.Startup.Window JobChannel.Startup.Virtual
open X86.Machine.Bindings.PhysicalAccess
open scoped JobChannel.Broker.Linked.Binary.Slot3
variable {a : Home} {live : Present} {m : Slot a live}
  {s t u origin : Cpu a live} {img : ByteArray} {i j n : Nat} {x v : Word} {b d : Bytes}

open Kernel.Spec.Elf

def pages (i : Nat) : Bool := decide (i < 0x348 ∨ (0x3ef0 ≤ i ∧ i < 0x3ff0))

theorem lowSpan (lo : 0x100000000 ≤ v.toNat) (hi : v.toNat+n ≤ 0x100348000) :
    Window.Span pages v.toNat n := by
  intro i lt
  simp only [IsMapped,startVA,extent,pages,decide_eq_true_eq]
  omega

theorem stackSpan : Window.Span pages Slot3.stackPage.toNat 4096 := by
  change Window.Span pages 0x103fef000 4096
  intro i lt
  simp only [IsMapped,startVA,extent,pages,decide_eq_true_eq]
  omega

def constants (img : ByteArray) (ed : Edition) : Bytes :=
  List.ofFn fun i : Fin ed.roSize => baByte img (0x2000 + i.val)

def blank : Bytes := List.replicate 0x3450a0 0

def args : Bytes :=
  [1,0,0,0,0,0,0,0, 0xf0,0xff,0xfe,3,1,0,0,0] ++
  List.replicate 32 0 ++ [99,111,114,101,0] ++ List.replicate 11 0

def pageData := List.replicate 4032 (0 : UInt8) ++ args

theorem pageLen : pageData.length = 4096 := by
  rw [pageData,List.length_append,List.length_replicate]; decide
theorem blankLen : blank.length = 0x3450a0 := List.length_replicate
theorem roLen (img : ByteArray) (ed : Edition) : (constants img ed).length = ed.roSize := List.length_ofFn

variable {ed : Edition} {cfg : Harness.Config}

theorem codeSpan (f : File img ed cfg) : Window.Span pages Startup.entry.toNat (Slot3.program img).length :=
  lowSpan (by decide) (by rw [Slot3.codeLen,f.size]; decide)

theorem roSpan (img : ByteArray) (ed : Edition) :
    Window.Span pages initialAddr.toNat (constants img ed).length :=
  lowSpan (by decide) (by rw [roLen]; cases ed <;> dsimp only [Edition.roSize] <;> decide)

theorem blankSpan : Window.Span pages seenAddr.toNat blank.length :=
  lowSpan (by decide) (by rw [blankLen]; decide)

theorem pageSpan : Window.Span pages Slot3.stackPage.toNat pageData.length := by
  rw [pageLen]
  exact stackSpan

theorem headerSpan : Window.Span pages headerAddr.toNat 5 :=
  lowSpan (by decide) (by decide)

theorem bodySpan (bound : n ≤ maxRequest) : Window.Span pages requestAddr.toNat n :=
  lowSpan (by decide) (Nat.le_trans (Nat.add_le_add_left bound _) (by decide))

end JobChannel.Controller.Slot2
