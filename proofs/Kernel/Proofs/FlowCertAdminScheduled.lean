import Kernel.Proofs.FlowCertAdminPhase
import Kernel.Proofs.FlowCertGuardFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {sig : SignalSchedule} {i head : Nat} {src : Addr}

structure QueueCleared (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  live : Live.Ready w e c
  backed : DmaBacked c.cpu.external
  pc : c.cpu.RIP = 0x209fc3
  index : c.cpu.GPR[1] = 128
  regs : KeepsRegs [1] b.cpu.GPR c.cpu.GPR
  flags : ∃ f : StatusFlags, c.cpu.RFLAGS = f.store b.cpu.RFLAGS
  zero : ∀ j, j < 512 → peek c.cpu.external (0x1609000#64 + BitVec.ofNat 64 j) = some 0
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  frame : Frame (fun p => AdminInput p ∧ offWords 0x1609000 0 128 p)
    b.cpu.external c.cpu.external

structure AdminCopied (w : InitialWorld) (e : PlatformEnv) (src : Addr) (head : Nat)
    (b c : PlatformState) : Prop where
  live : Live.Ready w e c
  backed : DmaBacked c.cpu.external
  pc : c.cpu.RIP = 0x209def
  index : c.cpu.GPR[1] = 16
  regs : KeepsRegs [1,2] b.cpu.GPR c.cpu.GPR
  flags : ∃ f : StatusFlags, c.cpu.RFLAGS = f.store b.cpu.RFLAGS
  copy : ∀ j, 4 ≤ j → j < 64 →
    peek c.cpu.external (Tx.adminSqEntryAddr head + BitVec.ofNat 64 j) =
      peek b.cpu.external (src + BitVec.ofNat 64 j)
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  frame : Frame (fun p => AdminInput p ∧ offWords (Tx.adminSqEntryAddr head) 1 16 p)
    b.cpu.external c.cpu.external

theorem AdminCopied.header (h : AdminCopied w e src head b c) (j : Nat) (hj : j < 4) :
    peek c.cpu.external (Tx.adminSqEntryAddr head + BitVec.ofNat 64 j) =
      peek b.cpu.external (Tx.adminSqEntryAddr head + BitVec.ofNat 64 j) := by
  refine h.frame _ ⟨adminInput _ (by omega),?_⟩
  have low := (adminInside head).1
  unfold offWords Window
  rw [addr_sum _ _ (by omega)]
  omega

theorem AdminCopied.host (h : AdminCopied w e src head b c) :
    Frame (Window 0x1608000 196) b.cpu.external c.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨.inr (.inr hp),?_⟩
  have base : (Tx.adminSqEntryAddr head).toNat = 0x1601000 + 64*(head % 32) :=
    addr_nat (n := 0x1601000 + 64*(head % 32)) (by omega)
  unfold Window at hp
  unfold offWords Window
  omega

end Kernel.Proofs.Direct.FlowCert
