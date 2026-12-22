import Kernel.Proofs.FlowCertGuardFollow
import Kernel.Proofs.FlowCertNic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure Cleared (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  live : Live.Ready w e c
  ready : DmaCold.Ready c
  backed : DmaBacked c.cpu.external
  nic : c.nic = b.nic
  cursor : c.rxCursor = b.rxCursor
  pc : c.cpu.RIP = 0x208de8
  bx : c.cpu.GPR[3] = 0x1620000
  sp : c.cpu.GPR[4] = 0x123fe90
  regs : KeepsRegs [0,1,3,7] b.cpu.GPR c.cpu.GPR
  flags : ∃ f : StatusFlags, c.cpu.RFLAGS = f.store b.cpu.RFLAGS
  pages : initialized 32 c.cpu.external
  frame : Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p ∧ preserved p)
    b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {sig : SignalSchedule} {i : Nat}

theorem Cleared.stable (h : Cleared w e b c) :
    Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x123fe80 16 p)
      b.cpu.external c.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨hp.1.1,?_,hp.2⟩
  intro inside
  apply hp.1.2
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold Window at inside
  omega

theorem Cleared.bar (h : Cleared w e b c) :
    Frame b.nic.cfg.bar0Range.contains b.cpu.external c.cpu.external := by
  apply h.frame.mono
  intro p hp
  have lo := hp.1
  change b.nic.cfg.mmioBase.toNat ≤ p.toNat at lo
  rw [Service.bar_base] at lo
  change 0xa8000000 ≤ p.toNat at lo
  rw [InterruptFrame.inside]
  unfold preserved Window
  omega

end Kernel.Proofs.Direct.FlowCert
