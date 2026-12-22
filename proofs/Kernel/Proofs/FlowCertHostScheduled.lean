import Kernel.Proofs.FlowCertHostPath
import Kernel.Proofs.FlowCertGuardFollow
import Kernel.Proofs.NicBarAenq

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions

structure HostEntry (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  live : Live.Ready w e c
  ready : DmaCold.Ready c
  backed : DmaBacked c.cpu.external
  nic : c.nic = b.nic
  cursor : c.rxCursor = b.rxCursor
  pc : c.cpu.RIP = 0x209d70
  sp : c.cpu.GPR[4] = 0x123fd58
  bp : c.cpu.GPR[5] = 0x123fe80
  rdi : c.cpu.GPR[7] = 0x123fe20
  rsi : c.cpu.GPR[6] = 0x123fda0
  dx : c.cpu.GPR[2] = 0xb2d05e00
  cx : c.cpu.GPR[1] = 0x17d78400
  regs : KeepsRegs [0,1,2,4,6,7] b.cpu.GPR c.cpu.GPR
  cmd : Bytes c.cpu.external 0x123fe20 64 hostByte
  ret : WordAt c.cpu.external 0x123fd58 0x2099ae
  host : HostData c.cpu.external
  frame : Frame (fun p => ¬ NmiFrameBytes awsInterruptProfile p ∧ hostOutside p)
    b.cpu.external c.cpu.external

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
variable {sig : SignalSchedule} {i : Nat}

theorem HostEntry.command (h : HostEntry w e b c) (j : Nat) (hj : j < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 j) = some hostBytes[j]! := by
  have di : (view c).reg 7 = BitVec.ofNat 64 0x123fe20 := h.rdi
  rw [di,hostBytes,tabulateGet _ hj,← BitVec.ofNat_add]
  exact h.cmd j hj

theorem HostEntry.stable (h : HostEntry w e b c) :
    Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x123fd50 16 p ∧ ¬ Window 0x123fe20 64 p)
      b.cpu.external c.cpu.external := by
  apply h.frame.mono
  intro p hp
  refine ⟨hp.1.1,?_,hp.2⟩
  intro inside
  apply hp.1.2
  change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
  unfold Window at inside
  omega

end Kernel.Proofs.Direct.FlowCert
