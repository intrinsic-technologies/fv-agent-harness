import Kernel.Proofs.NicExecQueueBytes
import Kernel.Proofs.NicBarLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c : PlatformState} {x y : View} {ret : Addr} {cmd : ByteArray}

structure Entry (w : InitialWorld) (e : PlatformEnv) (cmd : ByteArray) (ret : Addr)
    (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209f30
  sp : c.cpu.GPR[4] = 0x123fe88
  bp : c.cpu.GPR[5] = 0x123ffd0
  rdi : c.cpu.GPR[7] = 0x123ff60
  rsi : c.cpu.GPR[6] = 0x123fed8
  regs : KeepsRegs [0,4,6,7] b.cpu.GPR c.cpu.GPR
  flags : c.cpu.RFLAGS = b.cpu.RFLAGS
  bytes : Bytes c.cpu.external 0x123ff60 64 (fun i => cmd[i]!)
  word : WordAt c.cpu.external 0x123fe88 ret
  frame : Frame (fun p => Resume.StableByte w p ∧ Outside p) b.cpu.external c.cpu.external

theorem Entry.command (h : Entry w e cmd ret b c) (j : Nat) (hj : j < 64) :
    peek c.cpu.external ((view c).reg 7 + BitVec.ofNat 64 j) = some cmd[j]! := by
  have di : (view c).reg 7 = BitVec.ofNat 64 0x123ff60 := h.rdi
  rw [di,← BitVec.ofNat_add]
  exact h.bytes j hj

omit [Kernel.Proofs.NetworkConfig] in
theorem Call.bytes (done : Call ret x y)
    (payload : Bytes x.ram 0x123ff60 64 (fun i => cmd[i]!)) :
    Bytes y.ram 0x123ff60 64 (fun i => cmd[i]!) := by
  rw [done.ram]
  refine payload.frame (P := Window 0x123ff60 64) ?_ (by decide) (fun _ hp => hp)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro p hp lo hi
  unfold Window at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Call.frame (done : Call ret x y) (fr : Frame Outside b.cpu.external x.ram) :
    Frame Outside b.cpu.external y.ram := by
  rw [done.ram]
  refine Frame.afterWrite _ _ _ fr (by decide) ?_
  intro p hp lo hi
  simp only [BitVec.reduceToNat] at lo hi
  exact hp.2 ⟨lo,hi⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem keepId (x : View) (v : Addr) : KeepsRegs [0] x.regs (x.put 0 v) := by
  intro j hj free
  simp at free
  simp [View.put, Ne.symm free]

end Kernel.Proofs.Direct.NicExec.Queue
