import Kernel.Proofs.NicAdminWaitCalls

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {r : ResetPhase} {p next : Addr} {m n : Ram}

def ResetKept (w : InitialWorld) (p : Addr) :=
  Probe.Kept w p ∧ ¬ Window 0x123fe20 112 p

omit [Kernel.Proofs.NetworkConfig] in
theorem reset_frequency (hw : valid w) (fr : Frame (ResetKept w) m n) :
    NanoTime.mhz n = NanoTime.mhz m := by
  unfold NanoTime.mhz
  apply fr.load
  refine ⟨by decide,by decide,fun p l u => ?_⟩
  refine ⟨⟨⟨Inputs.stable hw (NanoTime.mhz_input.2.2 p l u),?_⟩,?_⟩,?_⟩
  · intro bad
    unfold NicMemory at bad
    rw [nic_addr hw] at bad
    change DeviceSafe p at bad
    unfold DeviceSafe at bad
    simp only [BitVec.reduceToNat] at l u
    omega
  all_goals
    simp only [BitVec.reduceToNat] at u
    unfold Window
    omega

structure ResetLog (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  sp : c.cpu.GPR[4] = 0x123fe90
  regs : KeepsRegs [0,1,2,3,4,6,7,12,15] b.cpu.GPR c.cpu.GPR
  frame : Frame (ResetKept w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem ResetLog.trans (first : ResetLog w e sig i b k a) (second : ResetLog w e sig k a j c) :
    ResetLog w e sig i b j c :=
  ⟨second.ready,second.sp,first.regs.trans second.regs,first.frame.trans second.frame,
    first.silent.trans second.silent,first.boot.trans second.boot⟩

theorem ResetLog.base (log : ResetLog w e sig i b j c) (base : b.cpu.GPR[14] = 0xa8000040) :
    c.cpu.GPR[14] = 0xa8000040 := (log.regs 14 (by decide) (by decide)).trans base

theorem ResetLog.frequency (log : ResetLog w e sig i b j c)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) : NanoTime.mhz c.cpu.external ≠ 0 := by
  rw [reset_frequency log.ready.cpu.world log.frame]
  exact nz

structure WaitEntered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : ResetPhase) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209c30
  sp : c.cpu.GPR[4] = 0x123fe88
  back : memLoad c.cpu.external 0x123fe88 64 = r.returnTo
  args : Expected r c.cpu.GPR
  regs : KeepsRegs [4,6,7] b.cpu.GPR c.cpu.GPR
  dev : c.nic.dev = r.device
  ptr : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  frame : Frame (ResetKept w) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

structure WaitChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (r : ResetPhase) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop
    extends ResetLog w e sig i b j c where
  pending : c.nic.dev.ctrl.txPending = []
  address : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  armed : Shadow.Rearmed c.nic.cfg c.nic.dev c.cpu.external
  exit : (c.cpu.RIP = r.passed ∧ c.nic.dev = r.device) ∨ c.cpu.RIP = 0x208ed0
  active : ∃ q : Probe, q.Active c

end Kernel.Proofs.Direct.NicAdmin
