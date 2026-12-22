import Kernel.Proofs.RunGuardCost
import Kernel.Proofs.SysCallTxCompleteFront
import Kernel.Proofs.NicAdminBudget

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget borrow count count_decreases)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {z y : View} {pc pc0 : Addr}

theorem At.ofMatch (inv : At w e z pc0 b) (rc : HighCert.Ready w e c) (kc : KernelState c)
    (ip : y.pc = pc) (my : Matches y (view c))
    (r3 : y.regs[3] = (view b).regs[3]) (r4 : y.regs[4] = (view b).regs[4])
    (r5 : y.regs[5] = (view b).regs[5]) (r12 : y.regs[12] = (view b).regs[12])
    (r15 : y.regs[15] = (view b).regs[15])
    (fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fec8 24 p) (view b).ram y.ram) : At w e z pc c :=
  ⟨rc,kc,my.pc.trans ip,by rw [my.regs,r4]; exact inv.sp,by rw [my.regs,r5]; exact inv.bp,
    by rw [my.regs,r3]; exact inv.bx,by rw [my.regs,r12]; exact inv.r12,
    by rw [my.regs,r15]; exact inv.r15,
    inv.frame.trans fun p hp => (my.mem p hp.1).trans (fr p hp)⟩

theorem At.same (inv : At w e z pc0 b) (rc : HighCert.Ready w e c) (kc : KernelState c)
    (ip : y.pc = pc) (my : Matches y (view c)) (regs : y.regs = (view b).regs)
    (ram : y.ram = (view b).ram) : At w e z pc c :=
  At.ofMatch inv rc kc ip my (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [regs])
    (by rw [regs]) (by rw [ram]; exact .refl _)

structure Failed (w : InitialWorld) (e : PlatformEnv) (z : View) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  state : KernelState c
  ip : c.cpu.RIP = 0x209420
  sp : (view c).regs[4] = 0x123fed8
  di : (view c).regs[7] = 1
  bx : (view c).regs[3] = z.regs[7]
  ret : memLoad c.cpu.external 0x123fed8 64 = 0x209667
  frame : Frame (fun p => Inputs p ∧ ¬ Window 0x123fec8 24 p) (saved z) c.cpu.external

theorem mhz_at (inv : At w e z pc b) (nz : Direct.NanoTime.mhz z.ram ≠ 0) :
    Direct.NanoTime.mhz (view b).ram ≠ 0 := by
  have h := Direct.NanoTime.mhz_input
  have m1 : memLoad b.cpu.external 0x20d200 64 = memLoad (saved z) 0x20d200 64 :=
    inv.frame.load ⟨h.1,h.2.1,fun p lo hi => ⟨h.2.2 p lo hi,fun w => by
      unfold Window at w; simp at lo hi; omega⟩⟩
  have m2 : memLoad (saved z) 0x20d200 64 = memLoad z.ram 0x20d200 64 :=
    (saved_frame z).load ⟨by decide,by decide,fun p lo hi w => by
      unfold Window at w; simp at lo hi; omega⟩
  unfold Direct.NanoTime.mhz at nz ⊢
  change memLoad b.cpu.external 0x20d200 64 ≠ 0
  rw [m1,m2]
  exact nz

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
