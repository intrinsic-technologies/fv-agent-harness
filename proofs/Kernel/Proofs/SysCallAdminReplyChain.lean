import Kernel.Proofs.SysCallAdminReplyPlan
import Kernel.Proofs.AssemblyPhysicalLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Admin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC.Avoid (OtherCert)
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {z : View} {h : Nat} {pc pc' : Addr}

structure RA (w : InitialWorld) (e : PlatformEnv) (z : View) (h : Nat) (pc : Addr)
    (b : PlatformState) : Prop extends Rep w e z pc b where
  bx : (view b).regs[3] = 1
  tag : (view b).regs[8] = bump h
  ax : (view b).regs[0] = bump (h*64)

structure RB (w : InitialWorld) (e : PlatformEnv) (z : View) (h : Nat) (pc : Addr)
    (b : PlatformState) : Prop extends RA w e z h pc b where
  si : (view b).regs[6] = 0x123fe50

structure RC (w : InitialWorld) (e : PlatformEnv) (z : View) (h : Nat) (pc : Addr)
    (b : PlatformState) : Prop extends Rep w e z pc b where
  bx : (view b).regs[3] = 1
  tag : (view b).regs[8] = bump h
  si : (view b).regs[6] = 0x123fe50

theorem Rep.afterProbe {dst : Nat} (inv : Rep w e z pc b) (rc : HighCert.Ready w e c)
    (kc : KernelState c) (ip : c.cpu.RIP = pc')
    (keep : ∀ j (hj : j < 32), dst ≠ j → (view c).regs[j] = (view b).regs[j])
    (fr : Frame (fun p => Inputs p) (view b).ram (view c).ram)
    (d4 : dst ≠ 4) (d5 : dst ≠ 5) (d7 : dst ≠ 7) : Rep w e z pc' c :=
  ⟨rc,kc,ip,(keep 4 (by decide) d4).trans inv.sp,(keep 5 (by decide) d5).trans inv.bp,
    (keep 7 (by decide) d7).trans inv.di,inv.frame.trans (fr.mono fun _ hp => hp.1)⟩

theorem Rep.afterSeg {y : View} (inv : Rep w e z pc b) (rc : HighCert.Ready w e c)
    (kc : KernelState c) (ip : y.pc = pc') (my : Matches y (view c))
    (regs : y.regs = (view b).regs)
    (fr : Frame (fun p => ¬ Window 0x123fe50 64 p) (view b).ram y.ram) : Rep w e z pc' c :=
  ⟨rc,kc,my.pc.trans ip,by rw [my.regs,regs]; exact inv.sp,by rw [my.regs,regs]; exact inv.bp,
    by rw [my.regs,regs]; exact inv.di,
    inv.frame.trans fun p hp => (my.mem p hp.1).trans (fr p hp.2.2)⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Admin
