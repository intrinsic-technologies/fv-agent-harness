import Kernel.Proofs.SysCallTxCompleteHit
import Kernel.Proofs.SysCallTxCompleteAvoidScratch
import Kernel.Proofs.SysCallTxCompleteFront
import Kernel.Proofs.SysCallTxCompleteSeg

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NicAdmin.Probe (count)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {z : View}

theorem frontR (handler : KernelHandler w e sig) (inv : At w e z 0x209610 b) :
    Resume.PlanCost e sig (TxTick w e sig) 6 k b (fun _ c =>
      (At w e z 0x209627 c ∨ At w e z 0x209644 c) ∧ (view c).regs[13] = (view b).regs[13]) := by
  have site := ip209610 ((view b).ea phaseAm 6)
  refine (probeSeg site handler inv.ready inv.state inv.ip ?_ (fun _ _ => rfl)).bind (m := 5) ?_
  · intro a ha same
    exact probe_guard ha.aperture (phase_dma inv.r15 inv.r12) (phase_ea same)
  rintro j c1 ⟨rc1,kc1,_,_,a,s,m1,m2⟩
  have regs1 : (view c1).regs = (view b).regs := m2.regs.trans m1.regs
  have pc1 : (view c1).pc = 0x209616 := by
    rw [m2.pc]
    change (view a).pc + bump 6 = _
    have hb : (view b).pc = 0x209610 := inv.ip
    rw [m1.pc,hb]
    decide
  have mem1 : Frame (fun p => Inputs p) (view b).ram (view c1).ram :=
    (m1.mem.trans m2.mem).mono fun _ hp => Direct.HighCert.Support.inputs _ hp
  refine (seg handler rc1 kc1 (decidedA pc1)).weaken ?_
  rintro l c ⟨rc,kc,_,_,y,⟨ypc,ykeep,yram⟩,my⟩
  have keep (j : Nat) (hj : j < 32) (n0 : j ≠ 0) (n1 : j ≠ 1) : (view c).regs[j] = (view b).regs[j] := by
    rw [my.regs,ykeep j hj n0 n1,regs1]
  have fr : Frame (fun p => Inputs p ∧ ¬ Window 0x123fec8 24 p) (saved z) c.cpu.external := by
    refine inv.frame.trans ?_
    refine (mem1.trans ?_).mono fun _ hp => hp.1
    rw [← yram]
    exact my.mem
  have mk (pc : Addr) (ip : c.cpu.RIP = pc) : At w e z pc c :=
    ⟨rc,kc,ip,(keep 4 (by decide) (by decide) (by decide)).trans inv.sp,
      (keep 5 (by decide) (by decide) (by decide)).trans inv.bp,
      (keep 3 (by decide) (by decide) (by decide)).trans inv.bx,
      (keep 12 (by decide) (by decide) (by decide)).trans inv.r12,
      (keep 15 (by decide) (by decide) (by decide)).trans inv.r15,fr⟩
  refine ⟨?_,keep 13 (by decide) (by decide) (by decide)⟩
  have ip : c.cpu.RIP = y.pc := my.pc
  rw [ypc] at ip
  split at ip
  · exact .inl (mk _ ip)
  · exact .inr (mk _ ip)

structure Done (w : InitialWorld) (e : PlatformEnv) (z : View) (c : PlatformState) : Prop where
  ready : HighCert.Ready w e c
  state : KernelState c
  ip : c.cpu.RIP = 0x200cae
  sp : (view c).regs[4] = 0x123ff20
  ax : (view c).regs[0] = z.regs[7]
  bx : (view c).regs[3] = memLoad (saved z) 0x123fee8 64
  r12 : (view c).regs[12] = memLoad (saved z) 0x123fef0 64
  r13 : (view c).regs[13] = memLoad (saved z) 0x123fef8 64
  r14 : (view c).regs[14] = memLoad (saved z) 0x123ff00 64
  r15 : (view c).regs[15] = memLoad (saved z) 0x123ff08 64
  bp : (view c).regs[5] = memLoad (saved z) 0x123ff10 64
  head : memLoad c.cpu.external 0x62a9e4#64 16 = memLoad z.ram 0x62a9e4#64 16 + 1

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete
