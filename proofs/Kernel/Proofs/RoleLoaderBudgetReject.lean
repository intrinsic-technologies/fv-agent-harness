import Kernel.Proofs.RoleLoaderBudgetFirst
import Kernel.Proofs.RoleLoaderBudgetStart

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Registry RunGuardCold NetRun
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d a c : PlatformState} {i l k t u n : Nat}

theorem shutdown (hb : Booted pin w e b) (h : AdminCaller w e sig b i x)
    (pre : AdminPrefix w e sig b i x) (cur : RunMac.Cursor w e sig b i x)
    (mac : NicAdmin.Mac.Recovering x)
    (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (bound : (X86Proofs.memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (budget : Frame BudgetBytes b.cpu.external x.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨p,q,m,r,ret,lo,hi,report,saved⟩ := h.caller
  have pos := report.serial.pos
  have le : i ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  have plan := NicExec.reportOfflineTrace hb.2.1 hb (cur.beforeTx hb) h.ready
    pc sp h.off report.session.nonzero saved bound
  obtain ⟨j,y,path,_,str,out,dev,log⟩ := KeyHandoff.before_user plan.toPrefix pos.atIndex pos.covered
    (fun step => (Assembly.Tick.nicShutdown (b := b) step.1).kernel) le first.1
  obtain ⟨_,_,_,_,clear,write,rest⟩ := log
  have post := pre.shutdown hb path
  have raw := path.map (Q := NicExec.ShutdownStep w e sig) fun _ _ _ _ _ s => s.1
  have cursor := NicExec.shutdownCursor cur out.live raw
    (mac.beforeReset h.ready.dma clear write rest)
  have back := raw.fold (fun _ v => FlowCert.DmaBacked v.cpu.external) h.ready.dmaBacked
    (fun _ _ _ _ old edge step => step.dmaBacked edge old)
  have after := report.through (raw.map fun _ _ _ _ edge s => s.beforeConsole edge)
    out.live out.frame
  have entry : AdminReport w e sig b j y false :=
    ⟨⟨p,q,m,r,ret,lo,hi,after,x,_,out⟩,h.files.nic hb.1 out.frame,back,str.ready h.strings,
      post.before,h.tables.trans (out.frame.mono fun _ => Gdt.fixed hb.1),
      NicAdmin.Mac.Continuing.offline cursor dev,cursor.fresh.hist,
      DmaRun.BootDevice.reset hb post.ticks out dev⟩
  exact atReport (i := j) (x := y) hb ⟨false,entry,post.cpu,post.stage⟩
    (budget.trans (out.frame.mono fun _ hp => BudgetBytes.nic hp hb.1)) first

theorem down (hb : Booted pin w e b) (h : HostDown w e sig b x l d t c)
    (tail : X86Proofs.memLoad d.cpu.external 0x62a9e0 16 = 1)
    (budget : Frame BudgetBytes b.cpu.external d.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  have count : Inside Workspace 0x62a9e0 2 := by direct_guard []
  have now := (h.exit.frame.load (n := 16)
    (count.mono fun _ hp => Inputs.stable hb.1 (.inl hp))).trans tail
  exact shutdown hb h.caller h.toAdminPrefix h.cur h.mac h.exit.pc h.exit.sp
    (by rw [now]; decide)
    (budget.trans (h.exit.frame.mono fun _ hp => (BudgetBytes.nic hp hb.1).1)) first

theorem rejected (hb : Booted pin w e b) (attrs : AttrReply w e sig b x l d u a)
    (bad : AttrRejected w e sig b x u a k c)
    (budget : Frame BudgetBytes b.cpu.external a.cpu.external)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) : Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨_,_,_,_,_,_,_,report,_⟩ := bad.caller.caller
  have pos := report.serial.pos
  have le : k ≤ n := Nat.le_of_not_gt fun lt => pos.prior n lt first.1
  obtain ⟨_,_,_,_,caller,pre,cur,mac,pc,sp,bound,f⟩ := KeyHandoff.before_user
    (rejectionPlan hb attrs bad).toPrefix pos.atIndex pos.covered
    (fun step => (Assembly.Tick.nicGuarded (b := b) step.1).kernel) le first.1
  have keep := budget.trans (bad.frame.mono fun _ hp => (BudgetBytes.nic hp hb.1).1)
  exact shutdown hb caller pre cur mac pc sp bound
    (keep.trans (f.mono fun _ hp => BudgetBytes.nic hp hb.1)) first

end Kernel.Proofs.Direct.RoleLoader.Budget
