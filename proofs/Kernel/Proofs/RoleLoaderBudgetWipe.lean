import Kernel.Proofs.NetRunRoleHandoff
import Kernel.Proofs.AssemblySliceAdmin
import Kernel.Proofs.KeyHandoffFirst

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Budget
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open KeyHandoff NetRun RunGuardCold
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b x y z a : PlatformState} {i j s n : Nat}

theorem resetFrame (hb : Booted pin w e b) (h : ResetAt w e sig b i x) :
    Frame BudgetBytes b.cpu.external x.cpu.external := by
  obtain ⟨_,_,_,_,_,ret,out,post,_⟩ := h.post.1
  exact (afterResponse ret hb out).budget.trans
    (post.frame.mono fun _ hp => BudgetBytes.nic hp hb.1)

theorem wipe (hb : Booted pin w e b) (input : LoaderBoundary.ScrubInput w e sig b s z up i a)
    (seg : UserInstr.Segments z.cpu) (past : Console.PreUser (traceWith e sig b) s)
    (logs : Journals e sig b s) (sys : UserState.System z.cpu)
    (dbg : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig b up s z)
    (budget : Frame BudgetBytes b.cpu.external a.cpu.external)
    (atI : traceWith e sig b i = a) (cov : CoveredPrefix e sig b i) (le : i ≤ n)
    (first : Kernel.Proofs.Checked.FirstUser (traceWith e sig b) n) :
    ∃ k c, i + 6 ≤ k ∧ WipeReturned w e sig i a k c ∧
      AtConsoleReturn w e sig b up k c ∧ k + 243 ≤ n ∧
      Registry.FirstLaunch w e sig b up k c n (traceWith e sig b n) ∧
      FirstStop w e sig b n (traceWith e sig b n) ∧ Uncharged e sig b n (traceWith e sig b n) := by
  obtain ⟨caller,pc,system,ctl,io⟩ := Registry.Wipe.prepared hb input seg past logs sys dbg dev
  have plan := wipePlan (sig := sig) (i := i) hb.2.1 caller.ready pc caller.sp caller.ret
  obtain ⟨k,c,_,_,_,elapsed,done⟩ := before_user plan.history.toPrefix atI cov
    (fun check => (Registry.Wipe.tick (b := b) check).kernel) le first.1
  obtain ⟨sched,init,before,_,cpu⟩ := caller.advance done.protectedSteps
    (fun chk => ⟨chk.cpu.1,chk.cpu.2,chk.tracked.quiet.2.2,chk.register,.wipeStep chk⟩) done.ready done.frame
  have post := Registry.Wipe.device hb io done
  have ret : AtConsoleReturn w e sig b up k c :=
    ⟨sched,before,input.tables.trans (.stable hb.1 done.frame),done.pc,done.sp,init,
      cpu.system system,by rw [cpu.debugctl,ctl],by cases post <;> assumption⟩
  exact ⟨k,c,elapsed,done,ret,NetRun.firstAt ret hb budget
    (done.frame.mono fun _ hp => hp.1) first⟩

end Kernel.Proofs.Direct.RoleLoader.Budget
