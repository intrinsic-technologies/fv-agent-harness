import Kernel.Proofs.NicExecDirectionJoin
import Kernel.Proofs.NicExecPostRx
import Kernel.Proofs.NicExecEnterRoles
import Kernel.Proofs.NicAdminOnlineJump
import Kernel.Proofs.RunServiceHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs}

theorem onlineBranch (he : EnvValid c6iMetalLayout e) (live : Live.Ready w e x)
    (pc : x.cpu.RIP = 0x209411) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 1 i x
      (fun _ y => StringStep x y ∧ Live.Ready w e y ∧ y.cpu.RIP = 0x208ed0 ∧
        y.cpu.GPR = x.cpu.GPR ∧ Frame (Resume.StableByte w) x.cpu.external y.cpu.external) := by
  have cert := checkedOne (NicAdmin.onlineJump (x := view x) pc)
    (show (view x).pc ≠ KernelLinkMap.pinned.execCloexecPc by
      change x.cpu.RIP ≠ _
      rw [pc]; decide)
  have keep : PC.Guard 1 (view x) (LoaderBoundary.KeepsDirection (view x)
      (fun y => y = {view x with pc := 0x208ed0})) :=
    cert.weaken (fun y eq => ⟨eq,by subst y; rfl⟩)
  apply (StringStep.guarded he live keep).weaken
  rintro _ _ ⟨fields,ready,_,rfl,mt,frame⟩
  exact ⟨fields,ready,mt.pc,mt.regs,frame⟩

theorem publishedReport (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (tx : EgressRun.BeforeTx e sig b i x) (live : Live.Ready w e x)
    (pc : x.cpu.RIP = 0x209411) (sp : x.cpu.GPR[4] = 0x123fe90)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (saved : Saved r x.cpu.external) (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 6 i x
      (fun j y => StringStep x y ∧ AtReport w e sig b x r true 5 j y) := by
  refine (onlineBranch (i := i) (sig := sig) he live pc).history.bind (m := 5) ?_
  rintro k a ⟨path,_,df,ready,ip,regs,frame⟩
  have quiet : Span e sig (Quiet w e sig) i x k a := path.map fun _ _ _ _ _ q => q.1.1
  have flag : ramReadU32 a.cpu.external MacLog.flag = ramReadU32 x.cpu.external MacLog.flag :=
    MacLog.flag_frame (fun t => frame _ (Inputs.stable hb.1 (.inl (.inl (MacLog.flag_bss t)))))
  have state := status.through tx.state tx.cover live.dma quiet
    (fun _ _ _ _ _ q => Console.quiet_bar q) flag
  have pre := tx.span hb (quiet.map fun _ _ _ _ _ q => q.noTx)
  have stack := saved.frame (frame.mono fun _ hp => (reportKept hb.1 (.inl hp)).1.1)
  have count : memLoad a.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 := by
    apply frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact Inputs.stable hb.1 (by unfold Inputs Workspace; omega)
  apply (reportOnlinePC he hb pre ready ip (by rw [regs,sp]) state stack
    (by rw [count]; exact bound)).weaken
  rintro j y ⟨step,out⟩
  exact ⟨df.trans step,out.live,out.pc,out.sp,out.ret,out.code,out.count,out.status,
    out.before,out.saved,(frame.mono fun _ hp => hp.1).trans out.frame⟩

theorem initializedReport (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (init : RunService.Initialized e sig b i x) (mac : EgressRun.Adopted w e sig b i)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x209411) (sp : x.cpu.GPR[4] = 0x123fe90)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (saved : Saved r x.cpu.external) (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 6 i x (fun j y =>
      StringStep x y ∧ AtReport w e sig b x r true 5 j y ∧
      RunService.Initialized e sig b j y ∧ NicBar.RxHistory w e sig b i x j y) := by
  apply (publishedReport he hb init.tx live pc sp status saved bound).history.weaken
  rintro j y ⟨path,_,df,out⟩
  have quiet : Span e sig (Quiet w e sig) i x j y := path.map fun _ _ _ _ _ q => q.1.1
  refine ⟨df,out,init.quiet hb quiet,?_⟩
  exact path.fold (NicBar.RxHistory w e sig b i x)
    ⟨init.tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge q => Queue.historyGuard prev hb edge q.1)

end Kernel.Proofs.Direct.NicExec
