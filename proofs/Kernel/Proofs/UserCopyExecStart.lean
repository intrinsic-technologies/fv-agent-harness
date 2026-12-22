import Kernel.Proofs.UserCopyExecDispatch
import Kernel.Proofs.AssemblyExecFramedLookup

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

copy_replay Kernel.Proofs.CopyExecStart [
  Kernel.Proofs.Direct.NetRun.Pid.Checked => Kernel.Proofs.Direct.CopyGuard.Fs.Mark,
  Kernel.Proofs.Direct.NetRun.Pid.stamp => Kernel.Proofs.Direct.CopyGuard.Fs.stamp,
  Kernel.Proofs.Direct.SlotModel.SysTransition.Driver.Framed.Safe.Proof => Kernel.Proofs.Direct.CopyGuard.Fs.Proof
] in
  Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed.exec_branch
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartFramed.toResolveExec
  Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartFramed.toResolveUser

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Assembly.Slice (ExecClosed)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh number popped_keep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {s : TraceStates}
  {b a : PlatformState} {j k : Nat} {i : Fin 16} {ip : Addr} {x u : View}

theorem execBegins {y : View} (o : Origin s j i ip x) (nr : regRax (s j).cpu = 23)
    (f : Fresh i x y) : CopyGuard.Dispatch.Begins 21 y (ExecRoute i x) := by
  have num := (f.user _ o.regs).1.trans nr
  have route : CopyGuard.Dispatch.Route 0x2082af 0x208464 (number y) 10 :=
    num.symm ▸ CopyGuard.Dispatch.routeExecve
  apply CopyGuard.Dispatch.Begins.bind (k := 2)
    (CopyGuard.Dispatch.select f.toCaller (by rw [num]; decide) route)
  intro z h
  apply (CopyGuard.Dispatch.tail208464 h.pc (h.toArgs.toHeld.stack f.toCaller)).weaken
  rintro u ⟨pc,regs,mem,_⟩
  obtain ⟨_,first,second,third,_⟩ := f.arguments
  refine ⟨pc,?_,?_,?_,y,f,regs ▸ h.toArgs.restored,mem.trans h.mem⟩
  · rw [regs]
    exact (popped_keep z 6 (by decide) (by decide)).trans (h.first.trans first)
  · rw [regs]
    exact (popped_keep z 2 (by decide) (by decide)).trans (h.second.trans second)
  · rw [regs]
    exact (popped_keep z 1 (by decide) (by decide)).trans (h.third.trans third)

theorem resolveSetupU (o : Origin s j i ip x) (cap : ¬ ExecClosed i s j)
    (route : ExecRoute i x u) :
    CopyGuard.Fs.Proof 27 u (AtResolveUser u.regs u.ram) := by
  apply AvoidCert.bind (k := 17)
    (Kernel.Proofs.CopyExecStart.Kernel.Proofs.Direct.SlotModel.ProcessRun.DenyFramed.exec_branch route o)
  rintro y ⟨pc,h⟩
  have yes : field (s j) i lm.procFsCapOff ≠ 0 := cap
  rw [ite_eq_right yes] at pc
  apply AvoidCert.bind (k := 12)
    (Kernel.Proofs.CopyExecStart.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartFramed.toResolveExec pc h)
  intro z setup
  exact Kernel.Proofs.CopyExecStart.Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre.StartFramed.toResolveUser setup

theorem resolveStartPlanU (he : EnvValid c6iMetalLayout e)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (back : FlowCert.DmaBacked a.cpu.external) (nr : regRax (traceWith e sig b j).cpu = 23)
    (cap : ¬ ExecClosed i (traceWith e sig b) j) :
    Resume.PlanCost e sig (CopyGuard.WithBoundary e sig b (SysTransition.Driver.Framed.Step w e sig))
      210 k a (fun l c =>
      CopyGuard.Active (traceWith e sig b) i l ∧
      Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ u z, ExecRoute i (view a) u ∧ u.regs[7] = entryAddr i ∧
        memLoad u.ram 0x123ff18 64 = 0x200cae ∧ AtResolveUser u.regs u.ram z ∧
        Direct.Matches z (view c) ∧ Frame (Resume.StableByte w) z.ram c.cpu.external) := by
  have run := CopyGuard.Dispatch.Stable.dispatch (n := 21) (R := fun _ => ExecRoute i (view a))
    ent he (fun f => execBegins ent.origin nr f)
  have path := run.map (Q := CopyGuard.WithBoundary e sig b (SysTransition.Driver.Framed.Step w e sig))
    fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2⟩
  apply path.history.bind (m := 27)
  rintro l c ⟨span,_,active,sel,_,_,u,⟨_,_,route⟩,mt,fr⟩
  obtain ⟨cov,actual,_⟩ := span.traced ent.state ent.covered
  have hist := span.map (Q := SysTransition.Driver.Framed.Step w e sig) fun _ _ _ _ _ hit => hit.1
  have dma := SysTransition.History.Step.dmaBacked (SysTransition.Driver.Framed.Step.path hist) back
  have next := SysTransition.Driver.Framed.followStableU (k := l) (sig := sig) he sel dma
    (resolveSetupU ent.origin cap route) mt fr
  have tail := CopyGuard.onTraceKeep (P := SysTransition.Driver.Framed.Step w e sig) next
    actual cov active (fun hit => hit.1.1.1.request.kernel.priv.1)
  apply tail.weaken
  rintro _ _ ⟨live,ready,checked,_,_,z,start,same,stable⟩
  obtain ⟨caller,ret⟩ := routeCaller route
  exact ⟨live,ready,checked.aperture,u,z,route,caller,ret,start,same,stable⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
