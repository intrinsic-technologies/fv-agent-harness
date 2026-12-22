import Kernel.Proofs.ProcessFilesReply
import Kernel.Proofs.VisitDescriptorPipe2PhysicalAnswer

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (HistKept RepliedW)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

theorem wideReady (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (app : ProcessView.Files.Applied (traceWith e sig b) j t)
    (le : t ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3)
    (rp : RepliedW w e sig b j i ip t (traceWith e sig b t))
    (nb : (view (traceWith e sig b t)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : j+1+1 ≤ t) : FileAnswer w e sig b i j l := by
  have cov : CoveredPrefix e sig b t := by
    obtain ⟨k,a,_,src,body,_⟩ := rp.route
    exact (body.traced src.state src.covered).1
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan := RunGuardCold.Fresh.DescriptorPhysical.answerPhysF (cost := 1)
    call.env ent.here ent.src chk call rp long nb
  obtain ⟨m,d,span,bound,_,elapsed,⟨pick,res⟩,_⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl cov (fun h => h.1.1.kernel.priv.1) le user
  refine ⟨t,m,d,by omega,bound,app,?_,pick.post.answer,pick.ready (by decide) res⟩
  have hist := span.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
    fun _ _ _ _ _ s => SlotModel.FsRun.FamilyFiles.VisitStatPath.leafHistoryF s
  have steps := hist.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ s => s.1.kernel
  refine SlotModel.ProcessRun.fork_low_reads call.env rp.ready.world steps ?_ i
  exact hist.fold (fun _ y => Frame BootPT.area (traceWith e sig b t).cpu.external y.cpu.external)
    (Frame.refl _) (fun _ _ _ _ old _ hit =>
      old.trans (hit.1.frame.mono fun _ hp => .inl (.inr hp)))

end Kernel.Proofs.Direct.ProcessFiles
