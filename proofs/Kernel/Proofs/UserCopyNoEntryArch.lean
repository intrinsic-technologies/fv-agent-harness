import Kernel.Proofs.UserCopyNoEntrySimple
import Kernel.Proofs.SlotArchQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.VisitProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {k : Nat} {o : StepObs} {pc ret : Addr} {P : Check}

open Kernel.Proofs.Direct.CopyGuard (NoEntry WithNoEntry)

theorem start_issue_without_copy {P : Check}
    (pause : ∀ {j x y r}, SlotModel.KernelInterruption w e sig j x y r → RunControl x → P j x y r)
    {R : Resume.Post}
    (env : EnvValid c6iMetalLayout e) (h : SlotModel.Ready w e b) (state : SlotModel.KernelState b)
    (text : inText b.cpu.RIP) (skip : Registry.PC.skip b)
    (other : NoEntry b.cpu.RIP)
    (step : ∀ {j a}, SlotModel.Ready w e a → SlotModel.KernelState a → SlotModel.Kept b a →
      SlotModel.DataKept b a → Matches (view b) (view a) → a.cpu.MXCSR = b.cpu.MXCSR →
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external →
      ¬ Resume.Pending (raiseSignal (sig j) a) →
      ∃ c o, Edge e sig j a c o ∧ P j a c o ∧ Frame BudgetBytes a.cpu.external c.cpu.external ∧
        R (j+1) c ∧ Resume.Carries sig j a c) :
    Resume.PlanCost e sig (WithNoEntry (Audited P)) 1 k b R := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
      SlotModel.DataKept b a ∧ Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,state,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,edge,check,counts,post,carry⟩ := step ha sa keep data mt mx fr clear
    exact ⟨c,o,edge,⟨⟨⟨check,fun eq => skip (mt.pc.symm.trans eq)⟩,
      fun eq => other.1 (mt.pc.symm.trans eq),counts⟩,
      by have eq : a.cpu.RIP = b.cpu.RIP := mt.pc; rw [eq]; exact other⟩,post,carry⟩
  · rintro j a _ _ ⟨ha,sa,keep,data,mt,mx,fr⟩ go
    have ip : a.cpu.RIP = b.cpu.RIP := mt.pc
    have no : Registry.PC.skip a := fun eq => skip (ip.symm.trans eq)
    obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler env ha sa.segments (ip.symm ▸ text) go
    obtain ⟨kept,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
    have fp : c.cpu.MXCSR = a.cpu.MXCSR := p.trip.restore.resumes.2.2.2.2.1.2.2.1
    have before : RunControl a := ⟨fun _ => ip.symm ▸ text,ha.masked⟩
    have suspended : Registry.PC.skip d ∧ NoEntry d.cpu.RIP := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      unfold NoEntry
      decide
    exact ⟨_,c,p.trip.detour
      ⟨pauseStep (.enter p) h.world (pause (.enter p) before) no
        (fun eq => other.1 (ip.symm.trans eq)),ip.symm ▸ other⟩
      ⟨pauseStep (.leave p) h.world (pause (.leave p) (Registry.PC.Journal.entered p))
        suspended.1 suspended.2.1,suspended.2⟩,
      ⟨p.ready,p.kernel sa,keep.trans kept,data.trans p.data,mt.trans res,fp.trans mx,
        fr.trans p.trip.restore.frame⟩,p.consumes⟩

end Kernel.Proofs.Direct.NetRun.VisitProof

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {gs : Bool} {v : Addr}

open Kernel.Proofs.Direct.CopyGuard (WithNoEntry NoEntry)
theorem startBaseNoCopy (based : BasedSegments gs v) (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu) :
    Resume.PlanCost e sig (WithNoEntry (NetRun.Audited (BaseStep w e sig))) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine NetRun.VisitProof.start_issue_without_copy (P := BaseStep w e sig) (fun p ctl => ⟨StartLog.pause p ctl,.inl p⟩)
    env h s loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · unfold NoEntry
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  intro j a ha sa keep data mt mx fr clear
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have sz := sa.raise (sig j)
  have rz : Matches (view a) (view z) := by
    unfold z
    rw [view_raise]
    exact .refl _
  have mz := mt.trans rz
  have same := data.trans (SlotModel.DataKept.raise a (sig j))
  have atZ := loc.transfer mz
  have svc := atZ.service hz clear
  have p := basePostAny based sz hz clear (ord.transfer same.ds same.es same.fs same.gs) svc
  have cpu := hz.cpuInput clear
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc p.ready
    (base_effect cpu gs v).2.2.2.2.1 (by cases gs <;> rfl) (by cases gs <;> rfl)
    (atZ.uniform cpu hz.vmx).1 (atZ.reexec hz clear)
  have setup := Setup.prepend (sig j) p.toSetup keep data mt mx fr
  exact ⟨_,_,svc.exactStep,⟨⟨⟨check,.base ctl (loc.transfer mt)⟩,
    .write ctl (loc.transfer mt).site.encoded.1 (p.mxcsr.trans (raise_mxcsr a (sig j)))⟩,.inr ctl⟩,
    ctl.frame.mono (fun _ hp => (Inputs.stable ha.world (NetRun.BudgetBytes.input hp)).2),
    p.transfer setup same mz.pc,carry⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.CopyGuard
open Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

copy_row_replay [
  Kernel.Proofs.Direct.Schedule.startBaseAudited => Kernel.Proofs.Direct.Schedule.startBaseNoCopy
] in Kernel.Proofs.Direct.RunGuardCold.SysArch.archQueue

theorem archQueue : QueueRow (fun r _ _ _ => r = 21) AnswerStop :=
  @queueOf inferInstance (fun r _ _ _ => r = 21) AnswerStop
    (@Kernel.Proofs.CopyFree.Kernel.Proofs.Direct.RunGuardCold.SysArch.archQueue inferInstance)

end Kernel.Proofs.Direct.CopyGuard
