import Kernel.Proofs.ProcessRunExecReady
import Kernel.Proofs.FlowCertAssemblyResourceVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

open Assembly.Slice (UserResources)
open SlotModel.SysTransition (OutsideCall)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x : PlatformState} {j k n cost : Nat} {i : Fin 16} {ip : Addr}

theorem ExecPick.records (p : ExecPick w e sig b j n i ip cost k x) :
    Frame (fun q => FsRun.Records q ∧ OutsideCall i q)
      (traceWith e sig b j).cpu.external x.cpu.external := by
  obtain ⟨_,_,v,_⟩ := p.post
  apply v.frame.mono
  intro q hq
  refine ⟨⟨hq.2,fun win => ?_⟩,hq.1.input⟩
  have r := hq.1
  unfold FsRun.Records at r
  unfold Window at win
  omega

theorem ExecPick.resources (p : ExecPick w e sig b j n i ip cost k x) : UserResources w x := by
  have fr := p.records
  obtain ⟨_,_,v,_⟩ := p.post
  have h := p.caller.resources
  have hb := p.entry.boot
  have start := BootLayout.resourceIssued h.io h.dma v.issued
  apply h.keep (h.tables.of_present (fr.mono fun _ hq => ⟨hq.records,hq.call i⟩)
    v.result.selected.ready.present) (BootLayout.resourcePidSpan hb.1 start.1 start.2 v.history)
  exact fr.mono fun _ hq => ⟨hq.records,hq.call i⟩

theorem ExecPick.answer (p : ExecPick w e sig b j n i ip cost k x) (positive : 0 < cost) :
    AnswerReady w e sig b (UserResources w) i 0xfffffffffffffff3 k x :=
  p.ready positive p.resources

end Kernel.Proofs.Direct.RunGuardCold
