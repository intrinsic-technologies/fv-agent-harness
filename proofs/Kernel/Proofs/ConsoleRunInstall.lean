import Kernel.Proofs.ConsoleRunInstalled
import Kernel.Proofs.ConsoleRunInstallCheck
import Kernel.Proofs.ConsoleRunCopyTicks
import Kernel.Proofs.AssemblyRun

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Payload
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore EntryRestore.Rep Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ z b a c : PlatformState} {i j k s n count : Nat} {up : Bool} {o : StepObs} {R : Resume.Post}

theorem fromCopy (path : Resume.PlanCost e sig (PC.protect (CopyCheck w e sig)) n i b R) :
    Resume.PlanCost e sig (PC.protect (InstallCheck w e sig)) n i b R :=
  path.map fun _ _ _ _ _ h => ⟨.inl h.1,h.2⟩

theorem throughWipe (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (InstallCheck w e sig)) (stageCost+2048) i b
      (AfterStage w e sig i b up) := by
  apply (fromCopy (toStage he head dma fields)).bind (m := 2048)
  intro j a stage
  exact (stage.wipe he).map fun _ _ _ _ _ h => ⟨.inr h.1,h.2⟩

theorem install (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external) :
    Resume.PlanCost e sig (PC.protect (InstallCheck w e sig)) installCost i b
      (Installed w e sig i b up) := by
  apply (throughWipe he head dma fields).history.bind (m := 9)
  rintro j a ⟨path,_,h⟩
  have regs := clearPlan (sig := sig) (i := j) he h.ready h.pc
  exact (fromCopy (fromRead regs)).weaken fun post => installed path h post

omit [Kernel.Proofs.NetworkConfig] in
theorem installCost_eq : installCost = 2102 := by decide

theorem InstallCheck.paired
    (path : Resume.PlanCost e sig (PC.protect (InstallCheck w e sig)) n i b R)
    (hm : restricted w b.cpu.external) :
    Resume.PlanCost e sig (BootPair.Paired w e sig (PC.framed (InstallCheck w e sig))) n i b
      (fun j c => R j c ∧ restricted w c.cpu.external) := by
  have framed := path.map (Q := PC.framed (InstallCheck w e sig))
    (fun _ _ _ _ _ step => ⟨⟨step.1,step.1.tables⟩,step.2⟩)
  exact BootPair.costPaired framed hm fun step mem =>
    ⟨step.1.1.modelReplay mem,step.1.1.retain mem⟩

theorem InstallCheck.tick (h : InstallCheck w e sig k a c o)
    (replay : BootPair.ModelReplay w e sig k a) : Assembly.Tick w e sig b₀ k a c o :=
  ⟨h.ring,h.control,.live h.tracked,replay,.inl h.tracked.uart⟩

theorem installTicks (he : EnvValid c6iMetalLayout e) (head : Handoff.Entered w e sig s z i b)
    (dma : FlowCert.DmaBacked b.cpu.external)
    (fields : Report.Fields w.deviceMac up count b.cpu.external)
    (hm : restricted w b.cpu.external) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b₀) installCost i b
      (fun j c => Span e sig (BootPair.Paired w e sig (PC.framed (InstallCheck w e sig))) i b j c ∧
        i+installCost ≤ j ∧ Installed w e sig i b up j c ∧ restricted w c.cpu.external) :=
  (InstallCheck.paired (install he head dma fields) hm).history.map
    fun _ _ _ _ _ chk => chk.1.1.1.tick chk.2

theorem Installed.status (h : Installed w e sig i b up j c)
    (pre : OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i up)
    (start : traceWith e sig b₀ i = b) (cov : CoveredPrefix e sig b₀ i)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (BootPair.Paired w e sig (PC.framed (InstallCheck w e sig))) i b j c) :
    OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) j up := by
  apply pre.through start cov dma path (fun _ _ _ _ _ step => step.1.1.1.barFrame)
  apply Report.flagFrame
  refine h.frame.mono fun p hp => ⟨?_,fieldsOutside h.ready.cpu.world _ hp⟩
  rw [Wipe.boot_area]
  unfold Report.NicFields Window at hp
  omega

end Kernel.Proofs.Direct.Console.Payload
