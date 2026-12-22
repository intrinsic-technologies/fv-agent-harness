import Kernel.Proofs.ProcessOutScheduleTrapEffect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule (Locals AtRestore setCurrent)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {v u : Fin 16}

theorem currentWithHigh (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (pc : b.cpu.RIP = 0x201fba) (sp : b.cpu.GPR[4] = 0x123ff20) (saved : Locals v b.cpu.GPR)
    (owned : Schedule.owner b.cpu.external = (slotNum v).setWidth 32) :
    Resume.PlanCost e sig (ProcessOutside.ScheduleProof.Install.TrapTick w e sig) 1 k b (fun _ c =>
      InstallKeep w e b c ∧ DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, AtRestore v (setCurrent b.cpu.external v) y ∧ Trap.Matches y (view c)) := by
  refine Kernel.Proofs.ProcessOutScheduleTrap.Kernel.Proofs.Direct.SlotModel.FaultDispatch.installPausesAt (Trap.handler he) h back seg (pc.symm ▸ Schedule.ip201fba.bytes.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]
    decide
  intro j a _ path ha ba sa keep data caches ma hf clear
  have atSite : a.cpu.RIP = 0x201fba := (show a.cpu.RIP = b.cpu.RIP from ma.pc).trans pc
  have idx : a.cpu.GPR[14] = slotNum v :=
    (congrArg (·[14]) (show a.cpu.GPR = b.cpu.GPR from ma.regs)).trans saved.idx
  have site : Trap.Site a.cpu.RIP RunGuardCold.parkCurrentOp :=
    atSite.symm ▸ Trap.Site.ofSlot Schedule.ip201fba
  obtain ⟨guard,eff⟩ := RunGuardCold.parkCurrentEffect (x := view a) atSite idx
  obtain ⟨c,o,edge,r,post,bc,res,carry⟩ := Trap.ordinary ha ba clear site guard
  rw [eff] at res
  obtain ⟨t,issue,svc⟩ := r.bus
  rw [eff] at issue
  have free := SlotModel.Schedule.Journal.control
    (a := 0x20d1f0) (v := (slotNum v).setWidth 32) (by decide)
  have files : Frame kept a.cpu.external c.cpu.external :=
    PrepCleanup.trapIssueFrame (P := kept) issue r.before.world svc
      (fun _ hp => kept_input hp) free.2
  have before : RunMac.BeforeStore e (raiseSignal (sig j) a) := issue.beforeStore free.1
  have fr : Frame Inputs (setCurrent a.cpu.external v) c.cpu.external := res.ordinary.mem
  have ctrl : RunControl a := ⟨fun _ => site.bytes.1,ha.masked⟩
  have savedA : Locals v a.cpu.GPR := (show a.cpu.GPR = b.cpu.GPR from ma.regs) ▸ saved
  have spA : a.cpu.GPR[4] = 0x123ff20 := by
    rw [show a.cpu.GPR = b.cpu.GPR from ma.regs]
    exact sp
  have out := (ma.apply _).trans res
  have mx : c.cpu.MXCSR = b.cpu.MXCSR :=
    (r.mxcsrOf (fun _ => rfl)).trans (Schedule.trap_pauses_mxcsr path)
  refine ⟨c,o,edge,⟨.inr ⟨.inr ⟨_,r⟩,ctrl⟩,files,before⟩,
    ProcessOutside.ScheduleProof.Install.currentFrame fr,
    ⟨⟨post,bc,r.segments sa,caches.trans r.caches,keep.trans r.kept,
      (data.trans r.data).debugctl⟩,data.trans r.data,mx,
      _,⟨rfl,spA,savedA,rfl,read_back _ _ _ rfl (by decide),?_⟩,out⟩,carry⟩
  unfold Schedule.owner setCurrent
  rw [read_past _ _ _ _ _ (by decide)]
  exact owned

end Kernel.Proofs.Direct.SlotModel.FaultDispatch

set_option maxRecDepth 30000
set_option maxHeartbeats 7500000

copy_replay Kernel.Proofs.ProcessOutScheduleTrap [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.High,
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes.input => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.highInput,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Effect,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect.normal => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.trapNormal,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect.pause => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.trapPause,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallEffect.clean => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.clean,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallTick => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.TrapTick,
  Kernel.Proofs.Direct.RunGuardCold.FaultInstallStep => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.TrapStep,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallCert => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Cert,
  Kernel.Proofs.Direct.RunGuardCold.parkNarrow => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.scan,
  Kernel.Proofs.Direct.RunGuardCold.parkOwnerCall => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.ownerCall,
  Kernel.Proofs.Direct.SlotModel.FaultDispatch.currentPhys => Kernel.Proofs.Direct.SlotModel.FaultDispatch.currentWithHigh
] in Kernel.Proofs.Direct.SlotModel.FaultDispatch.restoreReachedPhys
