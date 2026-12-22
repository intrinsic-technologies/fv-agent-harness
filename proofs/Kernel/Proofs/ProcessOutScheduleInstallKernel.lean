import Kernel.Proofs.ProcessOutScheduleInstallEffect

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open RunGuardCold (parkCurrentOp parkCurrentEffect)
open Schedule (StartDetail StartLog)
open SlotModel.Schedule (AtRestore Locals owner current setCurrent ip201fba)
open SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b : PlatformState} {i : Fin 16}

variable [Kernel.Proofs.NetworkConfig]

theorem writeCurrent (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b)
    (pc : b.cpu.RIP = 0x201fba) (sp : b.cpu.GPR[4] = 0x123ff20)
    (saved : Locals i b.cpu.GPR) (owned : owner b.cpu.external = (slotNum i).setWidth 32) :
    Resume.PlanCost e sig (Tick e sig (StartDetail w e sig)) 1 k b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, AtRestore i (setCurrent b.cpu.external i) y ∧
          Matches y (view c)) := by
  refine Kernel.Proofs.ProcessOutScheduleKernel.Kernel.Proofs.Direct.RunGuardCold.parkInstallIssue StartLog.pause env h s (pc.symm ▸ ip201fba.bytes.1) ?_ ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  · rw [pc]; decide
  intro j a ha sa ka da mt _ _ clear _
  have atSite : a.cpu.RIP = 0x201fba := mt.pc.trans pc
  have idx : a.cpu.GPR[14] = slotNum i := (congrArg (·[14]) mt.regs).trans saved.idx
  have site : SlotModel.Site a.cpu.RIP parkCurrentOp := atSite.symm ▸ ip201fba
  obtain ⟨guard,eff⟩ := parkCurrentEffect (x := view a) atSite idx
  obtain ⟨c,o,edge,tracked,post,res,carry,t,issue,svc⟩ := SlotModel.ordinary ha clear site guard
  have r : SlotModel.Retirement w e sig j a c o parkCurrentOp :=
    ⟨ha,sa.segments,clear,site,guard,tracked,t,issue,svc⟩
  rw [eff] at issue res
  have free := SlotModel.Schedule.Journal.control
    (a := 0x20d1f0) (v := (slotNum i).setWidth 32) (by decide)
  have kept := SlotModel.SysTransition.issueFrame issue ha.world svc
    (fun _ hp => Registry.PC.Journal.kept_input hp) free.2
  have fr : Frame Inputs (setCurrent a.cpu.external i) c.cpu.external := res.mem
  have mem : Frame Inputs (setCurrent b.cpu.external i) c.cpu.external :=
    (mt.mem.storeBoth 0x20d1f0 ((slotNum i).setWidth 32)).trans fr
  refine ⟨c,o,edge,⟨.kernel (.inr ⟨_,r⟩),⟨⟨fun _ => site.bytes.1,ha.masked⟩,
    ?_,kept.mono (fun _ hp => .inl hp),kept.mono (fun _ hp => .inr hp),?_⟩⟩,
    currentFrame fr,
    ⟨post,r.kernel sa,ka.trans r.kept,da.trans r.data,
      ⟨0x201fc1,b.cpu.GPR,b.cpu.RFLAGS,setCurrent b.cpu.external i⟩,
      ⟨rfl,sp,saved,rfl,read_back _ _ _ rfl (by decide),?_⟩,
      ⟨res.pc,res.regs.trans mt.regs,res.flags.trans mt.flags,mem⟩⟩,carry⟩
  · rw [issue.log]
    exact free.1
  · rw [r.mxcsrOf (fun _ => rfl)]
    exact id
  · unfold owner setCurrent
    rw [read_past _ _ _ _ _ (by decide)]
    exact owned

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install

set_option maxRecDepth 30000
set_option maxHeartbeats 6500000

copy_replay Kernel.Proofs.ProcessOutScheduleKernel [
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallCert => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Cert,
  Kernel.Proofs.Direct.RunGuardCold.parkNarrow => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.scan,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallEffect => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Effect,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallTick => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.Tick,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallEffect.pause => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.pause,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallEffect.clean => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.clean,
  Kernel.Proofs.Direct.RunGuardCold.parkSaveEffect => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.save,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallTick.follow => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.follow,
  Kernel.Proofs.Direct.RunGuardCold.ParkInstallTick.followScan => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.followScan,
  Kernel.Proofs.Direct.RunGuardCold.parkOwnerCall => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.ownerCall,
  Kernel.Proofs.Direct.RunGuardCold.parkSelfOwner => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.selfOwner,
  Kernel.Proofs.Direct.RunGuardCold.parkWriteCurrent => Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Install.writeCurrent
] in Kernel.Proofs.Direct.ProcessSwitch.install
