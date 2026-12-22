import Kernel.Proofs.FlowCertTransportEarlyLaunchInstall
import Kernel.Proofs.RunGuardLaunch
import Kernel.Proofs.FlowCertTransportEarlySafe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early.Launch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry Kernel.Spec.Elf
open Kernel.Proofs.Direct.RunGuardCold
open DenialVisit (PassiveBytes)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 640000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b a c : PlatformState} {k i j n : Nat} {o : StepObs} {ip sp : Addr}

def LaunchTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => ParkInstallTick e sig (Schedule.StartDetail w e sig) k x y o ∨
    ReturnLog.Fresh PassiveBytes w e sig k x y o

theorem LaunchTick.kept (hw : valid w) (step : LaunchTick w e sig k a c o) :
    Kept (Registry.FirstStep w e sig) k a c o := by
  rcases step with start | last
  · exact ⟨⟨.inl start.1,start.1.2⟩,start.2.rx,
      start.2.accounts.mono fun _ hp => .inr (.inr (.inl hp))⟩
  have entry := last.record
  have ret : Registry.PC.Journal.Controlled w e sig k a c o :=
    ⟨⟨entry.1.1.checked,entry.1.2.safe⟩,entry.1.2.control⟩
  refine ⟨⟨.inr ret,entry.2⟩,?_,?_⟩
  all_goals rcases last with body | final
  · exact body.rx
  · exact final.2.rx
  · exact body.frame.mono fun _ hp => .inr (.inr (.inr (.inr (.inl hp))))
  · exact final.2.stable.mono fun _ hp => Inputs.stable hw (BudgetBytes.input hp)

def ServiceEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a : PlatformState) : Resume.Post := fun j c =>
  ∃ i x, Span e sig (ParkInstallTick e sig (Schedule.StartDetail w e sig)) k a i x ∧
    SlotModel.Schedule.Startup w e (bump (elfEntry w.elfService)) 0x103feffc0 a x ∧
    ReturnLog.TransferVisit w e sig 0 0x2071e4 (bump (elfEntry w.elfService)) 0x103feffc0 i x j c

theorem launchPlan (hb : Booted pin w e b) (ret : AtConsoleReturn w e sig b up k a) :
    Resume.PlanCost e sig (LaunchTick w e sig) 243 k a (ServiceEntry w e sig k a) := by
  have init := ret.initial
  have h := ret.sched
  have branch : Schedule.Installed a.cpu.external (some 0) := (h.service.memory.image.slots 0).supervisor
  have scan := installService (k := k) (sig := sig) hb.2.1 h.ready h.kernel ret.pc ret.rsp
    init.counters init.run (init.context .service) branch
  refine (scan.history.map (Q := LaunchTick w e sig) (fun _ _ _ _ _ t => .inl t)).bind
    (m := 157) ?_
  rintro i x ⟨path,_,start,_⟩
  have ready := h.started (path.map fun _ _ _ _ _ t => ⟨t.1.1.1.toStartCheck,t.1.2⟩) start
  have mem := ready.service.memory
  have sel : SlotModel.Selected w e 0 x :=
    ⟨start.ready,start.kernel,start.system ret.system,mem.image,start.root,
      mem.slot start.ready.toBoundary,by rw [start.debugctl,ret.debug]⟩
  have r := start.atRestore
  have lo := RoleLoader.Role.entryLow .service (w := w) hb.1
  have cert := Registry.PC.PhysicalJournal.Checked.SlotModel.Schedule.initial_return
    (x := view x) r.pc r.saved.off r.saved.tf r.sp start.outer start.context lo (by decide)
  have last := ReturnLog.freshPlan (sig := sig) (k := i) (ret := 0x2071e4)
    (sp := 0x103feffc0) (P := PassiveBytes) hb.2.1 sel start.ordinary lo
    (fun _ hp => hp.input) (ReturnLog.ofOther cert)
  apply (last.map (Q := LaunchTick w e sig) (fun _ _ _ _ _ t => .inr t)).weaken
  exact fun visit => ⟨i,x,path,start,visit⟩

theorem ServiceEntry.user (entry : ServiceEntry w e sig k a j c) : c.cpu.CPL = 3 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,out,_⟩ := entry
  exact out.entered.source.slot.user.cpl

end Kernel.Proofs.Direct.NetRun.Early.Launch
