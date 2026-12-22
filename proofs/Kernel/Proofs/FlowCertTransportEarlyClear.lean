import Kernel.Proofs.FlowCertTransportEarlyReset
import Kernel.Proofs.ColdGuardPagingNicShutdownPC

namespace Kernel.Proofs.Direct.NetRun.Early
open NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {x : View} {o : StepObs}

def resetMov := Form.legacyStoreImm32 (.rip 0x4215a8) 0

theorem resetMovGuard (pc : x.pc = 0x209426) : resetMov.guard x := by
  change Inside Workspace (x.pc+10+(0x4215a8#32).signExtend 64) 4
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  direct_guard []

theorem resetMovEffect (pc : x.pc = 0x209426) (q : Sample) :
    resetMov.eval x q = ⟨0x209430,x.regs,x.flags,.store 0x62a9d8 0#32⟩ := by
  change Effect.mk (x.pc+10) x.regs x.flags
    (.store (x.pc+10+(0x4215a8#32).signExtend 64) 0#32) = _
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  rfl

variable [Kernel.Proofs.NetworkConfig]

theorem resetMovIssued (step : Live.Witness w e sig 0x209426 resetMov i b c o) :
    Kept (ClearKeep w e sig) i b c o := by
  have site : Direct.Site 0x209426 resetMov := ip209426
  have pc : (view b).pc = 0x209426 := step.ip
  have res := step.resultFrom site (Matches.refl (view b)) (resetMovGuard pc)
  rw [resetMovEffect pc] at res
  have frame : Frame BudgetBytes b.cpu.external c.cpu.external := by
    intro p hp
    have avoid := Journal.avoid (v := 0#32) (a := 0x62a9d8) (by unfold BudgetSep; decide)
    exact (res.mem p (BudgetBytes.input hp)).trans
      (SlotModel.SysTransition.journalFrame (P := BudgetBytes) b.cpu.external avoid p hp)
  have no : OutsideEntry b.cpu.RIP := by rw [step.ip]; unfold OutsideEntry; decide
  obtain ⟨t,iss,bus,_⟩ := step.issued
  refine ⟨⟨⟨⟨.issue ip209426 step,.inr ⟨step.ip,?_⟩⟩,
    LoaderBoundary.issuedFields step.edge bus iss.raw⟩,no.1⟩,no.2,frame⟩
  · rw [bus.stores,iss.raw.bus,(Write.log iss.allowed _).1]
    change ((resetMov.eval (view b) (reading e sig resetMov i b)).write.journal.reverse ++ []).reverse = _
    rw [List.append_nil,List.reverse_reverse,resetMovEffect (x := view b) step.ip]

theorem clearKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : x.pc = 0x209426) (mt : Matches x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (Kept (ClearKeep w e sig)) 1 i b (fun _ c =>
      Live.Ready w e c ∧ Matches (stoppedView x) (view c) ∧
      Frame (Resume.StableByte w) (stoppedView x).ram c.cpu.external) := by
  have site : Direct.Site 0x209426 resetMov := ip209426
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Live.Ready w e a ∧ Matches x (view a) ∧
      Frame (Resume.StableByte w) x.ram a.cpu.external) ⟨h,mt,fr⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,matchA,stable⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨z,obs,step,post,carry⟩ :=
      Live.measure ha site (matchA.pc.trans pc) (resetMovGuard (matchA.pc.trans pc)) clear
    have next := step.resultFrom site matchA (resetMovGuard pc)
    have frame := stableResult site step matchA (resetMovGuard pc) stable
    rw [resetMovEffect pc] at next frame
    exact ⟨z,obs,step.edge,resetMovIssued step,⟨post,next,frame⟩,carry⟩
  · rintro k a _ _ ⟨ha,matchA,stable⟩ go
    have ip : a.cpu.RIP = 0x209426 := matchA.pc.trans pc
    have no : OutsideEntry a.cpu.RIP := by rw [ip]; unfold OutsideEntry; decide
    obtain ⟨d,z,obs,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (ip.symm ▸ site.bytes.1) ha.precise ha.dma ha.bar go
    exact ⟨_,z,Kept.detour (P := ClearKeep w e sig) ha trip no
      ⟨.guard ⟨.enter ha trip,.enter trip.trip.delivery⟩,LoaderBoundary.pauseFields (.enter ha trip)⟩
      ⟨.guard ⟨.leave trip,.leave trip.trip.restore⟩,LoaderBoundary.pauseFields (.leave ha trip)⟩,
      ⟨ha.resume trip,matchA.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
      trip.consumes⟩

end Kernel.Proofs.Direct.NetRun.Early
