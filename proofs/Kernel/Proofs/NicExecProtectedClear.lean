import Kernel.Proofs.NicExecClear
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.LoaderBoundarySegments

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {x : View} {o : StepObs}

private def resetMov := Form.legacyStoreImm32 (.rip 0x4215a8) 0

omit [Kernel.Proofs.NetworkConfig] in
private theorem resetMovGuard (pc : x.pc = 0x209426) : resetMov.guard x := by
  change Inside Workspace (x.pc+10+(0x4215a8#32).signExtend 64) 4
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  direct_guard []

omit [Kernel.Proofs.NetworkConfig] in
private theorem resetMovEffect (pc : x.pc = 0x209426) (q : Sample) :
    resetMov.eval x q = ⟨0x209430,x.regs,x.flags,.store 0x62a9d8 0#32⟩ := by
  change Effect.mk (x.pc+10) x.regs x.flags
    (.store (x.pc+10+(0x4215a8#32).signExtend 64) 0#32) = _
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  rfl

def ClearKeep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a d obs => ClearStep w e sig k a d obs ∧
    d.cpu.ES = a.cpu.ES ∧ d.cpu.RFLAGS = a.cpu.RFLAGS

private theorem resetMovIssued (step : Live.Witness w e sig 0x209426 resetMov i b c o) :
    Registry.PC.protect (ClearKeep w e sig) i b c o := by
  obtain ⟨t,iss,bus,_⟩ := step.issued
  refine ⟨⟨⟨.issue ip209426 step,.inr ⟨step.ip,?_⟩⟩,
    LoaderBoundary.issuedFields step.edge bus iss.raw⟩,?_⟩
  · rw [bus.stores,iss.raw.bus,(Write.log iss.allowed _).1]
    change ((resetMov.eval (view b) (reading e sig resetMov i b)).write.journal.reverse ++ []).reverse = _
    rw [List.append_nil,List.reverse_reverse,resetMovEffect (x := view b) step.ip]
  · unfold Registry.PC.skip
    rw [step.ip]
    decide

theorem clearProtected (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : x.pc = 0x209426) (mt : Matches x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (Registry.PC.protect (ClearKeep w e sig)) 1 i b (fun _ c =>
      Live.Ready w e c ∧ Matches (stoppedView x) (view c) ∧
      Frame (Resume.StableByte w) (stoppedView x).ram c.cpu.external) := by
  have site : Site 0x209426 resetMov := ip209426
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
    have no : Registry.PC.skip a := by unfold Registry.PC.skip; rw [ip]; decide
    obtain ⟨d,z,obs,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (ip.symm ▸ site.bytes.1) ha.precise ha.dma ha.bar go
    exact ⟨_,z,Registry.PC.detour (P := ClearKeep w e sig) trip.trip no
      ⟨.guard ⟨.enter ha trip,.enter trip.trip.delivery⟩,LoaderBoundary.pauseFields (.enter ha trip)⟩
      ⟨.guard ⟨.leave trip,.leave trip.trip.restore⟩,LoaderBoundary.pauseFields (.leave ha trip)⟩,
      ⟨ha.resume trip,matchA.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
      trip.consumes⟩

theorem clearFields (path : Span e sig (Registry.PC.protect (ClearKeep w e sig)) i b j c) :
    c.cpu.ES = b.cpu.ES ∧ c.cpu.RFLAGS = b.cpu.RFLAGS :=
  path.fold (fun _ a => a.cpu.ES = b.cpu.ES ∧ a.cpu.RFLAGS = b.cpu.RFLAGS) ⟨rfl,rfl⟩
    (fun _ _ _ _ old _ h => ⟨h.1.2.1.trans old.1,h.1.2.2.trans old.2⟩)

end Kernel.Proofs.Direct.NicExec
