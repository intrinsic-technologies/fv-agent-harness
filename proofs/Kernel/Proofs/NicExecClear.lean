import Kernel.Proofs.NicExecFailure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat} {x y : View} {o : StepObs}

def ClearStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Quiet w e sig k a c o ∧
    (SafeJournal (storesAt e (raiseSignal (sig k) a)) ∨
      (a.cpu.RIP = 0x209426 ∧ storesAt e (raiseSignal (sig k) a) =
        (Write.store 0x62a9d8 0#32).journal))

theorem ClearStep.guard (h : Guarded w e sig i b c o) : ClearStep w e sig i b c o :=
  ⟨h.1,.inl h.2⟩

private def clearOp := Form.legacyStoreImm32 (.rip 0x4215a8) 0

omit [Kernel.Proofs.NetworkConfig] in
private theorem clearSite : Site 0x209426 clearOp := ip209426

omit [Kernel.Proofs.NetworkConfig] in
private theorem clearGuard (pc : x.pc = 0x209426) : clearOp.guard x := by
  change Inside Workspace (x.pc+10+(0x4215a8#32).signExtend 64) 4
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  direct_guard []

omit [Kernel.Proofs.NetworkConfig] in
private theorem clearEval (pc : x.pc = 0x209426) (q : Sample) :
    clearOp.eval x q = ⟨0x209430,x.regs,x.flags,.store 0x62a9d8 0#32⟩ := by
  change Effect.mk (x.pc+10) x.regs x.flags
    (.store (x.pc+10+(0x4215a8#32).signExtend 64) 0#32) = _
  rw [pc,show (0x209426 : Addr)+10+(0x4215a8#32).signExtend 64 = 0x62a9d8 by decide +kernel]
  rfl

private theorem clearIssued (pc : x.pc = 0x209426) (mt : Matches x (view b))
    (step : Live.Witness w e sig 0x209426 clearOp i b c o) :
    ClearStep w e sig i b c o := by
  refine ⟨.issue clearSite step,.inr ⟨mt.pc.trans pc,?_⟩⟩
  obtain ⟨t,issued,bus,_⟩ := step.issued
  rw [bus.stores,issued.raw.bus,(Write.log issued.allowed _).1]
  change ((clearOp.eval (view b) (reading e sig clearOp i b)).write.journal.reverse ++ []).reverse = _
  rw [List.append_nil,List.reverse_reverse,(clearSite.stable mt (clearGuard pc)).2,clearEval pc]

theorem clearPlan (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (pc : x.pc = 0x209426) (mt : Matches x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external) :
    Resume.PlanCost e sig (ClearStep w e sig) 1 i b (fun _ c =>
      Live.Ready w e c ∧ Matches (stoppedView x) (view c) ∧
      Frame (Resume.StableByte w) (stoppedView x).ram c.cpu.external) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Live.Ready w e a ∧ Matches x (view a) ∧
      Frame (Resume.StableByte w) x.ram a.cpu.external) ⟨h,mt,fr⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,matchA,stable⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨z,obs,step,post,carry⟩ :=
      Live.measure ha clearSite (matchA.pc.trans pc) (clearGuard (matchA.pc.trans pc)) clear
    have next := step.resultFrom clearSite matchA (clearGuard pc)
    have frame := stableResult clearSite step matchA (clearGuard pc) stable
    rw [clearEval pc] at next frame
    exact ⟨z,obs,step.edge,clearIssued pc matchA step,⟨post,next,frame⟩,carry⟩
  · rintro k a _ _ ⟨ha,matchA,stable⟩ go
    have ip : a.cpu.RIP = 0x209426 := matchA.pc.trans pc
    obtain ⟨d,z,obs,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (ip.symm ▸ clearSite.bytes.1) ha.precise ha.dma ha.bar go
    exact ⟨_,z,trip.trip.detour
      (ClearStep.guard ⟨.enter ha trip,.enter trip.trip.delivery⟩)
      (ClearStep.guard ⟨.leave trip,.leave trip.trip.restore⟩),
      ⟨ha.resume trip,matchA.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
      trip.consumes⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem toClear (pc : x.pc = 0x208ed0) (sp : x.regs[4] = 0x123fe90)
    (down : memLoad x.ram 0x62a9d8 32 = 0) :
    GuardCert (failureCount x + 4) x (fun z => ∃ y, Failure x y ∧ StopPushed y z) :=
  (offlineCall pc sp down).bind fun y h =>
    (stopSave h.pc h.sp h.arg h.read).weaken fun _ out => ⟨y,h,out⟩

end Kernel.Proofs.Direct.NicExec
