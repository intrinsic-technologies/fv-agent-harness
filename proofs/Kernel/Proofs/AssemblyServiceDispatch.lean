import Kernel.Proofs.AssemblyServiceCut
import Kernel.Proofs.ScheduleRunParkService
import Kernel.Proofs.ScheduleRunParkFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open ProcessRun (field lm field_load role_workspace RoleBytes boot_now)
open SlotModel.SysTransition (procWord)
open SlotModel.Schedule (roundSlot)
open SlotModel.Kill (stateWord pidWord parentWord role_words)
open RunGuardCold (ParkEntry ParkHandler ParkOutside ParkCarry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a : PlatformState} {start k j first n : Nat} {u : Option (Fin 16)}
  {ret : Addr} {idle flag : Bool} {H : Invariant}

def WaitSlotAt (i : Fin 16) (a : PlatformState) : Prop :=
  i ≠ 0 ∨ (pidWord a.cpu.external i = 1 ∧
    ∀ v : Fin 16, stateWord a.cpu.external v ≠ 0 → parentWord a.cpu.external v ≠ 1)

theorem retryRoles (p : ParkHandler w e sig b u ret idle first n flag k x j a) :
    Frame RoleBytes x.cpu.external a.cpu.external := by
  apply p.outside.mono
  intro q hq
  apply ParkOutside.dispatch
  refine ⟨.inl (role_workspace hq),?_⟩
  obtain ⟨v,hv⟩ := hq
  unfold Window at hv ⊢
  omega

theorem retryServicePid (p : ParkEntry w e sig b u ret idle first n flag k x)
    (zero : roundSlot first n = 0) : pidWord x.cpu.external 0 = 1 := by
  have blocked := p.blocked
  rw [zero] at blocked
  have live : Transport.live lm (traceWith e sig b k) 0 := by
    rw [p.facts.actual]
    exact .inr (UInt32.toBitVec_inj.mp
      ((field_load x 0 (off := 688) (by decide)).symm.trans blocked))
  have idEq := (boot_now (p.facts.common.roles.boot 0 live (by decide)).1).pid
  rw [p.facts.actual] at idEq
  exact (field_load x 0 (off := 692) (by decide)).trans (congrArg UInt32.toBitVec idEq)

theorem ServiceCut.waitAt (prior : ServiceCut (traceWith e sig b) k)
    (p : ParkHandler w e sig b u ret idle first n flag k x j a) :
    WaitSlotAt (roundSlot first n) a := by
  by_cases zero : roundSlot first n = 0
  · have parent := prior.parent
    rw [p.entry.facts.actual] at parent
    have frame := retryRoles p
    rw [zero]
    exact .inr ⟨(role_words frame 0).2.1.trans (retryServicePid p.entry zero),
      (parent.frame frame).none⟩
  exact .inl zero

theorem ServiceCut.dispatchPlan (prior : ServiceCut (traceWith e sig b) k)
    (p : ParkEntry w e sig b u ret idle first n flag k x)
    (cut : AtCut H w e sig b start k x) (carry : ParkCarry H) :
    PhysicalPlan H w e sig b (fun j a =>
      ParkHandler w e sig b u ret idle first n flag k x j a ∧
      WaitSlotAt (roundSlot first n) a ∧
      (roundSlot first n = 0 →
        (procWord (roundSlot first n) x.cpu.external 14).toNat ∈ [0,1,2,3,30] →
        Transport.blockedRetry FsRun.lm pin (traceWith e sig b) j)) k x := by
  obtain ⟨m,pos,path⟩ := p.handlerServicePhysical cut carry (p.serviceOrigin prior.wait)
  refine ⟨m,pos,path.weaken ?_⟩
  rintro j a ⟨handler,service⟩
  exact ⟨handler,prior.waitAt handler,service⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
