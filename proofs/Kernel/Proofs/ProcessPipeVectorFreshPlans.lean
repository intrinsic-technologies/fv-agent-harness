import Kernel.Proofs.ProcessPipeVectorFreshFrames
import Kernel.Proofs.ProcessPipeVector
import Kernel.Proofs.ProcessPipeCallLive
import Kernel.Proofs.AssemblyPipeEffects
import Kernel.Proofs.RunServiceParkEffects

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open RunGuardCold.Fresh (Tick readvEndAt writevEndAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a y z : PlatformState} {s : TraceStates} {k j t u m : Nat}
  {i : Slot} {dir : Bool} {J : Addr → UInt8 → Prop} {o : StepObs}

theorem FreshIssue.step (h : FreshIssue s k j i dir a) (origin : Origin)
    (same : ProcessRun.field y i 692 = pid s j i)
    (src : Source i (view a) dir t y z o) : FreshStep s k j i dir t y z o := by
  intro atY atZ lt away p wr xs event
  subst y z
  exact ⟨(src s rfl rfl k p wr xs event).1,
    origin (x := view a) (o := o) h.first h.topology h.order lt h.call h.number
      h.balanced h.fd h.descriptor away same src event⟩

theorem withIssue {R : Resume.Post} (b : PlatformState) (issue : FreshIssue s k j i dir a)
    (origin : Origin) (hw : valid w) (hm : restricted w a.cpu.external)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i)
    (path : Resume.PlanCost e sig (CheckAt w e sig (i ≠ 0) J i (view a) dir u a) m u a R)
    (dma : ∀ p v, J p v → ¬ Direct.HighCert.Dma p)
    (nic : ∀ p v, J p v → ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p) :
    Resume.PlanCost e sig (LoggedStep s k j i dir) m u a (fun l c =>
      Span e sig (Tick w e sig b) u a l c ∧
      Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False) J w e sig) u a l c ∧
      (FxState.ValidMXCSR a.cpu.MXCSR → FxState.ValidMXCSR c.cpu.MXCSR) ∧ R l c) := by
  have carry := costCarry
    (H := fun _ x => x.cpu.CR3 = c6iMetalLayout.slotPml4 i ∧ ProcessRun.field x i 692 = pid s j i)
    (X := fun t x y o => ReadsAt e sig t x ∧ FreshStep s k j i dir t x y o)
    path ⟨root,issue.same⟩ (by
      rintro t x y o _ ⟨hit,src⟩ ⟨cr,same⟩
      have secure := (CodeCheck.control hit).1
      have log := (CodeCheck.check hit).1
      have fr := ProcessPipeCall.keepNonRow hw secure log.1.1
      have pidEq : ProcessRun.field y i 692 = ProcessRun.field x i 692 :=
        ProcessRun.role_eq (off := 692) (fr.mono fun _ hp => NonRow.role hp) i
          (by decide) (by decide)
      refine ⟨⟨?_,issue.step origin same src⟩,secure.kept.root.trans cr,pidEq.trans same⟩
      by_cases zero : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise x (sig t)).root,cr,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans zero
      exact log.2 zero)
  have pair := PipeEffects.pairedRows (J := J) b carry
    (fun hit => ⟨⟨CodeCheck.control hit.1.1,(CodeCheck.check hit.1.1).1.1,
      fun _ => hit.2.1⟩,CodeCheck.skip hit.1.1⟩) hm hw dma nic
  refine (pair.history.map (Q := LoggedStep s k j i dir) fun _ _ _ _ _ hit =>
    ⟨hit.1.2.2,(CodeCheck.control hit.1.1.1).1.priv.1⟩).weaken ?_
  rintro l c ⟨body,_,out⟩
  exact ⟨body.map (fun _ _ _ _ _ hit => .inr (.inr hit.2)),
    body.map (fun _ _ _ _ _ hit => (CodeCheck.control hit.1.1.1).1),
    RunGuardCold.mxcsrSpan body (fun hit => (CodeCheck.check hit.1.1.1).1.1.2),
    out.1.2.2.1⟩

theorem VectorPlans.loggedBodies (plans : VectorPlans) : LoggedBodies := by
  intro w e sig b s k j u i dir a issue he hm root rd kc ready seg caller env fs pool io code
  cases dir
  · obtain ⟨m,pos,path⟩ := plans.read (C := i ≠ 0) (sig := sig) (u := u)
      he caller env id ready seg fs pool code
    have run := withIssue b issue plans.origin rd.world hm root path slotStores_dma
      (slotStores_nic rd.world)
    refine ⟨m,pos,run.weaken ?_⟩
    rintro l c ⟨body,secure,mx,out,kernel⟩
    have done := readvEndAt kc body secure mx out kernel
    exact ⟨done,keepReads rd.world secure done readAway⟩
  · obtain ⟨m,pos,path⟩ := plans.write (C := i ≠ 0) (sig := sig) (u := u)
      he caller env (by decide) id ready seg fs io code
    have run := withIssue b issue plans.origin rd.world hm root path
      (fun _ _ hp => PoolLog.not_dma hp) (fun _ _ hp => PoolLog.not_nic rd.world hp)
    refine ⟨m,pos,run.weaken ?_⟩
    rintro l c ⟨body,secure,mx,out,kernel⟩
    have done := writevEndAt kc body secure mx out kernel
    exact ⟨done,keepReads rd.world secure done (fun v _ => writeAway v)⟩

end Kernel.Proofs.Direct.ProcessPipeVector
