import Kernel.Proofs.ProcessOutScheduleReadSpec
import Kernel.Proofs.ProcessOutScheduleLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot)
open SlotModel.SysTransition (procWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def FramedRetry (P : Addr → Prop) (nr : Addr) : Prop :=
  ∀ {w e sig b u ret idle first n flag k x j a},
    ParkHandler w e sig b u ret idle first n flag k x j a →
    procWord (roundSlot first n) x.cpu.external 14 = nr →
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (KeptTick P) m j a
      (ParkReturn w e sig b u ret idle flag nr j a m)

def FrameLaw (P : Addr → Prop) (R : Relation) : Prop :=
  ∀ {s : TraceStates} {k : Nat} {o : StepObs}, KeptTick P k (s k) (s (k+1)) o → R s k (k+1)

variable {P : Addr → Prop} {R : Relation} {T : Target} {nr : Addr}

theorem frameRetry (rules : RowRelation R) (ticks : FrameLaw P R) (cert : FramedRetry P nr) :
    RetryCutOf R T nr := by
  intro w e sig b u ret idle first n flag k x j a t h number _ le _
  obtain ⟨m,pos,plan⟩ := cert h number
  rcases rules.progress plan h.facts.actual h.facts.covered le (fun hit => ticks hit) with
    done | ⟨l,c,elapsed,hi,keep,_,out⟩
  · exact .inl done
  exact .inr ⟨m,l,c,by omega,hi,keep,out⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem readFrames : FrameLaw Read.Fields Between := by
  intro s k o hit
  apply inodeUpdate
  apply hit.2.1.mono
  intro p hp
  unfold Window at hp
  exact .inl (.inr (by omega))

theorem retryBetween (call : RetryCutOf Between (fun _ _ => True) nr) : RetryCut nr := by
  intro w e sig b u ret idle first n flag k x j a t h number cov le
  exact call h number cov le trivial

theorem readRetry (cert : FramedRetry Read.Fields nr) : RetryCut nr :=
  @retryBetween _ nr (@frameRetry _ Read.Fields Between (fun _ _ => True) nr
    betweenRelation readFrames cert)

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
