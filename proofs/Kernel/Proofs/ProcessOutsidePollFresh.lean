import Kernel.Proofs.ProcessOutsidePoll
import Kernel.Proofs.VisitPollFreshNonzero

variable [Kernel.Proofs.NetworkConfig]

set_option maxRecDepth 30000
set_option maxHeartbeats 6500000
copy_replay Kernel.Proofs.OutsidePoll [
  Kernel.Proofs.Direct.NetRun.DenialVisit.PassiveBytes =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.Extra,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WideKeep =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.Keep,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PollServiceKeep =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.KeepZero,
  Kernel.Proofs.Direct.SlotModel.SysTransition.WideKeep.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.bounds,
  Kernel.Proofs.Direct.SlotModel.SysTransition.PollServiceKeep.bounds =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.zeroBounds,
  Kernel.Proofs.Direct.SlotModel.Borrow.Poll.store_widen =>
    Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll.deadline
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.serviceBody
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.nonzeroBody

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition
open SlotModel.SysSeek (ReadByte)
open SlotModel.Borrow.Poll (Stage PollExit pollJ)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c h : PlatformState} {o : StepObs} {k l : Nat} {i : Fin 16}

omit [Kernel.Proofs.NetworkConfig] in
theorem original {p : Addr} (hp : WideKeep p) : Keep p :=
  hp.elim Or.inl fun pass => .inr (.inl pass)

theorem freshEdge (hw : valid w)
    (hit : Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.SlotModel.SysTransition.PollEdgeX
      (pollJ i) w e sig k a c o) :
    PollEdgeX (pollJ i) w e sig k a c o ∧ KeptTick ReadByte k a c o := by
  rcases hit with guard | plain | phase
  · have avoid := guard.1.2.1.1.1
    refine ⟨.inl ⟨⟨guard.1.1,⟨⟨⟨?_,guard.1.2.1.1.2⟩,guard.1.2.1.2⟩,guard.1.2.2⟩⟩,guard.2⟩,
      code hw guard.1.1.1 (fun p v mem hp => avoid p v mem (.inr (.inr hp)))⟩
    exact fun p v mem hp => avoid p v mem (original hp)
  · have avoid := plain.1.2.1.1
    refine ⟨.inr (.inl ⟨⟨plain.1.1,⟨⟨?_,plain.1.2.1.2⟩,plain.1.2.2⟩⟩,plain.2⟩),
      code hw plain.1.1.1 (fun p v mem hp => avoid p v mem (.inr (.inr hp)))⟩
    exact fun p v mem hp => avoid p v mem (original hp)
  exact ⟨.inr (.inr phase),sample hw phase.1⟩

theorem freshBody (base : PlatformState) (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (s : RunGuardCold.Fresh.VisitPoll.HandlerStart w e i h) :
    ∃ m, Resume.PlanCost e sig (fun k a c o =>
      PollTickX w e sig base (pollJ i) k a c o ∧ KeptTick ReadByte k a c o) m l h
      (Stage w e h (PollExit i 0x123ff18 0x200cae (Direct.HighCert.mask w (view h)))) := by
  by_cases zero : i = 0
  · subst i
    obtain ⟨m,plan⟩ := Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.serviceBody
      (sig := sig) (l := l) base he hw s
    refine ⟨m,plan.map ?_⟩
    intro _ _ _ _ _ hit
    have fr := freshEdge hw hit.2
    exact ⟨⟨hit.1,fr.1⟩,fr.2⟩
  obtain ⟨m,plan⟩ := Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitPoll.nonzeroBody
    (sig := sig) (l := l) base he hw s zero
  refine ⟨m,plan.map ?_⟩
  intro k a c o _ hit
  have edge : Kernel.Proofs.OutsidePoll.Kernel.Proofs.Direct.SlotModel.SysTransition.PollEdgeX
      (pollJ i) w e sig k a c o := by
    rcases hit.2 with tick | phase
    · exact .inl (CodeCheck.dropSlot tick)
    exact .inr (.inr phase)
  have fr := freshEdge hw edge
  exact ⟨⟨hit.1,fr.1⟩,fr.2⟩

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Poll
