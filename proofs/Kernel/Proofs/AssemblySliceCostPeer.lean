import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.ScheduleRunPeerFrame
import Kernel.Proofs.SysTransitionJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Schedule (Logged ChangeDetail)
open SlotModel.Schedule (PeerChanged modeAddr Parked)
open SlotModel.SysTransition (CanResume ExitRecord FastResult procWord)
open KeyHandoff (GuardCheck)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k n l : Nat} {u v : Fin 16} {ret addr : Addr}

structure SavedVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (u v : Fin 16) (ret addr : Addr) (n k : Nat) (x : PlatformState)
    (l : Nat) (y : PlatformState) : Prop where
  history : ∃ j z, Span e sig (Logged e sig (ChangeDetail w e sig u)) k x j z ∧
    k+n ≤ j ∧ PeerChanged w e sig u v ret addr j x z ∧
    Span e sig (ExitRecord w e sig v (procWord v z.cpu.external 19)) j z l y ∧
    j+153 ≤ l ∧ FastResult w z v ret (view z) y
  user : UserRun.AtUser w sig l v y

theorem SavedVisit.frame (out : SavedVisit w e sig u v ret addr n k x l y) :
    y.cpu.RIP = procWord v x.cpu.external 17 ∧ regRsp y.cpu = procWord v x.cpu.external 20 ∧
    y.cpu.RFLAGS = SysTransition.returnFlags (SysTransition.sanitize (procWord v x.cpu.external 19)) := by
  obtain ⟨_,_,_,_,ch,_,_,r⟩ := out.history
  rw [← ch.word v 17 (by decide),← ch.word v 20 (by decide),← ch.word v 19 (by decide)]
  exact r.frame

theorem SavedVisit.answer {pid : BitVec 32} {answer : Addr}
    (out : SavedVisit w e sig u v ret addr n k x l y)
    (pending : Parked v pid answer x.cpu.external) : regRax y.cpu = answer := by
  obtain ⟨_,_,_,_,ch,_,_,r⟩ := out.history
  exact r.rax.trans (ch.parked pending).rax

end Kernel.Proofs.Direct.Assembly.Slice
