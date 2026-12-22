import Kernel.Proofs.FamilyVectorsPollTyped
import Kernel.Proofs.HighCertSession

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l : Nat}
  {a c base : PlatformState} {o : StepObs} {J : Addr → UInt8 → Prop}

theorem PollEdge.descriptors (h : PollEdge J w e sig k a c o) : UserRun.TableFrame a c := by
  rcases h with cc | cc | ⟨pe,_,_⟩
  · exact (CodeCheck.control cc).1.descriptors
  · exact (CodeCheck.control cc).1.descriptors
  · exact HighCert.PollCheck.descriptors (u := 0) (.inl (.inr pe))

theorem PollEdge.prior (h : PollEdge J w e sig k a c o) : UserRun.Prior sig (k+1) c := by
  rcases h with cc | cc | ⟨pe,_,_⟩
  · exact HighCert.TrapSecure.prior (CodeCheck.control cc).1
  · exact HighCert.TrapSecure.prior (CodeCheck.control cc).1
  · exact HighCert.PollCheck.prior (u := 0) (.inl (.inr pe))

theorem PollEdge.present (h : PollEdge J w e sig k a c o) :
    Direct.HighCert.Backing a.cpu.external c.cpu.external := by
  rcases h with cc | cc | ⟨pe,_,_⟩
  · exact fun p hp => (CodeCheck.control cc).1.present p hp
  · exact fun p hp => (CodeCheck.control cc).1.present p hp
  · exact HighCert.PollCheck.present (u := 0) (.inl (.inr pe))

theorem PollTick.tables (path : Span e sig (PollTick w e sig base J) k a l c) :
    UserRun.TableFrame a c :=
  path.fold (fun _ s => UserRun.TableFrame a s) (Frame.refl _)
    fun _ _ _ _ prev _ h => prev.trans h.2.descriptors

theorem PollTick.priorBlock (path : Span e sig (PollTick w e sig base J) k a l c)
    (start : UserRun.Prior sig k a) : UserRun.Prior sig l c :=
  path.fold (UserRun.Prior sig) start fun _ _ _ _ _ _ h => h.2.prior

theorem PollTick.memory (path : Span e sig (PollTick w e sig base J) k a l c)
    (keep : Kept a c) (old : UserRun.UserMemory a.cpu.external) :
    UserRun.UserMemory c.cpu.external := by
  have backed : Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    path.fold (fun _ s => Direct.HighCert.Backing a.cpu.external s.cpu.external) (fun _ h => h)
      fun _ _ _ _ prev _ h p hp => h.2.present p (prev p hp)
  have tables := PollTick.tables path
  exact ⟨old.holes.slot keep.tables,old.installed.frame tables.fields,
    fun p hp => backed p (old.trap p hp),fun p hp => backed p (old.nmi p hp),
    fun t p hp => backed p (old.slots t p hp)⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
