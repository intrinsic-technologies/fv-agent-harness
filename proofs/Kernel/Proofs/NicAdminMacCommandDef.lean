import Kernel.Proofs.RunGuardAdminPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open RunGuardCold BootPair Registry

set_option autoImplicit false
set_option maxHeartbeats 300000

def Before (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Prop := ∀ k < j, MacLog.Checks w e sig b k

def Writes (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a _ _ => EgressRun.AfterStore e (raiseSignal (sig k) a)

def CommandExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (i : Nat) (x : PlatformState) : Prop :=
  ∃ j y, Span e sig (Writes e sig) i x j y ∧
    (NicExec.Admin.Failed w e sig b t regs j y ∨
      ∃ k z r, NicExec.Admin.Cursor w e sig b t regs i 10 j y ∧
        NicExec.Queue.PostedRss w e sig b r j y k z ∧
        Span e sig (PC.protect (NicExec.AdminCheck w e sig)) j y k z ∧ r[5] = 0x123ffd0)

def CommandJournal : Prop :=
  ∀ {w e sig b t regs r i x n}, Booted pin w e b → Resume.Ceases sig n →
    NicExec.Admin.Start w e sig b t regs r i x → AdminPrefix w e sig b i x →
    UserRun.TableFrame b x → Before w e sig b i → CommandExit w e sig b t regs i x

end Kernel.Proofs.Direct.NicAdmin.Mac
