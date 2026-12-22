import Kernel.Proofs.ProcessPipeCallEntry
import Kernel.Proofs.ProcessRingsRows
import Kernel.Proofs.NicAdminMacTrapXK
import Kernel.Proofs.PrepQuietReadResult

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

structure HandlerEntry (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (i : Slot) (p : Rings.Pipe) (wr : Bool) (sp ret : Addr) : Prop where
  ready : SlotModel.HighCert.Ready w e a
  seg : SlotModel.Trap.Segments a
  code : Direct.SysTransition.kernelCode a.cpu.CS
  choice : selected a.cpu.external i a.cpu.GPR[6] p wr
  source : if wr then Write.Source w i sp ret (view a) else
    SysRead.Caller sp ret (view a) ∧ SysRead.Stack sp ∧ SysRead.Resident a.cpu.external i ∧
    (view a).regs[7] = Transport.proc .pinned i ∧ ret ≠ 0x202520

def handlerStores (w : InitialWorld) (i : Slot) (wr : Bool) : Addr → UInt8 → Prop :=
  if wr then HighCopy.PoolLog w else UserCopy.Bulk.slotStores true i

def handlerPost (w : InitialWorld) (a : PlatformState) (i : Slot) (wr : Bool) (sp ret : Addr) :
    View → Prop :=
  if wr then Write.RawPost w (view a) i sp ret else SysRead.Post i sp ret (view a)

structure AttemptContract (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (s : TraceStates) (k n : Nat) (i : Slot) (j u : Nat) (p : Rings.Pipe) (wr : Bool)
    (sp ret : Addr) (P : Check) (Q : Resume.Post) : Prop where
  check : ∀ t a c o, P t a c o →
    CodeCheck (fun _ => False) (handlerStores w i wr) w e sig
      (WithRx (TameKcR (i ≠ 0) (NonRow PhysKeep) e sig)) t a c o
  output : ∀ r c, Q r c → HighCert.TrapResult (fun _ => False) w e (s u)
    (handlerPost w (s u) i wr sp ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS
  partialRun : ∀ r, u ≤ r → r ≤ k+n → Span e sig P u (s u) r (s r) → Away s i j r →
    AttemptPrefix s k i j u r p wr
  other : ∀ r, u ≤ r → r ≤ k+n → Span e sig P u (s u) r (s r) →
    ∀ t, u ≤ t → t < r → ∀ q v xs, Commit s k t q v xs → q = p
  blocked : ∀ r, u < r → r ≤ k+n → Span e sig P u (s u) r (s r) → Q r (s r) →
    (s r).cpu.GPR[0] = kBlock → ∀ t, u ≤ t → t < r → ∀ xs, ¬ Commit s k t p wr xs
  result : ∀ r l, u < r → l ≤ k+n → Span e sig P u (s u) r (s r) → Q r (s r) →
    (s r).cpu.GPR[0] ≠ kBlock → Next s i j l → AttemptReturn s i r l →
    AttemptResult s k i j u r l p wr

def ScalarAttempts (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k n : Nat) : Prop :=
  let s := traceWith e sig b
  ∀ i j u p wr sp ret, u ≤ k+n → ScalarIssue s k i j p wr → AttemptEntry s i j u p →
    HandlerEntry w e (s u) i p wr sp ret →
    ∃ P Q m, 0 < m ∧ Resume.PlanCost e sig P m u (s u) Q ∧
      AttemptContract w e sig s k n i j u p wr sp ret P Q

end Kernel.Proofs.Direct.ProcessPipeCall
