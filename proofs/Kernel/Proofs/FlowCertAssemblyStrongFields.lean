import Kernel.Proofs.AssemblyRowPlan
import Kernel.Proofs.AssemblyStrongTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure StrongCallHeads : Prop where
  read : RowWith StrongCosted (fun r _ _ _ => r = 0) MayPark
  write : RowWith StrongCosted (fun r _ _ _ => r = 1) MayPark
  readv : RowWith StrongCosted (fun r _ _ _ => r = 2) MayPark
  writev : RowWith StrongCosted (fun r _ _ _ => r = 3) MayPark
  poll : RowWith StrongCosted (fun r _ _ _ => r = 30) MayPark
  wait4 : RowWith StrongCosted (fun r _ _ _ => r = 24) MayPark
  files : RowWith StrongCosted (fun r _ _ _ => r = 4 ∨ 7 ≤ r ∧ r ≤ 11) AnswerStop
  closeSeek : RowWith StrongCosted (fun r _ _ _ => r = 5 ∨ r = 6) AnswerStop
  paths : RowWith StrongCosted (fun r _ _ _ => 12 ≤ r ∧ r ≤ 15) AnswerStop
  directories : RowWith StrongCosted (fun r _ _ _ => r = 16 ∨ r = 17) AnswerStop
  memory : RowWith StrongCosted (fun r _ _ _ => 18 ≤ r ∧ r ≤ 20) AnswerStop
  arch : RowWith StrongCosted (fun r _ _ _ => r = 21) AnswerStop
  fork : RowWith StrongCosted (fun r _ _ _ => r = 22) AnswerStop
  exec : RowWith StrongCosted (fun r i s k => r = 23 ∧ ¬ ExecClosed i s k) ExecStop
  kill : RowWith StrongCosted (fun r _ _ _ => r = 26) AnswerStop
  descriptors : RowWith StrongCosted (fun r _ _ _ => 27 ≤ r ∧ r ≤ 29) AnswerStop
  timeRandom : RowWith StrongCosted (fun r _ _ _ => r = 32 ∨ r = 33) AnswerStop
  token : RowWith StrongCosted (fun r _ s k =>
    r = 36 ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop
  network : RowWith StrongCosted (fun r _ s k =>
    (r = 34 ∨ r = 35) ∧ Transport.service KernelLinkMap.pinned s k) AnswerStop

structure StrongFirst : Prop where
  execDenied : RowWith StrongCosted (fun r i s k => r = 23 ∧ ExecClosed i s k) AnswerStop
  exit : RowWith StrongCosted (fun r _ _ _ => r = 25) ExitStop
  getpid : RowWith StrongCosted (fun r _ _ _ => r = 31) AnswerStop
  refused : RowWith StrongCosted (fun r _ s k => Refused r s k) AnswerStop

def StrongRowTail (stop : RowPost) : Prop :=
  ∀ {w e sig b k i l y}, stop w e sig b k i l y →
    StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) l y

def StrongToScan (stop : RowPost) : Prop :=
  ∀ {w e sig b k i l y}, stop w e sig b k i l y → StrongCosted w e sig b (ScanStop w e sig b) l y

structure StrongFamilyCuts : Prop where
  decode : ∀ {w e sig b k x i}, Here w e sig b k x → LaterUser w e sig b k x i →
    PendingBytes afterStack i e (raiseSignal (sig k) x) → UserRun.Step w e sig b k x i
  park : StrongToScan ParkStop
  exit : StrongToScan ExitStop
  fresh : ∀ {w e sig b i l y}, ExecFreshReady w e sig b i l y →
    StrongCosted w e sig b (ScanStop w e sig b) l y
  exited : StrongToScan ExitedStop
  fault : ∀ {w e sig b k x i y o}, Here w e sig b (k+1) y →
    LaterUser w e sig b k x i → traceWith e sig b k = x →
    UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
    UserRun.AtTrap w sig (k+1) i y →
    StrongCosted w e sig b (ScanStop w e sig b) (k+1) y
  idle : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b k →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    RunGuardCold.WaitingPoll w e sig b k (traceWith e sig b k) →
    StrongCosted w e sig b (ScanStop w e sig b) k (traceWith e sig b k)
  empty : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b k →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    RunGuardCold.EmptyPoll w e sig b k (traceWith e sig b k) →
    StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) k (traceWith e sig b k)
  rejected : ∀ {w e sig b k}, Booted pin w e b → CoveredPrefix e sig b k →
    (traceWith e sig b k).cpu.CPL = 0 → (traceWith e sig b k).cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip →
    RunGuardCold.RejectedPoll w e sig b k (traceWith e sig b k) →
    StrongCosted w e sig b (VisitAt w e sig b (familyPoll w e sig b)) k (traceWith e sig b k)

end Kernel.Proofs.Direct.Assembly.Slice
