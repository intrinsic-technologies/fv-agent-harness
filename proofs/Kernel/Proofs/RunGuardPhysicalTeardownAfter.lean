import Kernel.Proofs.RunGuardPhysicalTeardownPoll
import Kernel.Proofs.RunGuardPhysicalTeardownIssued
import Kernel.Proofs.RunServiceKernelCheck
import Kernel.Proofs.RunServiceAssembly

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardPhysicalTeardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open EgressRun RunService
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j h r p : Nat} {o : StepObs}
  {f : ByteArray} {live : List RxCompletion}

theorem Track.guarded (old : Track True w e sig b j p f k x)
    (hb : Booted pin w e b) (hist : DmaRun.History (traceWith e sig b) (obsWith e sig b) k)
    (edge : Edge e sig k x y o) (s : GuardedCpu w e sig k x y o) :
    Track True w e sig b j p f (k+1) y :=
  old.poll hb hist edge s.empty s.cpu s.register

def After (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop :=
  Runtime e sig b 0 k x ∧ Tx.nicOffline KernelLinkMap.pinned x ∧
    ∃ j p f, Track True w e sig b j p f k x ∧ PastSq e sig b j k

theorem After.device (a : After w e sig b k x) :
    Assembly.Device w e sig b k x ∧ Registration e sig b k x := by
  obtain ⟨runtime,down,j,p,f,packet,cmd⟩ := a
  refine ⟨.teardown runtime ?_,.inr packet.reg⟩
  have atX := packet.actual
  subst x
  exact packet.phase.debt ⟨packet.pub,cmd,down,packet.posted⟩ runtime.dma packet.wire

theorem After.edge (a : After w e sig b k x) (hb : Booted pin w e b)
    (edge : Edge e sig k x y o) (s : GuardedCpu w e sig k x y o) :
    After w e sig b (k+1) y := by
  obtain ⟨runtime,down,j,p,f,packet,cmd⟩ := a
  obtain ⟨_,active⟩ := packet.receiver
  have safe := s.cpu.preserves s.empty s.register
  have tick : Span e sig (fun i u v obs => DmaRun.Protected e sig i u v obs ∧
      DmaRun.KernelCheck e sig i u v obs) k x (k+1) y :=
    .snoc (.zero _ _) edge ⟨s.protect,active.kernelCheck edge safe⟩
  obtain ⟨hist,le⟩ := runtime.history.through hb packet.actual packet.covered runtime.head tick
  have post := s.offline edge runtime.dma down
  exact ⟨⟨(runtime.toScheduled.through tick).offline post (active.edge edge safe).1,
    hist,Nat.le_trans runtime.head le⟩,
    post,j,p,f,packet.guarded hb runtime.history edge s,cmd.later (Nat.le_succ _)⟩

theorem After.guarded (a : After w e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (GuardedCpu w e sig) k x j y) : After w e sig b j y :=
  path.fold (After w e sig b) a fun _ _ _ _ old edge s => old.edge hb edge s

end Kernel.Proofs.Direct.RunGuardPhysicalTeardown
