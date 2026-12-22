import Harness.Spec.Agent.Service
import Harness.Spec.Images.Controller
import Harness.Spec.Platform.Route
import Kernel.Spec.Guarantees.ProcessView.Images
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.ProcessCore
open Kernel.Spec.Guarantees Kernel.Spec.Execution Harness.Spec.Runtime
open JobChannel.Controller

def PreservedVectors (x y : Kernel.Spec.Platform.PlatformState) : Prop :=
  (∀ g : Fin 16, (y.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128 =
    (x.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128) ∧ y.cpu.MXCSR = x.cpu.MXCSR

structure CoreView (r : KernelRun) (k n : Nat) : Prop where
  launch : ProcessView.Launch r.world r.state k (k+n)
  journal : ProcessView.Rings.Journal r.state k n
  root : ∀ i j, k ≤ j → j ≤ k+n → ProcessView.User r.state j i →
    (r.state j).cpu.CR3 = Kernel.Spec.Layout.c6iMetalLayout.slotPml4 i
  user : ∀ i j, k ≤ j → j < k+n → ProcessView.User r.state j i → ProcessView.UserStep r.env r.signals r.state i j
  interrupt : ∀ j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state 2 j l →
    ¬ ProcessView.Call large r.state 2 j →
    ProcessView.Resume large r.env r.signals r.initial 2 j l
  scalarReturn : ∀ j l, k ≤ j → l ≤ k+n → ProcessView.Next r.state 2 j l →
    ProcessView.Call large r.state 2 j → ¬ NmiDeliveredAt r.env r.signals r.initial j →
    ProcessView.nr r.state j < 2 →
    ProcessView.Registers r.state j l ∧ PreservedVectors (r.state j) (r.state l)
  pipes : ∃ who, ProcessView.PipeHistory who large r.state k (k+n) ∧
    ∀ i j l p write, k ≤ j → l ≤ k+n → ProcessView.Call large r.state i j → ProcessView.Next r.state i j l →
      ProcessView.nr r.state j = ProcessView.scalar write → ProcessView.Endpoint r.state i j p write →
      ProcessView.PipeResult who large r.state k i j l p write
  exit : ∀ i j, k ≤ j → j < k+n → ProcessView.Call large r.state i j → ProcessView.nr r.state j = 25 →
    ProcessView.Exit r.state i j (k+n)

structure Scheduled (r : KernelRun) (k n : Nat) : Prop where
  kernel : Kernel
  first : FirstUser r.state k
  covered : r.Covered (k+n)
  view : CoreView r k n

def ControllerEmissions : Prop :=
  ∀ {r : KernelRun} {k n : Nat} {ed : Edition}, Kernel →
    FirstUser r.state k → r.Covered (k+n) → CoreView r k n →
    r.world.elfController = Built.image ed → Core.Emits r k n (Controller.owner ed)

end JobChannel.HTTPS.Agent.ProcessCore
