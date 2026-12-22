import Kernel.Proofs.ProcessBoundary
import Kernel.Proofs.PhysicalTransport
import Kernel.Proofs.ProcessPipeCallAttribution

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {i : Slot} {k j n t : Nat} {p : Rings.Pipe} {wr : Bool} {xs : List UInt8}

theorem physicalOwner (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b j) (user : User (traceWith e sig b) j i)
    (endpoint : Endpoint (traceWith e sig b) i j p wr) : i = owner p wr := by
  have isolation := Refinement.Replays.transport
    (Refinement.GuardRule.replays ProcessBoundary.family.guards)
    ProcessBoundary.family.work.physical.networkIsolation
  have step := ((isolation sig).2 w e b boot).2.2 j cov
  obtain ⟨⟨v,active,run,_⟩,_,top,_⟩ := step.2.2.2.2.2.1 user.1
  have eq : v = i := Option.some.inj (active.symm.trans user.2)
  subst v
  exact ownerOfEndpoint top (.inl run) endpoint

theorem physicalAttribution (boot : Booted pin w e b)
    (cov : CoveredPrefix e sig b (k+n))
    (journal : Rings.Journal (traceWith e sig b) k n)
    (lt : t < k+n) (c : Commit (traceWith e sig b) k t p wr xs)
    (issued : Issuer pin (traceWith e sig b) k t p wr xs i j) :
    who (traceWith e sig b) k t = (i,j) := by
  have earlier := issued.order.2
  have user : User (traceWith e sig b) j i := ⟨issued.call.1,issued.call.2.1⟩
  have role := physicalOwner boot (cov.mono (by omega)) user issued.endpoint
  exact whoEq (journal _ (by have := c.1; omega)) c role user earlier issued.waiting

end Kernel.Proofs.Direct.ProcessPipeCall
