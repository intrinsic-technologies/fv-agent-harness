import Harness.Spec.Headline.Run
import Harness.Proofs.SpecBridge.LivePolicy

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace Harness.Proofs.ProcessKernel
open Harness.Spec.Runtime Harness.Spec.Headline
open X86.Machine Kernel.Spec.Layout Kernel.Spec.World
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Statement
open JobChannel.HTTPS.Agent

variable (kernel : JobChannel.HTTPS.Agent.Kernel) {r : KernelRun} {t : Nat}
include kernel

theorem frames (cov : r.Covered t) : FramesFromService r t := by
  have transport := ((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2
  refine ⟨(transport t cov).2.2.2.1,?_⟩
  intro j lt
  have step := cov.mono (show j+1 ≤ t from lt)
  have post := (transport j (cov.mono (Nat.le_of_lt lt))).2.2.2.2.2.2.2 step
  exact ⟨(kernel.egress.egress.networkEgress _ _ _ _ r.boot j step).1,post.2.2.2.1⟩

theorem roles (cov : r.Covered t) : RoleRights r t := by
  intro user
  have transport := ((kernel.confinement.transport r.signals).2 _ _ _ r.boot).2.2 t cov
  obtain ⟨⟨i,active,run,mapped,_⟩,_,pipes,live⟩ := transport.2.2.2.2.2.1 user
  refine ⟨?_,pipes,⟨i,active,run,mapped⟩,fun j hj => (live j hj).1⟩
  exact (SpecBridge.LivePolicy.livePolicy_iff r t).mpr
    (BootInduct.live_at_every_user_cut kernel cov user)

theorem hiddenReads (cov : r.Covered t) : HiddenReadsConfined r t := by
  intro j le b user i active hidden
  have h := kernel.confinement.confinement.ring3Read.1
  constructor
  · intro m backing agree
    exact (h _ _ _ _ r.boot j i m (cov.mono le) user active backing agree).1
  intro lt m backing agree
  exact ((h _ _ _ _ r.boot j i m (cov.mono le) user active backing agree).2
    (cov.mono lt)).1

theorem writes (cov : r.Covered t) : WritesConfined r t := by
  intro j lt b c
  have step := cov.mono (show j+1 ≤ t from lt)
  refine ⟨kernel.confinement.device.writes _ _ _ _ r.boot j step,?_⟩
  intro user i active
  obtain ⟨reg,_,stores,ctrl⟩ :=
    kernel.confinement.confinement.ring3Step _ _ _ _ r.boot j i step user active
  refine ⟨reg,stores,?_⟩
  rcases ctrl with ⟨uc,mem⟩ | ⟨kc,gate,mem⟩
  · exact .inl ⟨uc,fun p hp => mem p (fun h => hp (.inl h)) (fun h => hp (.inr h))⟩
  · exact .inr ⟨kc,gate,fun p hp => mem p (fun h => hp (.inl h))
      (fun h => hp (.inr (.inr (.inl h)))) (fun h => hp (.inr (.inr (.inr h))))
      (fun h => hp (.inr (.inl h)))⟩

theorem safe (cov : r.Covered t) : KernelSafeAt r t := by
  have mem := kernel.confinement.confinement
  have image := mem.kernelImage _ _ _ _ r.boot t cov
  obtain ⟨b,first,all⟩ := mem.safety.1 r.world r.env r.boot.1 r.boot.2.1
  have eq := Option.some.inj (first.symm.trans r.boot.2.2)
  subst b
  have steps := all r.signals
  exact ⟨image.1,mem.interruptsClear _ _ _ _ r.boot t cov,steps.1 t cov,
    fun priv => ⟨image.2 priv,steps.2 t cov priv⟩⟩

theorem rejected (cov : r.Covered t) : RejectedFramesIsolated r t := by
  intro rx same other
  obtain ⟨matched,all⟩ := kernel.ingress.isolation _ _ _ rx t _ r.boot same cov
  refine ⟨matched,?_⟩
  intro j le
  obtain ⟨slots,cpl,_,_,_,_,cpu,_,accepted,outputs⟩ := all j le
  exact ⟨slots,cpl,fun user => cpu (.inl user),accepted,outputs⟩

end Harness.Proofs.ProcessKernel
