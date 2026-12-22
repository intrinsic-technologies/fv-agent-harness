import Harness.Proofs.LibFieldsDestSpec
import Harness.Proofs.LibFieldsPriorSpec
import Harness.Proofs.ProcessTransportCursorLift

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
open Kernel.Spec.Machine (gpr memLoad)
open Kernel.Spec.Guarantees.ProcessView (Call)
open _root_.Harness.Spec.Runtime (large)
open _root_.Harness.Spec.Headline (serviceUser mbedCode)
open _root_.Harness.Spec.ServiceSlot (Word SlotCPU pcAt)
open _root_.Harness.Spec.ServiceSecurity (slotCpu streamAddr)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

variable {s u : SlotCPU} {ptr dst : Word} {n m k j t a : Nat} {r : KernelRun}

theorem Destination.map {P Q : Word → Nat → Prop} (ok : Destination s P)
    (f : ∀ p n, P p n → Q p n) : Destination s Q :=
  ⟨fun h => f _ _ (ok.1 h),fun h => f _ _ (ok.2.1 h),fun h => f _ _ (ok.2.2 h)⟩

theorem HeapSpan.outside
    (safe : ptr.toNat+n ≤ 0x100060130 ∨ 0x100160390 ≤ ptr.toNat) : HeapSpan s ptr n := by
  intro _ p current off tracked
  have lo : 0x100060130 ≤ p.toNat := current.2.1
  have hi : p.toNat + 0x528 ≤ 0x100160130 := current.2.2
  change off ∈ [0x18,0x358,0x448] at tracked
  simp only [List.mem_cons,List.not_mem_nil,or_false] at tracked
  omega

theorem HeapIssue.ofBoundary (pre : Boundary r j s)
    (ok : Destination s (fun q n => HeapSpan (slotCpu r j) q n ∧ IssueRange r j q n)) :
    HeapIssue r j := by
  intro _
  have h0 : gpr (slotCpu r j) 0 = gpr s 0 := pre.liftGpr 0
  have h2 : gpr (slotCpu r j) 2 = gpr s 2 := pre.liftGpr 2
  have h6 : gpr (slotCpu r j) 6 = gpr s 6 := pre.liftGpr 6
  have h7 : gpr (slotCpu r j) 7 = gpr s 7 := pre.liftGpr 7
  unfold Destination
  rw [h0,h2,h6,h7]
  exact ok

theorem HeapIssue.outside (pre : Boundary r j s)
    (ok : Destination s (fun p len =>
      p.toNat+len ≤ 0x100060130 ∨ 0x100160390 ≤ p.toNat)) : HeapIssue r j :=
  HeapIssue.ofBoundary pre (ok.map fun _ _ safe =>
    ⟨HeapSpan.outside safe,fun _ => safe.elim Or.inl (fun hi => .inr (.inl hi))⟩)

theorem StreamBefore.pointer (prior : StreamBefore r k t) (h : Interval r k a j)
    (jt : j ≤ t) (quiet : Quiet r a j .stream 0x68) :
    memLoad (slotCpu r j).external (streamAddr+0x68) 64 =
      memLoad (slotCpu r a).external (streamAddr+0x68) 64 :=
  prior h jt 0x68 (by decide) quiet

end JobChannel.HTTPS.Agent.ServiceElf.Transport.LibFields
