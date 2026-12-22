import Harness.Proofs.ProcessCoreTransferSite

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true
set_option pp.structureInstances false

namespace JobChannel.HTTPS.Agent.ProcessCore.Transfer
open X86.Machine X86Proofs Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Spec.Execution Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.Startup JobChannel.Controller JobChannel.CoreTransfer
open _root_.Harness.Proofs.ProcessSlotTransport
open _root_.Harness.Proofs.SpecBridge.Controller (slotReadyToStep_iff)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Core (CPU)

variable {r : KernelRun} {k n i j m off : Nat} {origin s t u : CPU}
  {v : BitVec 64}
  {forms : ∀ {home : Window.Home} {live : Window.Present},
      Bindings → Bindings → (Nat → Bool) → Virtual.Cpu home live → List UInt8 → (Nat → Bool) → Prop}

private def bytes (off : Nat) := (CoreTransfer.code.drop off).take (Compiled.width (0xb00 + off))

set_option maxHeartbeats 4000000 in
private theorem encoding (mem : off ∈ internalSites) :
    (CoreTransfer.code.drop off).take (bytes off).length = bytes off ∧
    Compiled.Encoding (0xb00 + off) (bytes off) ∧ (bytes off = [0xc3] → off = 0x7b) := by
  simp only [internalSites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by kernel_rfl,by unfold Compiled.Encoding; kernel_rfl,by decide⟩

private theorem absolute (off : Nat) : CoreTransfer.pc off = pcAt (0xb00 + off) := by
  unfold CoreTransfer.pc imageOffset pcAt
  rw [BitVec.ofNat_add,BitVec.add_assoc]

private theorem literal (mem : off ∈ internalSites) (h : Here s off) :
    CodeAt s (bytes off) := by
  have code := h.part (bytes off) (encoding mem).1
  intro i hi
  rw [offsetBy,h.ip]
  exact (code _ (mem_codeRange _ _ i hi)).2

private theorem permitted (supported : Supported r forms) (j : Nat)
    (mem : off ∈ internalSites) (h : Here s off) (stack : StackUse s off)
    (access : Compiled.Access (0xb00 + off) s) :
    forms JobChannel.Broker.Linked.Binary.Slot3.profile (PhysicalBindings r j) (LiveFlags s)
      s (bytes off) (Compiled.outgoing (0xb00 + off)).getLsbD := by
  have ip := h.ip.trans (absolute off)
  have target : bytes off = [0xc3] → (stackTop s).toNat < Virtual.ceiling :=
    fun eq => stack.2.2 ((encoding mem).2.2 eq)
  rw [LiveFlags,ip]
  apply supported j _ _ s ip (encoding mem).2.1 access
  all_goals exact target

private theorem guest_step (h : Internal s t) :
    @Kernel.Spec.Machine.stepTo (Virtual.Slot Core.home Slot2.pages) _ JobChannel.Broker.Linked.Binary.Slot3.profile
      (@Virtual.walk Core.home Slot2.pages JobChannel.Broker.Linked.Binary.Slot3.profile)
      (@Virtual.delivery Core.home Slot2.pages JobChannel.Broker.Linked.Binary.Slot3.profile) s t :=
  (_root_.Harness.Proofs.MachineBridge.stepTo_iff s t).mpr h.step

private theorem physical (z : Position r k n j s) (trace : Scheduled r k n)
    (transport : SlotTransportFor forms) (supported : Supported r forms) (lt : j < n)
    (go : (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event ≠ .NMI_Event)
    (step : Internal s t) (mem : off ∈ internalSites) (h : Here s off)
    (stack : StackUse s off) (advance : Advanced origin s t off) :
    Reaches r k n j t := by
  have a := aligned_iff.mp z.matched
  have root := trace.view.root 2 (k+j) (by omega) (by omega) z.user
  have events := (Kernel.Proofs.Direct.ProcessBoundary.steppedReady (boot_fixed r)
    (trace.covered.mono (show k+j ≤ k+n by omega)) z.user).event
  have allowed : (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event = .No_Event ∨
      (steppedWith r.env r.signals r.initial (k+j)).cpu.Current_Event = .Interrupt_Event := by
    rcases events with no | intr | nmi
    · exact .inl no
    · exact .inr intr
    · exact (go nmi).elim
  have issued := trace.view.user 2 (k+j) (by omega) (by omega) z.user
  have res := transport JobChannel.Broker.Linked.Binary.Slot3.profile r.world r.env r.signals r.initial (k+j)
    2 Core.home Slot2.pages r.boot s t (bytes off) (LiveFlags s) (Compiled.outgoing (0xb00+off)).getLsbD
    (trace.covered.mono (show k+j+1 ≤ k+n by omega)) z.user issued allowed
    (trace.masked z.hi) z.clear root a.1
    ((slotReadyToStep_iff s).mpr h.ready) a.2 (permitted supported (k+j) mem h stack advance.access)
    (literal mem h) (guest_step step)
    ((slotReadyToStep_iff t).mpr advance.ready)
  have keep : ∀ b, LiveFlags t b = true → (Compiled.outgoing (0xb00+off)).getLsbD b = true :=
    fun _ bit => advance.flags.bit bit
  exact z.successor lt res.1 res.2.1 (aligned_iff.mpr ⟨res.2.2.2.1,res.2.2.2.2.mono keep⟩)

theorem follow (trace : Scheduled r k n) (transport : SlotTransportFor forms)
    (supported : Supported r forms) (caller : CoreTransfer.Caller origin)
    (bank : JobChannel.Broker.Linked.Binary.Bank origin 1 [v]) (dead : Compiled.incoming (stackTop origin) = 0)
    (p : Position r k n i s) (saved : Saved origin s) (path : Path s t m) :
    Reaches r k n i t := by
  induction path generalizing i with
  | nil => exact .inr ⟨i,⟨Nat.le_refl _,fun _ lo hi => False.elim (by omega)⟩,p⟩
  | cons step _ ih =>
    rcases p.ready trace with done | ⟨j,idle,z,lt,go⟩
    · exact .inl done
    obtain ⟨off,mem,h,stack⟩ := step.site
    have a := advance_site caller bank dead saved step mem h stack
    rcases physical z trace transport supported lt go step mem h stack a with last | ⟨l,gap,q⟩
    · exact .inl (idle.trans last)
    · exact (ih q a.saved).prepend (idle.trans gap)

end JobChannel.HTTPS.Agent.ProcessCore.Transfer
