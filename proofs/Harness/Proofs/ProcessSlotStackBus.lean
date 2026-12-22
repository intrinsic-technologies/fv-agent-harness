import Harness.Proofs.ProcessSlotStackRegs
import Harness.Proofs.ProcessSlotStoreSpec
import Kernel.Proofs.UserStepBusPushForm
import Kernel.Proofs.UserStepBusPopForm

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Proofs.Direct (BusCpu input bindAt)
open Kernel.Proofs.Direct.UserStepBus (PushR64 PopR64)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

namespace StackForm

structure BusRules : Prop where
  push : ∀ [Bindings] {live : Window.Present} {i : Fin 16} (x : BusCpu)
    (A : Kernel.Spec.Machine.AddressSpace) (op : UInt8), PushOpcode op →
      PushR64 live i x A [op] (gprNumber 0 0 (opcodeReg op))
  pushRex : ∀ [Bindings] {live : Window.Present} {i : Fin 16} (x : BusCpu)
    (A : Kernel.Spec.Machine.AddressSpace) (rex op : UInt8), RexPrefix rex.toBitVec →
      PushOpcode op → PushR64 live i x A [rex,op]
        (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op))
  pop : ∀ [Bindings] {live : Window.Present} {i : Fin 16} (x : BusCpu)
    (A : Kernel.Spec.Machine.AddressSpace) (op : UInt8), PopOpcode op →
      PopR64 live i x A [op] (gprNumber 0 0 (opcodeReg op))
  popRex : ∀ [Bindings] {live : Window.Present} {i : Fin 16} (x : BusCpu)
    (A : Kernel.Spec.Machine.AddressSpace) (rex op : UInt8), RexPrefix rex.toBitVec →
      PopOpcode op → PopR64 live i x A [rex,op]
        (gprNumber 0 (rexB rex.toBitVec) (opcodeReg op))

variable {home : Window.Home} {live : Window.Present}
    {s t : Virtual.Cpu home live} {p : Fin 16} {known : Nat → Bool}

theorem word_eq (span : SlotSpan) {x : PlatformState} (agree : Agree p known s x)
    (mapped : ∀ k < 8, Window.IsMapped live ((stackPtr s).toNat + k)) :
    memLoad s.external (stackPtr s) 64 =
      memLoad (Kernel.Spec.Machine.View.mk (a := slotSpace p live) x.cpu.external)
        (stackPtr x.cpu) 64 := by
  rw [← agree.regs.stackPtr_eq]
  apply memLoad_congr
  intro k hk
  have m := mapped k hk
  have same := agree.bytes _ m
  have addr : BitVec.ofNat 64 ((stackPtr s).toNat + k) = stackPtr s + BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [addr] at same
  show PhysicalMemory.read s.external (stackPtr s + BitVec.ofNat 64 k) =
    ((slotSpace p live).vaToPa (stackPtr s + BitVec.ofNat 64 k)).bind
      (fun pa => x.cpu.external[pa]?)
  rw [same, span p (a := stackPtr s) mapped k hk]
  rfl

theorem select [Bindings] {bytes : List UInt8} (form : StackForm s bytes)
    (rules : BusRules) (e : PlatformEnv) (p : Fin 16) (x : PlatformState)
    (ready : ReadyToStep s) (code : CodeAt s bytes) (gstep : stepTo s t) :
    (∃ r : BitVec 5, r.toNat < 16 ∧ DataWritable s (pushAddr s) 8 ∧
      @PushR64 (bindAt e x) live p (input e x) (slotSpace p live) bytes r ∧
      t = afterStep s bytes.length fun a =>
        pushState {a with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 bytes.length)}
          ((Operand.reg r : Operand 64).read s)) ∨
    (∃ r : BitVec 5, DataReadable s (stackPtr s) 8 ∧
      @PopR64 (bindAt e x) live p (input e x) (slotSpace p live) bytes r ∧
      t = afterStep s bytes.length fun a =>
        popState {a with Next_IP := BitVec.add s.RIP (BitVec.ofNat 64 bytes.length)} r) := by
  have hc := codeIn_guest code
  unfold JobChannel.Startup.stepTo at gstep
  cases form with
  | push op hop hw =>
    refine .inl ⟨_,gprNumber_zero_lt _ _,hw,
      @BusRules.push rules (bindAt e x) live p (input e x) (slotSpace p live) op hop,?_⟩
    have h := push_r64_step s ready op hop hc.bytesAt (hc.below (by simp) (by simp)) hw
    exact StepResult.next.inj (Option.some.inj (gstep.symm.trans h))
  | pushRex rex op hr hop hw =>
    refine .inl ⟨_,gprNumber_zero_lt _ _,hw,
      @BusRules.pushRex rules (bindAt e x) live p (input e x) (slotSpace p live) rex op hr hop,?_⟩
    have h := push_r64_rex_step s ready rex op hr hop hc.bytesAt
      (hc.below (by simp) (by simp)) hw
    exact StepResult.next.inj (Option.some.inj (gstep.symm.trans h))
  | pop op hop hr =>
    refine .inr ⟨_,hr,
      @BusRules.pop rules (bindAt e x) live p (input e x) (slotSpace p live) op hop,?_⟩
    have h := pop_r64_step s ready op hop hc.bytesAt (hc.below (by simp) (by simp)) hr
    exact StepResult.next.inj (Option.some.inj (gstep.symm.trans h))
  | popRex rex op hrex hop hr =>
    refine .inr ⟨_,hr,
      @BusRules.popRex rules (bindAt e x) live p (input e x) (slotSpace p live) rex op hrex hop,?_⟩
    have h := pop_r64_rex_step s ready rex op hrex hop hc.bytesAt
      (hc.below (by simp) (by simp)) hr
    exact StepResult.next.inj (Option.some.inj (gstep.symm.trans h))

end StackForm
end Harness.Proofs.ProcessSlotTransport
