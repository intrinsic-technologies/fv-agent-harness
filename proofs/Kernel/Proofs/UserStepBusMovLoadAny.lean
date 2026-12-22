import Kernel.Proofs.UserStepBusMovLoadBus
import Kernel.Proofs.UserStepBusLoadCross

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem mov_r64_m64_any [inst : Bindings] (s : BusCpu) (A : AddressSpace) (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    letI := userFetchModel live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP (rex :: 0x8B :: am.modrm reg :: am.tail)) s →
    let lin := am.addrAt s (3 + am.tail.length)
    (∀ j < 8, IsMapped live (lin.toNat + j)) →
    (∀ j < 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @Effect.Holds Uart.Bus _ (userLayout live i)
        (movR64M64Effect s.RIP (gprNumber 0 (rexR rex.toBitVec) reg) am (viewOf A s)) s t := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mapped cov
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hc.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have m0 := mapped 0 (by decide)
  have m7 := mapped 7 (by decide)
  have lo : startVA ≤ lin.toNat := m0.1
  have hi : lin.toNat + 8 ≤ 2^47 := by
    have h7 : lin.toNat + 7 < 2^32 + 2^26 := m7.2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin :=
    UserAccess.nullSegment _ sc sm ss lin
  have w : UserAccess.Width 64 := .inr (.inr (.inr (.inl rfl)))
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin 64) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin 64) lin) :=
    linear_normal _ _ (k := 8) rfl (endpoints_low hi (by decide))
  have hread := logicalReadAny (A := A) ht model.window backed hs w .Normal_Alignment lr
    mapped cov
  have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_r64_m64_step_of_read s ready rex
    hrex reg am hv hx hb hc.bytesAt hlow _ hread
  refine ⟨_,step,armed_of_fixedPart ready (fixedPart_afterStep_load _ _ _ _ _) rfl,
    IRQ.Library.X86Proofs.afterStep_load_rip ready _ _ _ _,?_,trivial,
    AgreesExcept.afterStep_load s _ _ _ _⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  simp only [Operand.read_writeResult_self, movSpec]
  try rfl

end Kernel.Proofs.Direct.UserStepBus
