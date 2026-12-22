import Kernel.Proofs.UserStepBusMovLoadAny
import X86Proofs.Program.ReadWrite.LoadFlags
import X86Proofs.Program.ReadWrite.Rmw

namespace Kernel.Proofs.Direct.UserStepBus.ReadAlu
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16} {s : BusCpu} {A : AddressSpace}
  {am : AddrMode} {len n : Nat}

def Run [Bindings] (live : JobChannel.Startup.Window.Present) (i : Fin 16)
    (s : BusCpu) (A : AddressSpace) (am : AddrMode) (len count : Nat)
    (bytes : List UInt8) (eff : X86Proofs.Effect) : Prop :=
    letI := userFetchModel live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
    let lin := am.addrAt s len
    (∀ j < count, IsMapped live (lin.toNat + j)) →
    (∀ j < count, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @X86Proofs.Effect.Holds Uart.Bus _ (userLayout live i) eff s t

theorem read [inst : Bindings] (width : UserAccess.Width n)
    (h : letI := userFetchModel live i; IRQ.Armed s)
    (backed : UserRun.SlotBacked s.external.ram i)
    (sc : (if am.isStack = true then s.SS else s.DS).is_code.isSome)
    (sm : (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome)
    (ss : (if am.isStack = true then s.SS else s.DS).is_stack.isSome)
    (mapped : ∀ j < n/8, IsMapped live ((am.addrAt s len).toNat + j))
    (cov : ∀ j < n/8, A.vaToPa (am.addrAt s len + BitVec.ofNat 64 j) =
      some (slotByte i ((am.addrAt s len).toNat + j))) :
    let lin := am.addrAt s len
    let t := afterFetches (beforeFetch s) (len + 1)
    (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
      lin n .Memory_Read .Normal_Alignment false).run t =
      (.ok (memLoad (viewOf A s).external lin n), dataAccess t "load") := by
  letI := userFetchModel live i
  intro lin t
  have fixed : fixedPart t = fixedPart s := by
    simp only [t, fixedPart, afterFetches, beforeFetch, resetStepFields]
  have model : Ready inst live i s := h.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have pos := width.bounds.1
  have hi : lin.toNat + n/8 ≤ 2^47 := by
    have : lin.toNat + (n/8 - 1) < 2^32 + 2^26 := (mapped (n/8 - 1) (by omega)).2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment _ sc sm ss lin
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin n) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin n) lin) :=
    linear_normal _ _ (k := n/8) rfl (endpoints_low hi pos)
  exact logicalReadAny (A := A) ht model.window backed hs width .Normal_Alignment lr mapped cov

irq_rule X86Proofs.afterStep_loadWriteFlagsOutputs_rip
irq_rule X86Proofs.afterStep_loadWriteOutputs_rip

end Kernel.Proofs.Direct.UserStepBus.ReadAlu
