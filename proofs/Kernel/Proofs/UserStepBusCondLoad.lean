import Kernel.Proofs.UserStepBusCondAccess
import X86Proofs.Instructions.Cmov.Generated.RM.Triple

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def condLoadEffect {σ : Type} [PhysicalMemory σ] (ip : BitVec 64) (len n : Nat)
    (dst : BitVec 5) (am : AddrMode) (c : Bool) (s : X86.State σ) : X86Proofs.Effect :=
  let next := ip + BitVec.ofNat 64 len
  let a := (Operand.reg dst : Operand n).read s
  let b := (Operand.mem (am.addr s next) : Operand n).read s
  { rip := next
    writes := [⟨(Operand.reg dst : Operand 64), (cmovSpec c a b).setWidth 64⟩]
    flags := none }

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem condLoad [inst : Bindings] (s : BusCpu) (A : AddressSpace)
    (pre : List UInt8) (hpre : ∀ p ∈ pre, ScanPrefix p) (hlen : pre.length ≤ 1)
    (n : Nat) (hn : n = 64 ∨ n = 32)
    (hsize : (scanContext s.DS (PrefixSegments.ofState s) pre).operand_size = n)
    (haddr : (scanContext s.DS (PrefixSegments.ofState s) pre).address_size = 64)
    (hrex2 : (scanContext s.DS (PrefixSegments.ofState s) pre).rex2_prefix_present = false)
    (hlock : (scanContext s.DS (PrefixSegments.ofState s) pre).lock_prefix_present = false)
    (hseg : ∀ seg, effSegment (scanContext s.DS (PrefixSegments.ofState s) pre) seg =
      nullDataSegment seg)
    (cc : BitVec 4) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hctx : SegAddrContext (scanContext s.DS (PrefixSegments.ofState s) pre) am) :
    letI := userFetchModel live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i)
      (codeRange s.RIP (pre ++ 0x0f :: cmovOpcode cc :: am.modrm reg :: am.tail)) s →
    let len := pre.length + 3 + am.tail.length
    let lin := am.addrAt s len
    let ctx := scanContext s.DS (PrefixSegments.ofState s) pre
    let dst := gprNumber ctx.rex_r4 ctx.rex_r3 reg
    (∀ j < n / 8, IsMapped live (lin.toNat + j)) →
    (∀ j < n / 8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @Effect.Holds Uart.Bus _ (userLayout live i)
        (condLoadEffect s.RIP len n dst am (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
          (viewOf A s)) s t := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc len lin ctx dst mapped cov
  have hlow : s.RIP.toNat + (pre.length + 3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hc.below (by simp only [List.length_append, List.length_cons]; omega) (by simp; omega)
    simp only [List.length_append, List.length_cons] at this
    omega
  let t := afterFetches (beforeFetch s) (len + 1)
  have fixed : fixedPart t = fixedPart s := by
    simp only [t, fixedPart, afterFetches, beforeFetch, resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have w : UserAccess.Width n := by unfold UserAccess.Width; omega
  have hi : lin.toNat + n / 8 ≤ 2^47 := by
    have h0 : lin.toNat + 0 < 2^32 + 2^26 := (mapped 0 w.bounds.1).2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin :=
    UserAccess.nullSegment _ sc sm ss lin
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin n) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin n) lin) :=
    linear_normal _ _ (k := n / 8) rfl (endpoints_low hi w.bounds.1)
  have hread := logicalReadAny (A := A) ht model.window backed hs w .Normal_Alignment lr
    mapped cov
  have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.cmovStepOfRead s ready pre
    hpre (by omega) n hn hsize haddr hrex2 hlock cc reg am hv hctx hc.bytesAt hlow
    (memLoad (Kernel.Spec.Machine.View.mk (a := A) s.external.ram) lin n)
    (by rw [hseg]; exact hread)
  refine ⟨_,step,armed_of_fixedPart ready (fixedPart_afterStep_load _ _ _ _ _) rfl,
    IRQ.Library.X86Proofs.afterStep_load_rip ready _ _ _ _,?_,trivial,
    AgreesExcept.afterStep_load s _ _ _ _⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  rcases hn with rfl | rfl
  · exact (Operand.read_writeResult_self _ _ _ _).trans (BitVec.setWidth_eq _).symm
  · exact Operand.read_writeResult_self32 _ _ _ _

end Kernel.Proofs.Direct.UserStepBus
