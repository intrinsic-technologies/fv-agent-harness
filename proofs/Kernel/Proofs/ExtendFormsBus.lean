import Kernel.Proofs.ExtendFormsRead

namespace Kernel.Proofs.Direct.UserStepBus.Extend
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Decoder {m n : Nat} (bytes : List UInt8) (len : Nat) (am : AddrMode) (dst : BitVec 5)
    (extend : BitVec m → BitVec n) : Prop :=
  ∀ [_inst : Bindings] [model : MemoryModel Uart.Bus] (s : BusCpu), IRQ.Armed s →
    @CodeIn Uart.Bus _ model.toMemoryLayout (codeRange s.RIP bytes) s → ∀ v : BitVec m,
    (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s len) m .Memory_Read .Normal_Alignment false).run
        (afterFetches (beforeFetch s) (len + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (len + 1)) "load") →
    X86.Machine.step s = some (.next (afterStep s len fun t =>
      writeResult (dataAccess t "load") (.reg dst) (extend v)
        (BitVec.add s.RIP (BitVec.ofNat 64 len))))

def effect (rip : BitVec 64) (len : Nat) (dst : BitVec 5) (v : BitVec 64) : X86Proofs.Effect :=
  { rip := rip + BitVec.ofNat 64 len
    writes := [⟨(Operand.reg dst : Operand 64), v⟩] }

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem bus [inst : Bindings] {m n len : Nat} {am : AddrMode} {dst : BitVec 5}
    {bytes : List UInt8} {extend : BitVec m → BitVec n} (s : BusCpu) (A : AddressSpace)
    (decoder : Decoder bytes len am dst extend) (width : UserAccess.Width m)
    (size : n = 32 ∨ n = 64) (result : BitVec m → BitVec 64)
    (value : ∀ v, (extend v).setWidth 64 = result v) :
    letI := userFetchModel live i
    IRQ.Armed s → UserRun.SlotBacked s.external.ram i →
    (if am.isStack = true then s.SS else s.DS).is_code.isSome →
    (if am.isStack = true then s.SS else s.DS).is_64bit_mode_data_segment.isSome →
    (if am.isStack = true then s.SS else s.DS).is_stack.isSome →
    @CodeIn Uart.Bus _ (userLayout live i) (codeRange s.RIP bytes) s →
    let lin := am.addrAt s len
    (∀ j < m/8, IsMapped live (lin.toNat + j)) →
    (∀ j < m/8, A.vaToPa (lin + BitVec.ofNat 64 j) = some (slotByte i (lin.toNat + j))) →
    ∃ t, X86.Machine.step s = some (.next t) ∧ IRQ.Armed t ∧
      @Effect.Holds Uart.Bus _ (userLayout live i)
        (effect s.RIP len dst (result (memLoad (viewOf A s).external lin m))) s t := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mapped cov
  let t := afterFetches (beforeFetch s) (len + 1)
  have fixed : fixedPart t = fixedPart s := by
    simp only [t, fixedPart, afterFetches, beforeFetch, resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have pos := width.bounds.1
  have hi : lin.toNat + m/8 ≤ 2^47 := by
    have last : lin.toNat + (m/8 - 1) < 2^32 + 2^26 := (mapped _ (by omega : m/8 - 1 < m/8)).2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment _ sc sm ss lin
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin m) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin m) lin) :=
    linear_normal _ _ (k := m/8) rfl (endpoints_low hi pos)
  have hread := logicalReadAny (A := A) ht model.window backed hs width .Normal_Alignment lr
    mapped cov
  have step := decoder s ready hc _ hread
  refine ⟨_,step,armed_of_fixedPart ready (fixedPart_afterStep_load _ _ _ _ _) rfl,
    IRQ.Library.X86Proofs.afterStep_load_rip ready _ _ _ _,?_,trivial,
    AgreesExcept.afterStep_load s _ _ _ _⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  rcases size with rfl | rfl
  · rw [Operand.read_writeResult_self32]
    exact value _
  · rw [Operand.read_writeResult_self]
    change extend (memLoad (viewOf A s).external lin m) = _
    exact (BitVec.setWidth_eq _).symm.trans (value _)

theorem movzx_r32_m8 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Decoder (0x0F :: 0xB6 :: am.modrm reg :: am.tail) (3 + am.tail.length) am
      (gprNumber 0 0 reg) (@movzxSpec 8 32) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m8_step_of_read
    s h [] (by simp)
    (by simp)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by exact hread)
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  exact hstep

theorem movzx_r32_m8_rex (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Decoder (rex :: 0x0F :: 0xB6 :: am.modrm reg :: am.tail) (4 + am.tail.length) am
      (gprNumber 0 (rexR rex.toBitVec) reg) (@movzxSpec 8 32) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m8_step_of_read
    s h [rex] (by simpa using hr.scanPrefix)
    (by simp)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  exact hstep

theorem movzx_r32_m16 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Decoder (0x0F :: 0xB7 :: am.modrm reg :: am.tail) (3 + am.tail.length) am
      (gprNumber 0 0 reg) (@movzxSpec 16 32) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m16_step_of_read
    s h [] (by simp)
    (by simp)
    (by rfl)
    (by rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by exact hread)
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  exact hstep

theorem movzx_r32_m16_rex (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Decoder (rex :: 0x0F :: 0xB7 :: am.modrm reg :: am.tail) (4 + am.tail.length) am
      (gprNumber 0 (rexR rex.toBitVec) reg) (@movzxSpec 16 32) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movzx_r32_m16_step_of_read
    s h [rex] (by simpa using hr.scanPrefix)
    (by simp)
    (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; exact hrex.rex_w s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  exact hstep

theorem movsx_r32_m8 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : am.rexX = 0) (hb : am.rexB = 0) :
    Decoder (0x0F :: 0xBE :: am.modrm reg :: am.tail) (3 + am.tail.length) am
      (gprNumber 0 0 reg) (@movsxSpec 8 32) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movsx_r32_m8_step_of_read
    s h [] (by simp)
    (by simp)
    (by exact rfl)
    (by rfl) (by rfl)
    (by rfl) reg am hv
    (by exact (AddrContext.legacy _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by exact hread)
  dsimp only at hstep
  have hdst : gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
      (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg =
      (gprNumber 0 0 reg) := rfl
  rw [hdst] at hstep
  exact hstep

theorem movsx_r32_m8_rex (rex : UInt8)
    (hrex : RexNoWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Decoder (rex :: 0x0F :: 0xBE :: am.modrm reg :: am.tail) (4 + am.tail.length) am
      (gprNumber 0 (rexR rex.toBitVec) reg) (@movsxSpec 8 32) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (4 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movsx_r32_m8_step_of_read
    s h [rex] (by simpa using hr.scanPrefix)
    (by simp)
    (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  exact hstep

theorem movsxd_r64_m32 (rex : UInt8)
    (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
    (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB) :
    Decoder (rex :: 0x63 :: am.modrm reg :: am.tail) (3 + am.tail.length) am
      (gprNumber 0 (rexR rex.toBitVec) reg) (@movsxdSpec 32 64) := by
  intro inst model s h hcode v hread
  letI : MemoryLayout Uart.Bus := model.toMemoryLayout
  have hr := hrex.rexPrefix
  have hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit Uart.Bus := by
    have := am.tail_length_le
    have := hcode.below (by simp) (by simp; omega)
    simp only [List.length_cons] at this
    omega
  have hstep := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.Extend.movsxd_r64_m32_step_of_read
    s h [rex] (by simpa using hr.scanPrefix)
    (by simp)
    (by rw [scanContext_rex _ _ hr]; exact hrex.rex_w s.DS)
    (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
    (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
    (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
    hcode.bytesAt hlow v (by rw [scanContext_rex _ _ hr]; exact hread)
  simp only [scanContext_rex _ _ hr] at hstep
  have hdst : gprNumber (rexContext s.DS rex.toBitVec).rex_r4
      (rexContext s.DS rex.toBitVec).rex_r3 reg =
      (gprNumber 0 (rexR rex.toBitVec) reg) := rfl
  rw [hdst] at hstep
  exact hstep

end Kernel.Proofs.Direct.UserStepBus.Extend
