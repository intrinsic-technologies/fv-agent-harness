import Kernel.Proofs.UserStepBusLoadFormsStep

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware

private theorem narrowWrite {σ : Type} [PhysicalMemory σ] (s : X86.State σ)
    (len n : Nat) (dst : BitVec 5) (v : BitVec n)
    (next : BitVec 64) :
    (afterStep s len fun t =>
      writeResult (dataAccess t "load") (.reg dst) (movSpec v) next) =
    (afterStep s len fun t =>
      writeResult (dataAccess t "load") (.reg dst : Operand 64)
        (mergeGPR n v s.GPR[gprIndex dst]) next) := by
  have full (t : X86.State σ) : writeResult t (.reg dst) (movSpec v) next =
      writeResult t (.reg dst : Operand 64) (mergeGPR n v t.GPR[gprIndex dst]) next :=
    (Operand.write_reg64 {t with Next_IP := next} dst (mergeGPR n v t.GPR[gprIndex dst])).symm
  exact congrArg finishStep (full (dataAccess (afterFetches (beforeFetch s) (len + 1)) "load"))

private theorem loadForm_step_of_read {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    (s : X86.State σ) (ready : IRQ.Armed s) {bytes : List UInt8} {am : AddrMode}
    {len n : Nat} {dst : BitVec 5} {update : BitVec n → BitVec 64 → BitVec 64}
    (form : LoadForm bytes am len n dst update)
    (code : BytesAt s s.RIP bytes) (low : s.RIP.toNat + len ≤ memoryLimit σ)
    (v : BitVec n)
    (read : (Logical_Mem_Read (nullDataSegment (if am.isStack then s.SS else s.DS))
        (am.addrAt s len) n .Memory_Read .Normal_Alignment false).run
        (afterFetches (beforeFetch s) (len + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (len + 1)) "load")) :
    X86.Machine.step s translation events = some (.next (afterStep s len fun t =>
      writeResult (dataAccess t "load") (.reg dst : Operand 64)
        (update v s.GPR[gprIndex dst]) (BitVec.add s.RIP (BitVec.ofNat 64 len)))) := by
  cases form with
  | r32Low reg am hv hx hb =>
    rw [← narrowWrite]
    exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_narrow_step_of_read s ready []
      (by simp) (by simp) 32 (.inl rfl) rfl rfl rfl rfl reg am hv
      (AddrContext.legacy _ am hx hb).toSeg code low v read
  | r8Rex rex hr reg am hv hx hb =>
    have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_byte_step_of_read s ready [rex]
      (by simpa using hr.scanPrefix) (by simp)
      (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
      (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
      code low v (by rw [scanContext_rex _ _ hr]; exact read)
    simp only [scanContext_rex _ _ hr] at step
    rw [Operand.gpr8_of_lowByte (rex := byteRex (rexContext s.DS rex.toBitVec)) (.inl rfl)] at step
    rw [← narrowWrite]
    exact step
  | r32Rex rex hrex reg am hv hx hb =>
    have hr := hrex.rexPrefix
    have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_narrow_step_of_read s ready [rex]
      (by simpa using hr.scanPrefix) (by simp) 32 (.inl rfl)
      (by rw [scanContext_rex _ _ hr]; exact hrex.operand_size s.DS)
      (by rw [scanContext_rex _ _ hr]; rfl) (by rw [scanContext_rex _ _ hr]; rfl)
      (by rw [scanContext_rex _ _ hr]; rfl) reg am hv
      (by rw [scanContext_rex _ _ hr]; exact (AddrContext.rex _ _ am hx hb).toSeg)
      code low v (by rw [scanContext_rex _ _ hr]; exact read)
    simp only [scanContext_rex _ _ hr] at step
    rw [← narrowWrite]
    exact step
  | r8 reg am hv hx hb =>
    have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_byte_step_of_read s ready []
      (by simp) (by simp) rfl rfl rfl reg am hv (AddrContext.legacy _ am hx hb).toSeg
      code low v read
    dsimp only at step
    have hdst : Operand.gpr8 (gprNumber (scanContext s.DS (PrefixSegments.ofState s) []).rex_r4
        (scanContext s.DS (PrefixSegments.ofState s) []).rex_r3 reg)
        (byteRex (scanContext s.DS (PrefixSegments.ofState s) [])) = Operand.byteReg reg := rfl
    rw [hdst] at step
    simp only [writeResult_byteReg, Operand.read_reg64] at step
    exact step
  | r16 reg am hv hx hb =>
    rw [← narrowWrite]
    exact IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_narrow_step_of_read s ready [0x66]
      (by simpa using scanPrefix_66) (by simp) 16 (.inr rfl) rfl rfl rfl rfl reg am hv
      (AddrContext.osz _ am hx hb).toSeg code low v read
  | r16Rex rex hrex reg am hv hx hb =>
    have hr := hrex.rexPrefix
    have step := IRQ.Library.Kernel.Proofs.Direct.UserStepBus.mov_narrow_step_of_read s ready [0x66,rex]
      (by simp [scanPrefix_66, hr.scanPrefix]) (by simp) 16 (.inr rfl)
      (by rw [scanContext_66_rex _ _ hr]; exact hrex.operand_size_osz s.DS)
      (by rw [scanContext_66_rex _ _ hr]; rfl) (by rw [scanContext_66_rex _ _ hr]; rfl)
      (by rw [scanContext_66_rex _ _ hr]; rfl) reg am hv
      (by rw [scanContext_66_rex _ _ hr]; exact (AddrContext.oszRex _ _ am hx hb).toSeg)
      code low v (by rw [scanContext_66_rex _ _ hr]; exact read)
    simp only [scanContext_66_rex _ _ hr] at step
    rw [← narrowWrite]
    exact step

theorem loadBusForms : LoadBusForms := by
  intro inst live i s A bytes am len n dst update form
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mapped cov
  have size : bytes.length = len ∧ 0 < len ∧ len ≤ 15 := by
    have h := am.tail_length_le
    cases form <;> simp only [List.length_cons] <;> omega
  have low : s.RIP.toNat + len ≤ memoryLimit Uart.Bus := by
    rw [← size.1]
    exact hc.below (by omega) (by omega)
  let t := afterFetches (beforeFetch s) (len + 1)
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have w : UserAccess.Width n := by cases form <;> unfold UserAccess.Width <;> decide
  have hi : lin.toNat + n / 8 ≤ 2^47 := by
    have := w.bounds
    have m : lin.toNat + 0 < 2^32 + 2^26 := (mapped 0 this.1).2.1
    omega
  let seg := nullDataSegment (if am.isStack then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin :=
    UserAccess.nullSegment _ sc sm ss lin
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin n) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin n) lin) :=
    linear_normal _ _ (k := n / 8) rfl (endpoints_low hi w.bounds.1)
  have read := logicalReadAny (A := A) ht model.window backed hs w .Normal_Alignment lr mapped cov
  have step := loadForm_step_of_read s ready form hc.bytesAt low _ read
  refine ⟨_,step,armed_of_fixedPart ready (fixedPart_afterStep_load _ _ _ _ _) rfl,
    IRQ.Library.X86Proofs.afterStep_load_rip ready _ _ _ _,?_,trivial,
    AgreesExcept.afterStep_load s _ _ _ _⟩
  show Operand.read _ _ = _
  rw [Operand.read_afterStep]
  exact Operand.read_writeResult_self _ _ _ _

end Kernel.Proofs.Direct.UserStepBus
