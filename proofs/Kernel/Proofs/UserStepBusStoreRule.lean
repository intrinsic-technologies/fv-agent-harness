import Kernel.Proofs.UserStepBusStoreForms

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open X86.UserProcess (codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def StoreWrite {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ]
    (s : X86.State σ) (am : AddrMode) (len : Nat) {n : Nat} (v : BitVec n)
    (u : X86.State σ) : Prop :=
  (Logical_Mem_Write (size := n)
    (nullDataSegment (if am.isStack = true then s.SS else s.DS)) (am.addrAt s len) v
    .Normal_Alignment false false .Memory_Type_Unknown false).run
    (withNextIP (afterFetches (beforeFetch s) (len + 1))
      (BitVec.add s.RIP (BitVec.ofNat 64 len))) = (.ok (), u)

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem storeForm_of_write [inst : Bindings] {s : BusCpu} {A : AddressSpace}
    {bytes : List UInt8} {am : AddrMode} {len n : Nat} {v : BitVec n}
    (w : UserAccess.Width n) (size : bytes.length = len) (pos : 0 < len) (bound : len ≤ 15)
    (decode : letI := userFetchModel live i
              IRQ.Armed s → BytesAt s s.RIP bytes →
              s.RIP.toNat + len ≤ @memoryLimit Uart.Bus _ (userLayout live i) →
              ∀ u, StoreWrite s am len v u →
                u.Repeat_String_Operation = false → u.CS = s.CS →
                u.IA32_EFER.LMA = s.IA32_EFER.LMA →
                X86.Machine.step s = some (.next (finishStep u))) :
    StoreForm live i s A bytes am len v := by
  letI := userFetchModel live i
  letI : MemoryLayout Uart.Bus := userLayout live i
  intro ready backed sc sm ss hc lin mapped cov
  have low := hc.below (by rw [size]; exact pos) (by rw [size]; omega)
  rw [size] at low
  let next := BitVec.add s.RIP (BitVec.ofNat 64 len)
  let t := withNextIP (afterFetches (beforeFetch s) (len + 1)) next
  have fixed : fixedPart t = fixedPart s := by
    simp only [t,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t := model.hw.transfer fixed (Frame.refl _)
  have wb := w.bounds
  have hi : lin.toNat + n / 8 ≤ 2^47 := by
    have last : lin.toNat + (n / 8 - 1) < 2^32 + 2^26 :=
      (mapped (n / 8 - 1) (by omega)).2.1
    omega
  let seg := nullDataSegment (if am.isStack = true then s.SS else s.DS)
  have hs : UserAccess.SegmentOK seg lin lin := UserAccess.nullSegment _ sc sm ss lin
  have lr : UserAccess.linearResult (UserAccess.logical t seg lin n) lin .Normal_Alignment =
      .ok (UserAccess.linearize (UserAccess.logical t seg lin n) lin) :=
    linear_normal _ _ (k := n / 8) rfl (endpoints_low hi wb.1)
  obtain ⟨b,hwr,ram,uart,status,ops,stores,inSlot⟩ := logicalWrite (A := A) ht model.window
    backed hs w lr mapped cov v .Memory_Type_Unknown false
  have step := decode ready hc.bytesAt low _ hwr ready.ready.repeatClear rfl rfl
  refine ⟨_,step,?_,quiet_of_fixedPart ready.ready ?_,?_,rfl,rfl,rfl,rfl,
    ram,uart,status,ops,stores,inSlot⟩
  · simp only [finishStep,t,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  · simp only [finishStep,t,withNextIP,fixedPart,afterFetches,beforeFetch,resetStepFields]
  · simp [finishStep,t,next,withNextIP,afterFetches,beforeFetch,resetStepFields,
      ready.ready.repeatClear,ready.ready.msr]

end Kernel.Proofs.Direct.UserStepBus
