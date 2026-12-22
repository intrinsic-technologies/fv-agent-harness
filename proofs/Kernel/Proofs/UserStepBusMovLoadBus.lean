import Kernel.Proofs.UserStepBusMovLoad
import Kernel.Proofs.UserStepBusArmedNext
import X86Proofs.Instructions.MovLoad.Step
import X86Proofs.Instructions.MovLoad.Triple

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped startVA)
open X86.UserProcess (CodeMap codeRange)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

section Step
variable {σ : Type} [PhysicalMemory σ]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ]

theorem mov_r64_m64_step_of_read [Bindings] [MemoryModel σ] (s : X86.State σ)
    (h : ReadyToStep s) (rex : UInt8) (hrex : RexWPrefix rex.toBitVec) (reg : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : rexX rex.toBitVec = am.rexX)
    (hb : rexB rex.toBitVec = am.rexB)
    (hcode : BytesAt s s.RIP (rex :: 0x8B :: am.modrm reg :: am.tail))
    (hlow : s.RIP.toNat + (3 + am.tail.length) ≤ memoryLimit σ) (v : BitVec 64)
    (hread : (Logical_Mem_Read (nullDataSegment (if am.isStack = true then s.SS else s.DS))
        (am.addrAt s (3 + am.tail.length)) 64 .Memory_Read .Normal_Alignment false).run
        (afterFetches (beforeFetch s) (3 + am.tail.length + 1)) =
      (.ok v, dataAccess (afterFetches (beforeFetch s) (3 + am.tail.length + 1)) "load")) :
    let dst : Operand 64 := .reg (gprNumber 0 (rexR rex.toBitVec) reg)
    X86.Machine.step s translation events = some (.next (afterStep s (3 + am.tail.length) fun t =>
      writeResult (dataAccess t "load") dst (movSpec v)
        (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))))) := by
  intro dst
  have hlow' : s.RIP.toNat + (rex :: 0x8B :: am.modrm reg :: am.tail).length ≤ memoryLimit σ := by
    simp only [List.length_cons]; omega
  have hdecode := decodeLegacy0_run_of_rex_8B_memory s h rex (am.modrm reg)
    (by rw [AddrMode.modrmMod_modrm]; exact am.mod_ne_three) am.tail hcode hlow'
  simp only [AddrMode.modrmMod_modrm, AddrMode.modrmReg_modrm, AddrMode.modrmRm_modrm] at hdecode
  have hc : BytesAt (beforeFetch s) (beforeFetch s).RIP (rex :: 0x8B :: am.modrm reg :: am.tail) :=
    hcode
  have hea := effectiveAddress_run_data (beforeFetch s) 4 h.fetchReady am hv
    (rexContext s.DS rex.toBitVec) (AddrContext.rex _ _ am hx hb) hc hlow' 3
    (fun j _ => getElem?_cons3 _ _ _ _ j) (by simp; omega) (by have := am.tail_length_le; omega)
  rw [show 4 + am.tail.length = 3 + am.tail.length + 1 by omega] at hea
  replace hea : (Effective_Address 64 (rexContext s.DS rex.toBitVec) am.mod am.rm 1
      (BitVec.add s.RIP 3#64)).run (afterFetches (beforeFetch s) 4) =
      (.ok (am.offset (beforeFetch s), nullDataSegment (if am.isStack = true then s.SS else s.DS),
        BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)), am.isRip, am.baseUsesRsp),
        afterFetches (beforeFetch s) (3 + am.tail.length + 1)) := hea
  let t := afterFetches (beforeFetch s) (3 + am.tail.length + 1)
  have hmode : In64BitMode t := in64BitMode_of_flatCode64 h.cpu.cs h.cpu.efer.lma
  have haddr : am.addr (beforeFetch s) (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length))) =
      am.addrAt s (3 + am.tail.length) := AddrMode.addr_of_gpr rfl _
  have hrip := handleRIPRelativeAddress_addrMode_run am (beforeFetch s)
    (BitVec.add s.RIP (BitVec.ofNat 64 (3 + am.tail.length)))
  rw [haddr] at hrip
  rw [mov_r64_m_form_of_read _ t _ _ _ _ _ (hrex.operand_size s.DS) rfl rfl _ _ _ _ _ hea hrip
    v hread hmode] at hdecode
  apply eq_of_finishDecoded (fun t : X86.State σ => some (StepResult.next (finishStep t)))
  · exact h.ready.repeatClear
  exact step_rex_legacy0 s _ h rex 0x8B _ hrex.rexPrefix
    (legacyOpcode_of_check _ ⟨by decide, by decide⟩) hcode hlow' hdecode (hmode.of_cs_lma_eq rfl rfl)

end Step

irq_rule Kernel.Proofs.Direct.UserStepBus.mov_r64_m64_step_of_read
irq_rule X86Proofs.afterStep_load_rip

theorem endpoints_low {v : Addr} {k : Nat} (h : v.toNat + k ≤ 2^47) (hk : 0 < k) :
    UserAccess.endpoints v k = true := by
  have hv := v.isLt
  have e : (v + BitVec.ofNat 64 k - 1#64).toNat = v.toNat + k - 1 := by
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have c1 : UserAccess.canonical48 v = true := Except.ok.inj
    ((UserAccess.position v).symm.trans ((RunNmi.canonical48 _).mpr (.inl (by omega))))
  have c2 : UserAccess.canonical48 (v + BitVec.ofNat 64 k - 1#64) = true := Except.ok.inj
    ((UserAccess.position _).symm.trans ((RunNmi.canonical48 _).mpr (.inl (by rw [e]; omega))))
  unfold UserAccess.endpoints
  rw [c1,c2]
  rfl

theorem linear_normal (l : Address_Translation) (a : Addr) {k : Nat}
    (hn : l.num_bytes = (k : Int)) (ep : UserAccess.endpoints a k = true) :
    UserAccess.linearResult l a .Normal_Alignment = .ok (UserAccess.linearize l a) := by
  have e : (k : Int).toNat = k := by omega
  unfold UserAccess.linearResult
  rw [hn,e,ep]
  rfl

def viewOf (A : AddressSpace) (s : BusCpu) : X86.State (Kernel.Spec.Machine.View A) :=
  {s with external := ⟨s.external.ram⟩}

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

end Kernel.Proofs.Direct.UserStepBus
