import Kernel.Proofs.Readback
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev lm := KernelLinkMap.pinned
abbrev entryAddr (i : Fin 16) := Transport.proc lm i
abbrev fieldAddr (i : Fin 16) (off : Nat) := entryAddr i + BitVec.ofNat 64 off

theorem field_nat (i : Fin 16) {off : Nat} (ho : off ≤ 912) :
    (fieldAddr i off).toNat = 0x20d210 + 912 * i.val + off := by
  change (BitVec.ofNat 64 (0x20d210 + 912 * i.val) + BitVec.ofNat 64 off).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]

theorem field_workspace (i : Fin 16) {off n : Nat} (ho : off + n ≤ 912) :
    Inside Workspace (fieldAddr i off) n := by
  unfold Inside
  rw [field_nat i (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem field_load (b : PlatformState) (i : Fin 16) {off : Nat} (ho : off + 4 ≤ 912) :
    memLoad b.cpu.external (fieldAddr i off) 32 = (Transport.procField lm b i off).toBitVec := by
  let bus : Uart.Bus := ⟨b.cpu.external,0,[],[]⟩
  have lo := (field_workspace i ho).1
  exact (BusMemory.load_ram bus (fieldAddr i off) 32 lo).symm.trans
    (BusMemory.load_dword bus (fieldAddr i off) lo)

theorem ip201e50 : Site 0x201e50 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e51 : Site 0x201e51 (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip201e54 : Site 0x201e54 (Form.load32 0 (.base 7 (.d32 0x2b4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip201e5a : Site 0x201e5a (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _, by decide +kernel, by intro s t; rfl⟩

theorem ip201e5b : Site 0x201e5b Form.ret :=
  ⟨Form.ret_ok, Form.ret_local, by decide +kernel, by intro s t; rfl⟩

abbrev Regs := Vector Addr 32

structure GetpidPost (rs : Regs) (fl : Addr) (m : Ram) (pid : BitVec 32) (x : View) : Prop where
  pc : x.pc = 0x200cae
  sp : x.regs[4] = 0x123ff20
  result : x.regs[0] = pid.setWidth 64
  rest : ∀ j : Nat, ∀ h : j < 32, j ≠ 0 → j ≠ 4 → x.regs[j] = rs[j]
  flags : x.flags = fl
  memory : x.ram = memStore m 0x123ff10 rs[5]

theorem getpid (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    Cert 5 ⟨0x201e50,rs,fl,m⟩
      (GetpidPost rs fl m (memLoad m (fieldAddr i lm.procPidOff) 32)) := by
  have returnWord : memLoad (memStore m 0x123ff10 rs[5]) 0x123ff18 64 = 0x200cae :=
    (read_past _ _ _ _ _ (by decide)).trans ret
  have readPid : memLoad (memStore m 0x123ff10 rs[5]) (entryAddr i + 692) 32 =
      memLoad m (fieldAddr i lm.procPidOff) 32 := by
    apply read_past
    change Separate 0x123ff10 8 (fieldAddr i 692) 4
    unfold Separate
    rw [field_nat i (by decide)]
    simp
    omega
  direct_step ip201e50
  · direct_guard [sp]
  direct_step ip201e51
  direct_step ip201e54
  · rw [caller]
    exact (field_workspace i (off := 692) (n := 4) (by decide)).mono fun _ h => .inl h
  direct_step ip201e5a
  · direct_guard [sp]
  direct_step ip201e5b
  · direct_guard [sp]
  apply Cert.done
  simp only [sp,caller]
  refine ⟨returnWord,by simp,?_,?_,rfl,rfl⟩
  · simpa using congrArg (BitVec.setWidth 64) readPid
  · intro j hj h0 h4
    by_cases h5 : j = 5
    · subst j
      simp [word64_at]
    · simp [Ne.symm h0,Ne.symm h4,Ne.symm h5]

end Kernel.Proofs.Direct.ProcessRun
