import Kernel.Proofs.SlotModel
import Kernel.Proofs.ProcessRunDenial
import Kernel.Proofs.ProcessRunDenialSites

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

slot_rule ProcessRun.cmpDword_ok
slot_rule ProcessRun.ip201e50
slot_rule ProcessRun.ip201e51
slot_rule ProcessRun.ip201e54
slot_rule ProcessRun.ip201e5a
slot_rule ProcessRun.ip201e5b
slot_rule ProcessRun.ip2015d4
slot_rule ProcessRun.ip2015db
slot_rule ProcessRun.ip201980
slot_rule ProcessRun.ip201981
slot_rule ProcessRun.ip201984
slot_rule ProcessRun.ip201986
slot_rule ProcessRun.ip201988
slot_rule ProcessRun.ip20198a
slot_rule ProcessRun.ip20198c
slot_rule ProcessRun.ip20198d
slot_rule ProcessRun.ip201ac7
slot_rule ProcessRun.ip201ace
slot_rule ProcessRun.ip201ad1
slot_rule ProcessRun.ip201ad5
slot_rule ProcessRun.ip201ad6
slot_rule ProcessRun.ip201ad8
slot_rule ProcessRun.ip201ada
slot_rule ProcessRun.ip201adc
slot_rule ProcessRun.ip201ade
slot_rule ProcessRun.ip201adf
slot_rule ProcessRun.ip2013f0
slot_rule ProcessRun.ip2013f7
slot_rule ProcessRun.ip201991
slot_rule ProcessRun.ip201998
slot_rule ProcessRun.checkCap

namespace ProcessRun
open Kernel.Proofs.Direct.ProcessRun

theorem proc_input (i : Fin 16) {off n : Nat} (ho : off + n ≤ 912) :
    Inside Inputs (fieldAddr i off) n :=
  (Direct.ProcessRun.field_workspace i ho).mono fun _ h => .inl h

theorem proc_write (i : Fin 16) {off n : Nat} (ho : off + n ≤ 912) :
    Inside Workspace (fieldAddr i off) n := by
  unfold Inside
  rw [field_nat i (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

theorem getpid (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (caller : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    Cert 5 ⟨0x201e50,rs,fl,m⟩
      (GetpidPost rs fl m (memLoad m (fieldAddr i lm.procPidOff) 32)) := by
  have readPid : memLoad (memStore m 0x123ff10 rs[5]) (entryAddr i + 692) 32 =
      memLoad m (fieldAddr i lm.procPidOff) 32 := by
    apply read_past
    change Separate 0x123ff10 8 (fieldAddr i 692) 4
    unfold Separate
    rw [field_nat i (by decide)]
    simp
    omega
  slot_step ip201e50 with [sp]
  · slot_guard [sp]
  slot_step ip201e51 with [sp]
  slot_step ip201e54 with [sp]
  · rw [caller]
    exact (field_workspace i (off := 692) (n := 4) (by decide)).mono fun _ h => .inl h
  slot_step ip201e5a with [sp]
  · slot_guard [sp]
  slot_step ip201e5b with [sp]
  · slot_guard [sp]
  apply Cert.done
  simp only [caller]
  refine ⟨ret,by simp,?_,?_,rfl,rfl⟩
  · simpa using congrArg (BitVec.setWidth 64) readPid
  · intro j hj h0 h4
    by_cases h5 : j = 5
    · subst j
      simp
    · simp [Ne.symm h0,Ne.symm h4,Ne.symm h5]

theorem forkCheck (rs : Regs) (fl : Addr) (m : Ram) (i : Fin 16) (caller : rs[7] = entryAddr i) :
    Cert 2 ⟨0x2013f0,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 712) 32) 0x2015d4 0x2013fd) :=
  checkCap ip2013f0 ip2013f7 _ _ rfl (by decide +kernel) rfl (by decide) rs fl m _
    (by rw [caller]; rfl) (proc_input i (by decide))

end ProcessRun

end Kernel.Proofs.Direct.SlotModel
