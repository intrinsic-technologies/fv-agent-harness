import Kernel.Proofs.FxStateRestore
import Kernel.Proofs.ScheduleRunSwitch
import Kernel.Proofs.RoleLoaderStatic
import Kernel.Spec.Guarantees.Transport

namespace Kernel.Proofs.Direct.FxState
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Statement
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxHeartbeats 375000
set_option maxRecDepth 8192

abbrev slot (i : Fin 16) := Transport.proc KernelLinkMap.pinned i

theorem slot_bounds (i : Fin 16) :
    0x20d210 ≤ (slot i).toNat ∧ (slot i).toNat + 512 ≤ 0x62a9f0 ∧
    (slot i).toNat % 16 = 0 := by
  change 0x20d210 ≤ (BitVec.ofNat 64 (0x20d210 + 912*i.val)).toNat ∧
    (BitVec.ofNat 64 (0x20d210 + 912*i.val)).toNat + 512 ≤ 0x62a9f0 ∧
    (BitVec.ofNat 64 (0x20d210 + 912*i.val)).toNat % 16 = 0
  rw [addr_nat (by omega)]
  omega

theorem slot_part (i : Fin 16) (d n : Nat) (fits : d+n ≤ 512) :
    Inside Workspace (slot i + BitVec.ofNat 64 d) n := by
  obtain ⟨lo,hi,_⟩ := slot_bounds i
  have limit : (slot i).toNat + 512 ≤ 0x62a9c6 := by
    change (BitVec.ofNat 64 (0x20d210 + 912*i.val)).toNat + 512 ≤ 0x62a9c6
    rw [addr_nat (by omega)]
    omega
  have a := addr_sum (slot i) d (by omega)
  exact ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩

def ValidSlot (m : Ram) (i : Fin 16) : Prop :=
  ValidMXCSR (memLoad m (slot i + 24) 32)

theorem valid_loaded {m : Ram} {i : Fin 16} (image : RoleLoader.Fx m (slot i)) :
    ValidSlot m i := by
  unfold ValidSlot
  rw [image.mxcsr]
  exact valid_initial

def slotOperands (bus : Uart.Bus) (i : Fin 16) : Operands :=
  let v := operands bus (slot i)
  {v with st := fun j => v.st (j%8), xmm := fun j => v.xmm (j%16)}

theorem slot_loaded (bus : Uart.Bus) (i : Fin 16) :
    Loaded bus (slot i) (slotOperands bus i) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro j hj
    simp only [slotOperands,Nat.mod_eq_of_lt hj]
    rfl
  · intro j hj
    simp only [slotOperands,Nat.mod_eq_of_lt hj]
    rfl

def slotResult (s : BusCpu) (i : Fin 16) : BusCpu :=
  restoreResult (slotOperands s.external i) s

variable [inst : Bindings] {s : BusCpu}

theorem slot_mapping (h : Schedule.Input s) (i : Fin 16) :
    Mapping s (nullDataSegment s.DS) (slot i) := by
  have core := h.core
  refine ⟨core,SegAccess.nullData _ (core.seg false).1 (core.seg false).2,?_⟩
  intro d n fits
  have part := slot_part i d n fits
  exact ⟨part.1,part.2.1,fun j hj => h.present _ (.inl (part.byte j hj))⟩

theorem restore_input (h : Schedule.Input s) (v : Operands) :
    Schedule.Input (restoreResult v s) := by
  have fixed := restoreResult_fixed v s h.armed.ready
  have a := h.armed.cpu
  have q := h.armed.ready
  refine ⟨⟨⟨a.cs,a.efer,a.cr4,a.debug,a.aet⟩,
    ⟨?_,q.active,q.sti,q.movss,q.singleStep,q.taskSwitch,q.breakpoint,q.busLock,
      q.tf,q.rf,rfl,q.msr⟩,h.armed.features.of_sameControls (SameControls.of_fixedPart fixed),
      h.core.transfer_eq fixed rfl⟩,h.code,h.present⟩
  exact q.event

theorem restore_slot (h : Schedule.Input s) (pc : s.RIP = 0x2074c0)
    (i : Fin 16) (src : s.GPR[7] = slot i) (image : ValidSlot s.external.ram i) :
    let t := slotResult s i
    X86.Machine.step s = some (.next t) ∧ Schedule.Input t ∧
      Realizes s t ⟨0x2074c4,s.GPR,s.RFLAGS,.none⟩ ∧
      t.MXCSR = memLoad s.external.ram (slot i + 24) 32 ∧ ValidMXCSR t.MXCSR := by
  let v := slotOperands s.external i
  have mx : v.mxcsr = memLoad s.external.ram (slot i + 24) 32 :=
    BusMemory.load_ram _ _ _ (slot_part i 24 4 (by decide)).1
  have valid : ValidMXCSR v.mxcsr := mx.symm ▸ (show ValidMXCSR _ from image)
  have mach := h.core.machine
  have run := restore_step h.armed pc (restore_code.fetch h.code)
    (show 0x2074c0 + 4 ≤ 2^30 by decide) mach.cr0
    mach.cr4 (linear48 mach.env) src (slot_mapping h i) (slot_loaded s.external i)
    (slot_bounds i).2.2 valid
  exact ⟨run,restore_input h v,
    ⟨restoreResult_fixed v s h.armed.ready,restoreResult_pc v s h.armed.ready pc,
      rfl,rfl,rfl,restoreResult_port v s⟩,mx,valid⟩

end Kernel.Proofs.Direct.FxState
