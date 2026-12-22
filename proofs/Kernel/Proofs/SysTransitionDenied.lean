import Kernel.Proofs.SysTransitionArguments
import Kernel.Proofs.ProcessRunRoles

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {i : Fin 16} {x y z : View} {ret err : Addr}

def denied : Addr := 0xffffffffffffffff
def noSys : Addr := 0xffffffffffffffda

structure Rejected (x : View) (ret err : Addr) (z : View) : Prop where
  pc : z.pc = ret
  value : z.regs[0] = err
  sp : z.regs[4] = x.regs[4]+8
  bp : z.regs[5] = x.regs[5]
  proc : z.regs[7] = x.regs[7]
  keep : KeepsRegs [0,1,2,4,6,8,9] x.regs z.regs
  mem : z.ram = pushed x

theorem reject (call : Caller i ret x) (h : Held x y) (ip : y.pc = 0x208298)
    (value : y.regs[0] = err) : Cert 2 y (Rejected x ret err) := by
  have top : Inside Inputs (y.sp+8) 8 := h.top.symm ▸ call.top
  have word : memLoad y.ram (y.sp+8) 64 = ret := by
    rw [h.mem]
    erw [h.top]
    exact call.returnWord
  refine (epilogue ip (h.stack call) top word call.low).weaken ?_
  rintro z ⟨pc,regs,mem,result,sp,bp,proc⟩
  refine ⟨pc,result.trans value,?_,bp.trans h.restore,proc.trans h.proc,?_,mem.trans h.mem⟩
  · rw [sp,← h.top,BitVec.add_assoc]
    rfl
  intro j hj keep
  by_cases eq : j = 5
  · subst j
    exact bp.trans h.restore
  have saved := h.preserved j hj (by simp at keep ⊢; omega)
  have p := popped_keep y j hj (by simp at keep ⊢; omega)
  have ne : 4 ≠ j := by simp at keep; omega
  simp [regs,returned,ne,p,saved]

theorem unknown (call : Caller i ret x) (large : 37 ≤ (number x).toNat) :
    Cert 8 x (Rejected x ret noSys) := by
  apply Cert.bind (m := 2) (prologue call)
  intro y h
  exact reject call h.held (h.pc.trans (by simp [checkPc,Nat.not_lt.mpr large])) h.error

def afterPointer (p : Addr) : Addr := if p = 0x20d210 then 0x2084a2 else 0x208298

theorem pointer_choice (p : Addr) :
    (if condHolds 5 (cmpSpec p 0x20d210) then (0x208298 : Addr) else 0x2084a2) =
      afterPointer p := by
  rw [neq_branch]
  by_cases h : p = 0x20d210 <;> simp [afterPointer,h]

theorem pointer_check (h : Selected 0x20848e x y) :
    Cert 3 y (fun z => Selected (afterPointer x.regs[7]) x z ∧ z.regs[0] = denied) := by
  apply Cert.atPc h.pc
  slot_step ip20848e with []
  slot_step ip208495 with []
  refine Cert.jcc32 ip20849c 0x208298 0x2084a2 (by decide +kernel) (by decide) (by decide) rfl ?_
  apply Cert.done
  refine ⟨⟨⟨⟨?_,?_,?_,h.mem⟩,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · simp [h.sp]
  · simp [h.proc]
  · intro j hj keep
    have prior := h.preserved j hj keep
    simp at keep
    simp [prior,Ne.symm keep.1]
  · simp [h.first]
  · simp [h.second]
  · simp [h.third]
  · change (if condHolds 5 (StatusFlags.ofRFLAGS
        ((cmpSpec y.regs[7] 0x20d210).store y.flags)) then
          (0x208298 : Addr) else 0x2084a2) = _
    rw [StatusFlags.ofRFLAGS_store,h.proc,pointer_choice]
  · simp [h.nr]
  · simp [denied]

theorem proc_zero (i : Fin 16) :
    Transport.proc KernelLinkMap.pinned i = 0x20d210 ↔ i = 0 := by
  exact (by decide +kernel : ∀ j : Fin 16,
    Transport.proc KernelLinkMap.pinned j = 0x20d210 ↔ j = 0) i

theorem raw_denied (call : Caller i ret x) (nr : ServiceNumber (number x))
    (other : i ≠ 0) : Cert 24 x (Rejected x ret denied) := by
  apply Cert.bind (m := 5) (select_service call nr)
  intro y h
  apply Cert.bind (m := 2) (pointer_check h)
  rintro z ⟨hz,value⟩
  have ip : z.pc = 0x208298 := by
    rw [hz.pc,afterPointer,call.proc]
    exact ite_eq_right fun eq => other ((proc_zero i).mp eq)
  exact reject call hz.toHeld ip value

variable [Kernel.Proofs.NetworkConfig]

theorem raw_denied_at {s : TraceStates} {j : Nat}
    (call : Caller i ret x)
    (roles : Direct.ProcessRun.Roles s j)
    (entered : Transport.entered pin s j i)
    (ready : Transport.procField KernelLinkMap.pinned (s j) i KernelLinkMap.pinned.procStateOff = 1)
    (current : ramReadU32 (s j).cpu.external KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32)
    (nonservice : ¬ Transport.service KernelLinkMap.pinned s j)
    (raw : ServiceNumber (regRax (s j).cpu))
    (savedNr : number x = regRax (s j).cpu) :
    Cert 24 x (Rejected x ret denied) := by
  apply raw_denied call (savedNr.symm ▸ raw)
  intro eq
  subst i
  exact nonservice (roles.active_service entered.2.1 ready current).1

end Kernel.Proofs.Direct.SlotModel.SysTransition
