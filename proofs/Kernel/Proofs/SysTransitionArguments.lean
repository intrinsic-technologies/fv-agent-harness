import Kernel.Proofs.SysTransitionPrologue
import Kernel.Proofs.SysTransitionHandlers
import Kernel.Proofs.KernelTables.DispatchContract

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {i : Fin 16} {x y z : View} {ret dst : Addr} {cost : Nat}

structure Held (x y : View) : Prop where
  sp : y.regs[4] = x.regs[4]-8
  proc : y.regs[7] = x.regs[7]
  preserved : KeepsRegs [0,1,2,4,5,6,8,9] x.regs y.regs
  mem : y.ram = pushed x

structure Args (x y : View) : Prop extends Held x y where
  first : y.regs[6] = saved x 0x248
  second : y.regs[2] = saved x 0x250
  third : y.regs[1] = saved x 0x258

structure Selected (dst : Addr) (x y : View) : Prop extends Args x y where
  pc : y.pc = dst
  nr : y.regs[8] = number x

theorem Checked.held (h : Checked x y) : Held x y :=
  ⟨h.sp,h.keep 7 (by decide) (by decide),h.keep.mono (by simp),h.mem⟩

theorem Held.stack (h : Held x y) (call : Caller i ret x) : Inside Inputs y.sp 8 := by
  change Inside Inputs y.regs[4] 8
  rw [h.sp]
  exact call.stack.mono fun _ hp => hp.input

theorem Held.top (h : Held x y) : y.sp+8 = x.regs[4] := by
  change y.regs[4]+8 = _
  rw [h.sp,BitVec.sub_add_cancel]

theorem Held.restore (h : Held x y) : memLoad y.ram y.sp 64 = x.regs[5] := by
  change memLoad y.ram y.regs[4] 64 = _
  rw [h.sp,h.mem]
  exact read_back _ _ _ (by decide) (by decide)

theorem load_arguments (call : Caller i ret x) (h : Checked x y) (valid : (number x).toNat < 37) :
    Cert 3 y (Selected 0x2082af x) := by
  have ip : y.pc = 0x20829a := h.pc.trans (by simp [checkPc,valid])
  have proc := h.held.proc
  apply Cert.atPc ip
  slot_step ip20829a with [proc]
  · exact call.field (off := 0x248) (by decide)
  slot_step ip2082a1 with [proc]
  · exact call.field (off := 0x250) (by decide)
  slot_step ip2082a8 with [proc]
  · exact call.field (off := 0x258) (by decide)
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_,h.mem⟩,?_,?_,?_⟩,rfl,?_⟩
  · simp [h.sp]
  · simp [proc]
  · intro j hj keep
    have prior := h.held.preserved j hj keep
    simp at keep
    simp [prior,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2.2.2.1]
  · simpa [h.mem,bump] using call.read (off := 0x248) (by decide)
  · simpa [h.mem,bump] using call.read (off := 0x250) (by decide)
  · simpa [h.mem,bump] using call.read (off := 0x258) (by decide)
  · simp [h.nr]

theorem Selected.travel {pc : Addr} (h : Selected pc x y)
    (route : Route pc dst (number x) cost) : Cert cost y (Selected dst x) := by
  refine (route h.pc h.nr).weaken ?_
  rintro z ⟨ip,regs,ram⟩
  exact ⟨⟨⟨regs ▸ h.sp,regs ▸ h.proc,regs ▸ h.preserved,ram.trans h.mem⟩,
    regs ▸ h.first,regs ▸ h.second,regs ▸ h.third⟩,ip,regs ▸ h.nr⟩

theorem select (call : Caller i ret x) (valid : (number x).toNat < 37)
    (route : Route 0x2082af dst (number x) cost) :
    Cert (9+cost) x (Selected dst x) := by
  have args : Cert 9 x (Selected 0x2082af x) :=
    (prologue call).bind (m := 3) fun _ h => load_arguments call h valid
  exact args.bind fun _ h => h.travel route

theorem select_raw (call : Caller i ret x) (nr : number x = 34 ∨ number x = 35) :
    Cert 19 x (Selected 0x20848e x) := by
  apply select (cost := 10) call
  · rcases nr with a|a <;> rw [a] <;> decide
  · rcases nr with a|a
    · rw [a]; exact routeNetTx
    · rw [a]; exact routeNetRx

/-- These three operations must pass the saved-caller and live service checks. -/
def ServiceNumber (nr : Addr) : Prop := (nr = 34 ∨ nr = 35) ∨ nr = 36

theorem ServiceNumber.of_toNat {nr : Addr}
    (h : (nr.toNat = 34 ∨ nr.toNat = 35) ∨ nr.toNat = 36) : ServiceNumber nr :=
  h.imp (fun raw => raw.imp (fun a => BitVec.eq_of_toNat_eq a)
    (fun a => BitVec.eq_of_toNat_eq a)) (fun a => BitVec.eq_of_toNat_eq a)

theorem select_service (call : Caller i ret x) (nr : ServiceNumber (number x)) :
    Cert 19 x (Selected 0x20848e x) := by
  rcases nr with raw | token
  · exact select_raw call raw
  exact select call (by rw [token]; decide) (cost := 10) (token.symm ▸ routeReadApiToken)

theorem select_number (call : Caller i ret x) (valid : (number x).toNat < 37) :
    ∃ n, Cert n x (Selected (landing (number x).toNat) x) := by
  obtain ⟨cost,path⟩ := routed _ valid
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at path
  exact ⟨_,select call valid path⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
