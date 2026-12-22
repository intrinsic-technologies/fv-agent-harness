import Kernel.Proofs.SysTransitionArguments

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Dispatch
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {i : Fin 16} {x y z : View} {ret : Addr} {n : Nat}

def abi (x : View) (low : Addr) : ArgRegs :=
  ⟨x.regs[7],x.regs[6],x.regs[2],x.regs[1],x.regs[8],x.regs[9],x.regs[4],low⟩

def extra (x y : View) : Prop :=
  number x = 19 → y.regs[8] = saved x 0x228 ∧ y.regs[9] = saved x 0x238

structure Handler (x : View) (n : Nat) (ret : Addr) (z : View) : Prop where
  pc : z.pc = handler n
  args : ∀ low, SysArgs x.ram (abi x low) (abi z low)
  keep : KeepsRegs [0,1,2,6,8,9] x.regs z.regs
  mem : z.ram = pushed x
  word : memLoad z.ram z.regs[4] 64 = ret

theorem Args.restored (h : Args x y) : KeepsRegs [0,1,2,6,8,9] x.regs (popped y) := by
  intro j hj keep
  by_cases sp : j = 4
  · subst j
    exact (popped_sp y).trans h.top
  by_cases bp : j = 5
  · subst j
    exact (popped_bp y).trans h.restore
  exact (popped_keep y j hj (by simp [sp,bp])).trans
    (h.preserved j hj (by simp at keep ⊢; omega))

theorem call_handler (call : Caller i ret x) (h : Args x y) (more : extra x y)
    (valid : n < 37) (pc : y.pc = popSite n) :
    Cert 2 y (Handler x n ret) := by
  refine (to_handler n valid pc (h.stack call)).weaken ?_
  rintro z ⟨dest,regs,mem,_⟩
  have same : KeepsRegs [0,1,2,6,8,9] x.regs z.regs := regs ▸ h.restored
  have sp := same 4 (by decide) (by decide)
  have stable (j : Nat) (hj : j < 32) (h45 : j ∉ [4,5]) : z.regs[j] = y.regs[j] := by
    rw [regs]
    exact popped_keep y j hj h45
  refine ⟨dest,?_,same,mem.trans h.mem,?_⟩
  · intro low
    refine ⟨same 7 (by decide) (by decide),(stable 6 (by decide) (by decide)).trans h.first,
      (stable 2 (by decide) (by decide)).trans h.second,
      (stable 1 (by decide) (by decide)).trans h.third,?_,sp,rfl⟩
    intro nr
    exact ⟨(stable 8 (by decide) (by decide)).trans (more nr).1,
      (stable 9 (by decide) (by decide)).trans (more nr).2⟩
  · rw [sp,mem,h.mem,call.returnWord]

theorem mmap_arguments (call : Caller i ret x) (h : Selected 0x208444 x y) :
    Cert 2 y (fun z => Args x z ∧ extra x z ∧ z.pc = popSite 19) := by
  apply Cert.atPc h.pc
  slot_step ip208444 with [h.proc]
  · exact call.field (off := 0x228) (by decide)
  slot_step ip20844b with [h.proc]
  · exact call.field (off := 0x238) (by decide)
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_,h.mem⟩,?_,?_,?_⟩,fun _ => ⟨?_,?_⟩,rfl⟩
  · simp [h.sp]
  · simp [h.proc]
  · intro j hj keep
    have prior := h.preserved j hj keep
    have a : 8 ≠ j := by simp at keep; omega
    have b : 9 ≠ j := by simp at keep; omega
    simp [prior,a,b]
  · simp [h.first]
  · simp [h.second]
  · simp [h.third]
  · simpa [h.mem,bump] using call.read (off := 0x228) (by decide)
  · simpa [h.mem,bump] using call.read (off := 0x238) (by decide)

theorem mmap (call : Caller i ret x) (nr : number x = 19) : Cert 23 x (Handler x 19 ret) := by
  have path : Route 0x2082af 0x208444 (number x) 10 := nr.symm ▸ routeMmap
  apply Cert.bind (m := 4) (select call (by rw [nr]; decide) path)
  intro y h
  apply Cert.bind (m := 2) (mmap_arguments call h)
  rintro z ⟨args,more,pc⟩
  exact call_handler call args more (by decide) pc

theorem simple_pop (nr : Addr) (small : nr.toNat < 34) (other : nr ≠ 19) :
    popSite nr.toNat = landing nr.toNat := by
  have ne : nr.toNat ≠ 19 := fun eq => other (BitVec.eq_of_toNat_eq eq)
  exact (by decide +kernel : ∀ j : Fin 34, j.val ≠ 19 →
    popSite j.val = landing j.val) ⟨_,small⟩ ne

theorem ordinary (call : Caller i ret x) (small : (number x).toNat < 34) :
    ∃ cost, Cert cost x (Handler x (number x).toNat ret) := by
  by_cases nr : number x = 19
  · rw [nr]
    exact ⟨23,mmap call nr⟩
  have valid : (number x).toNat < 37 := by omega
  obtain ⟨cost,path⟩ := select_number call valid
  refine ⟨cost+2,path.bind ?_⟩
  intro y h
  exact call_handler call h.toArgs (fun eq => (nr eq).elim) valid
    (h.pc.trans (simple_pop _ small nr).symm)

end Kernel.Proofs.Direct.SlotModel.SysTransition
