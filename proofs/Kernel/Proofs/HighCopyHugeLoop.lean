import Kernel.Proofs.HighCopyZeroCalls
import Kernel.Proofs.SlotClear

namespace Kernel.Proofs.Direct.HighCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.PageTable
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

theorem ip207a20 : Site 0x207a20 (Form.lea 0x4b 7 (.sib 12 (some 13) 0 .none)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip207a24 : Site 0x207a24 (Form.addImm32 0x48 0xc7 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207a30 : Site 0x207a30 (Form.addImm32 0x49 0xc5 0x1000) :=
  ⟨Form.addImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207a37 : Site 0x207a37 (Form.cmpImm32 0x49 0xfd 0x1ff000) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207a3e : Site 0x207a3e (Form.jcc 2 0xe0) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def hugeNext (i : Nat) : Addr := if i = 512 then 0x207a40 else 0x207a20

structure HugeLoop (s p : Addr) (x : View) (i : Nat) (y : View) : Prop where
  pc : y.pc = hugeNext i
  base : y.regs[12] = p
  sp : y.regs[4] = s+16
  count : y.regs[13] = SlotInit.delta i
  regs : KeepsRegs [0,1,7,13] x.regs y.regs
  cleared : Bytes y.ram p.toNat (4096*i) (fun _ => 0)
  frame : Frame (offCall s p hugePageSize) x.ram y.ram
  keep : ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome

structure HugeArgs (p : Addr) (i : Nat) (y z : View) : Prop where
  pc : z.pc = 0x207a2b
  arg : z.regs[7] = p + bump (4096*i)
  regs : KeepsRegs [7] y.regs z.regs
  ram : z.ram = y.ram

variable {x y z t : View} {s p : Addr} {i : Nat}

theorem huge_args (hi : i < 512) (h : HugeLoop s p x i y) :
    Cert 2 y (HugeArgs p i y) := by
  have pc : y.pc = 0x207a20 := h.pc.trans (by simp [hugeNext,Nat.ne_of_lt hi])
  apply Cert.atPc pc
  reg_step ip207a20 with [h.base,h.count]
  reg_step ip207a24 with [h.base,h.count]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · have eq : p + SlotInit.delta i + 4096#64 = p + bump (4096*i) := by
      rw [BitVec.add_comm p]
      exact SlotInit.page_address i p
    simp [eq]
  · intro j hj free
    simp at free
    simp [Ne.symm free]

theorem huge_branch (hi : i < 512) :
    (if condHolds 2 (cmpSpec (SlotInit.delta (i+1)) 0x1ff000#64)
      then 0x207a20#64 else 0x207a40) = hugeNext (i+1) := by
  have eq : SlotInit.delta (i+1) = bump (4096*i) := by
    rw [← SlotInit.next_delta,SlotInit.delta,BitVec.sub_add_cancel]
  rw [eq]
  change (if decide ((BitVec.ofNat 64 (4096*i)).toNat < 0x1ff000) then _ else _) = _
  rw [addr_nat (by omega)]
  unfold hugeNext
  simp only [decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

theorem huge_memory (high : BusMemory.High (kva p) p hugePageSize)
    (stack : Inside Workspace s 16) (hi : i < 512) (h : HugeLoop s p x i y)
    (a : HugeArgs p i y z)
    (post : Zeroed s 0x207a30 (kva (p + bump (4096*i))) (p + bump (4096*i)) z t) :
    Bytes t.ram p.toNat (4096*(i+1)) (fun _ => 0) ∧
      Frame (offCall s p hugePageSize) x.ram t.ram := by
  have upper : p.toNat + 0x200000 ≤ 2^38 := high.hi
  have low := high.lo
  have st := stack.1
  have pos : (p + bump (4096*i)).toNat = p.toNat + 4096*i := addr_sum p (4096*i) (by omega)
  have fr := post.frame
  rw [a.ram] at fr
  constructor
  · rw [Nat.mul_succ]
    apply Bytes.append
    · refine h.cleared.frame fr (by omega) ?_
      intro q hp
      unfold offCall Window at *
      omega
    · rw [← pos]
      exact post.cleared
  · refine h.frame.trans (fr.mono ?_)
    intro q hp
    unfold offCall Window hugePageSize at *
    omega

theorem huge_tail (high : BusMemory.High (kva p) p hugePageSize)
    (stack : Inside Workspace s 16) (hi : i < 512) (h : HugeLoop s p x i y)
    (a : HugeArgs p i y z)
    (post : Zeroed s 0x207a30 (kva (p + bump (4096*i))) (p + bump (4096*i)) z t) :
    Cert 3 t (HugeLoop s p x (i+1)) := by
  have count : t.regs[13] = SlotInit.delta i :=
    (post.regs 13 (by decide) (by decide)).trans
      ((a.regs 13 (by decide) (by decide)).trans h.count)
  have base : t.regs[12] = p :=
    (post.regs 12 (by decide) (by decide)).trans
      ((a.regs 12 (by decide) (by decide)).trans h.base)
  have sp := post.sp.trans ((a.regs 4 (by decide) (by decide)).trans h.sp)
  obtain ⟨clear,fr⟩ := huge_memory high stack hi h a post
  apply Cert.atPc post.pc
  reg_step ip207a30 with [count,SlotInit.next_delta]
  reg_step ip207a37 with [count,SlotInit.next_delta]
  direct_jcc ip207a3e to 0x207a20 else 0x207a40
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,clear,fr,?_⟩
  · exact huge_branch hi
  · simp [base]
  · simp [sp]
  · simp
  · intro j hj free
    simp at free
    obtain ⟨n0,n1,n7,n13⟩ := free
    simp [Ne.symm n13]
    exact (post.regs j hj (by simp [n0,n1])).trans
      ((a.regs j hj (by simp [n7])).trans (h.regs j hj (by simp [n0,n1,n7,n13])))
  · intro q hq
    apply post.keep
    rw [a.ram]
    exact h.keep q hq

end Kernel.Proofs.Direct.HighCopy
