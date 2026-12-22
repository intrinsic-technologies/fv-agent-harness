import Kernel.Proofs.PrepQuietReadDispatch
import Kernel.Proofs.PrepQuietReadReturns
import Kernel.Proofs.PrepCopyPipeConsume

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
local notation "lm" => KernelLinkMap.pinned

def mode (m : Ram) (j : Fin 128) := memLoad m (openFileAddr lm j.val + 12) 32 &&& 3

variable {s ret : Addr} {x y : View} {j : Fin 128}

theorem load_mode (pc : x.pc = 0x202672) (ptr : x.regs[12] = openFileAddr lm j.val) :
    Cert 2 x (fun y => y.pc = 0x20267a ∧ y.regs[0].setWidth 32 = mode x.ram j ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  have area := ((record_area j).sub 12 4 (by decide)).mono fun _ => Workspace.input
  apply Cert.atPc pc
  slot_step ip202672 with [Direct.RandomRun.load32X,ptr]
  · exact area
  slot_step ip202677 with [Direct.PrepMap.and32Imm8,PrepCopy.Pipe.and_value,PrepCopy.Pipe.low32]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [mode]
  · intro k hk free
    have ne : 0 ≠ k := fun h => free (by simp [h])
    simp [ne]

theorem check_mode (pc : x.pc = 0x20267a) :
    Cert 2 x (fun y => y.pc = (if x.regs[0].setWidth 32 = 1 then 0x20267f else 0x202695) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine .issue ip20267a rfl trivial fun _ => ?_
  change Cert 1 ⟨0x20267d,x.regs,(cmpSpec (x.regs[0].setWidth 32) 1).store x.flags,x.ram⟩ _
  refine Cert.jcc ip20267d 0x202695 0x20267f (by decide) rfl (by decide) rfl ?_
  refine .done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,neq_branch]
  by_cases h : x.regs[0].setWidth 32 = 1 <;> simp [h]

theorem flags (h : Caller s ret x) (st : Stack s) (pc : y.pc = 0x202672)
    (a : Args s x j y) :
    Cert 4 y (fun z => z.pc = (if mode x.ram j = 1 then 0x20267f else 0x202695) ∧
      Args s x j z) := by
  refine Cert.bind (m := 2) (load_mode (j := j) pc a.ptr) ?_
  rintro u ⟨ip,v,regs,mem⟩
  have eq : mode y.ram j = mode x.ram j := by
    rw [a.mem,mode,mode]
    exact congrArg (fun b => b &&& 3) (h.field st j 12 32 (by decide))
  refine (check_mode ip).weaken ?_
  rintro z ⟨out,kept,ram⟩
  rw [v,eq] at out
  exact ⟨out,a.kept (by rw [kept]; exact regs) (ram.trans mem)⟩

theorem write_only (h : Caller s ret x) (st : Stack s) (pc : y.pc = 0x202672)
    (a : Args s x j y) (bad : mode x.ram j = 1) :
    Cert 13 y (fun z => Returned s ret ebadf x z ∧ z.ram = spill s x) := by
  refine Cert.bind (m := 9) (flags h st pc a) ?_
  rintro u ⟨ip,b⟩
  exact early h b.sp b.mem (invalid (ip.trans (ite_eq_left bad)))

end Kernel.Proofs.Direct.SlotModel.SysRead
