import Kernel.Proofs.FsRunResolveStartSites
import Kernel.Proofs.FsRunResolveResult
import Kernel.Proofs.PrepParamsFrame

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {s ret a : Addr} {j : Nat} {m : Ram}

theorem Buffer.area (h : Buffer a) : Inside Workspace a 256 := by
  obtain ⟨lo,hi⟩ := h
  exact ⟨by omega,by omega,fun _ l u => .inl ⟨by omega,by omega⟩⟩

theorem Terminated.first (h : Terminated m a j) : memLoad m a 8 = 0 ↔ j = 0 := by
  by_cases eq : j = 0
  · subst j
    have nul : peek m a = some 0 := by simpa [bump] using h.nul
    exact ⟨fun _ => rfl,fun _ => Direct.PrepParams.byte_load nul⟩
  obtain ⟨b,byte,nz⟩ := h.before 0 (by omega)
  have read : peek m a = some b := by simpa [bump] using byte
  rw [Direct.PrepParams.byte_load read]
  have ne : b.toBitVec ≠ 0 := fun e => nz (UInt8.toBitVec_inj.mp e)
  exact ⟨fun bad => (ne bad).elim,fun bad => (eq bad).elim⟩

structure First (y : View) (a : Addr) (j : Nat) (z : View) : Prop where
  pc : z.pc = if j = 0 then 0x204238 else 0x203f57
  ax : z.regs[0] = (memLoad y.ram a 8).setWidth 64
  rest : KeepsRegs [0] y.regs z.regs
  ram : z.ram = y.ram

theorem first_test (af : Bool) (b : BitVec 8) :
    (if condHolds 4#4 (testSpec af (b.setWidth 32) (b.setWidth 32))
      then 0x204238#64 else 0x203f57#64) = if b = 0 then 0x204238#64 else 0x203f57#64 := by
  change (if (b.setWidth 32 &&& b.setWidth 32 == 0) then 0x204238#64 else 0x203f57#64) = _
  rw [BitVec.and_self]
  have iff : b.setWidth 32 = 0 ↔ b = 0 := by bv_omega
  simp only [beq_iff_eq,iff]

theorem first_load (pc : y.pc = 0x203f4a) (buf : Buffer a) (reg : y.regs[12] = a)
    (nul : Terminated y.ram a j) : Cert 3 y (First y a j) := by
  apply Cert.atPc pc
  slot_step ip203f4a with [PrepCopyPipe.read8X,reg]
  · exact ⟨by have := buf.area.1; omega,buf.area.2.1,
      fun p lo hi => Workspace.input (buf.area.2.2 p lo (by omega))⟩
  slot_step ip203f4f with [Direct.PrepMap.test32]
  refine Cert.jcc32 ip203f51 0x204238 0x203f57 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply Cert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · simp
    simp only [first_test,nul.first]
  · intro k hk free
    simp at free
    simp [Ne.symm free]

theorem Copied.first (c : Copied x s ret y) (buf : Buffer x.regs[2])
    (ax : y.regs[0] = bump j) (nul : Terminated y.ram x.regs[2] j) :
    Cert 5 y (First y x.regs[2] j) := by
  have nonneg : y.regs[0].msb = false := by
    have small := nul.small
    rw [ax,BitVec.msb_eq_decide]
    have eq : (bump j).toNat = j := addr_nat (by omega)
    exact decide_eq_false (by omega)
  refine (branch c.pc).bind (m := 3) ?_
  rintro z ⟨pc,regs,ram⟩
  rw [nonneg] at pc
  refine (first_load pc buf (by rw [regs,c.buf]) (j := j) (by rw [ram]; exact nul)).weaken ?_
  intro u h
  exact ⟨h.pc,by rw [h.ax,ram],by rw [← regs]; exact h.rest,h.ram.trans ram⟩

structure ErrorReturn (x : View) (s ret v : Addr) (z : View) : Prop where
  pc : z.pc = ret
  sp : z.regs[4] = s+192
  ax : z.regs[0] = v
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  frame : Frame (OutsideCopy x s) x.ram z.ram

theorem no_entry (pc : y.pc = 0x204238) :
    Cert 1 y (fun z => z.pc = 0x20423f ∧ z.regs[4] = y.regs[4] ∧
      z.regs[0] = 0xfffffffffffffffe ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step ip204238 with []
  exact .done ⟨rfl,by simp,by simp,rfl⟩

theorem Copied.empty (c : Copied x s ret y) (st : Stack s) (low : ret.toNat < 2^30)
    (buf : Buffer x.regs[2]) (ax : y.regs[0] = bump 0)
    (nul : Terminated y.ram x.regs[2] 0) :
    Cert 14 y (ErrorReturn x s ret 0xfffffffffffffffe) := by
  refine (c.first buf ax nul).bind (m := 9) fun z h => ?_
  refine (no_entry (h.pc.trans (ite_eq_left rfl))).bind (m := 8) ?_
  rintro u ⟨pc,sp,code,ram⟩
  have mem := ram.trans h.ram
  have rsp := (sp.trans (h.rest 4 (by decide) (by decide))).trans c.sp
  have words : Words x s ret u.ram := by rw [mem]; exact c.words
  refine (restore pc rsp st low words).weaken fun t r => ?_
  exact ⟨r.pc,r.sp,r.ax.trans code,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,
    by rw [r.ram,mem]; exact c.frame⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
