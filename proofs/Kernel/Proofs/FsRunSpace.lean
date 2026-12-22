import Kernel.Proofs.FsRunCount
import Kernel.Proofs.FsRunCountSites

namespace Kernel.Proofs.Direct.FsRun.Count
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def emfile : Addr := 0xffffffffffffffe8

structure Space (x : View) (c : Nat) (y : View) : Prop where
  pc : y.pc = if c < 2 then 0x202518 else 0x2023f0
  ax : y.regs[0] = emfile
  cx : y.regs[1] = bump c
  rest : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

variable {x y : View} {c : Nat} {ret : Addr}

theorem space_branch (hc : c ≤ 128) :
    condHolds 2 (cmpSpec ((bump c).setWidth 32) 2) = decide (c < 2) := by
  change decide (((bump c).setWidth 32).toNat < 2) = _
  rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]

theorem space (h : Scan x 128 c y) (hc : c ≤ 128) : Cert 3 y (Space x c) := by
  have pc : y.pc = 0x2023e0 := h.pc
  apply Cert.atPc pc
  refine .issue ip2023e0 rfl trivial fun _ => ?_
  refine .issue ip2023e7 rfl trivial fun _ => ?_
  change Cert 1 ⟨0x2023ea,Vector.set y.regs 0 emfile,
    (cmpSpec ((Vector.set y.regs 0 emfile)[1].setWidth 32) 2).store y.flags,y.ram⟩ _
  rw [Vector.getElem_set_ne _ _ (by decide),h.cx]
  refine Cert.jcc32 ip2023ea 0x202518 0x2023f0 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,space_branch hc,decide_eq_true_eq]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,h.ram⟩
  · simp
  · simp [h.cx]
  · intro j hj free
    have ne : 0 ≠ j := fun eq => free (by simp [eq])
    simpa [ne] using h.rest j hj free

structure Rejected (x : View) (ret : Addr) (z : View) : Prop where
  pc : z.pc = ret
  ax : z.regs[0] = emfile
  sp : z.regs[4] = x.regs[4]+8
  rest : KeepsRegs [0,1,4] x.regs z.regs
  ram : z.ram = x.ram

theorem Space.reject (h : Space x c y) (full : c < 2)
    (stack : Inside Inputs x.regs[4] 8) (word : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) : Cert 1 y (Rejected x ret) := by
  have sp := h.rest 4 (by decide) (by decide)
  have pc : y.pc = 0x202518 := h.pc.trans (ite_eq_left full)
  refine .issue ip202518 pc ?_ fun _ => .done ?_
  · change Inside Inputs y.regs[4] 8 ∧ (memLoad y.ram y.regs[4] 64).toNat < 2^30
    rw [h.ram,sp,word]
    exact ⟨stack,low⟩
  · change Rejected x ret ⟨memLoad y.ram y.regs[4] 64,
      Vector.set y.regs 4 (y.regs[4]+8),y.flags,y.ram⟩
    refine ⟨?_,?_,?_,?_,h.ram⟩
    · simp [h.ram,sp,word]
    · simp [h.ax]
    · simp [sp]
    · intro j hj free
      have ne : 4 ≠ j := fun eq => free (by simp [eq])
      have keep : j ∉ [0,1] := by simp at free; simp [free]
      simpa [ne] using h.rest j hj keep

end Kernel.Proofs.Direct.FsRun.Count
