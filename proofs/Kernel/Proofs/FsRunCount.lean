import Kernel.Proofs.FsRunAdc
import Kernel.Proofs.FsRunBootPipes
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FsRun.Count
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

theorem ip2023c0 : Site 0x2023c0 (Form.xor32 0xc9) :=
  ⟨Form.xor32_ok _ rfl,Form.xor32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2023c2 : Site 0x2023c2 (Form.signed32 0x48 0xc0 0xfffff400) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2023c9 : Site 0x2023c9 (Form.nop [] (.base 0 (.d32 0))) :=
  ⟨Form.nop_ok _ _ (by simp) (by decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.nop_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2023da : Site 0x2023da (Form.add8 0x48 0xc0 24) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,Form.add8_local _ _ _,
    by decide +kernel,by intro s t; rfl⟩

theorem ip2023de : Site 0x2023de (Form.jcc 5 0xf0) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

def cursor (i : Nat) : Addr := bump (24*i) - 0xc00
def next (i : Nat) : Addr := if i = 128 then 0x2023e0 else 0x2023d0

structure Scan (x : View) (i free : Nat) (y : View) : Prop where
  pc : y.pc = next i
  ax : y.regs[0] = cursor i
  cx : y.regs[1] = bump free
  rest : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = x.ram

variable {i c : Nat} {x y : View}

theorem address (i : Nat) : cursor i + 0x212960 = openFileAddr lm i := by
  change bump (24*i) - 0xc00 + (0xc00 + 0x211d60) = bump (0x211d60+24*i)
  rw [← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.add_comm]
  exact bump_add 0x211d60 (24*i)

theorem safe (hi : i < 128) : Inside Inputs (openFileAddr lm i) 4 := by
  have := file_nat hi
  refine ⟨by omega,by omega,fun b l u => .inl (.inl ⟨by omega,by omega⟩)⟩

theorem advance (i : Nat) : cursor i + 24 = cursor (i+1) := by
  rw [cursor,cursor,Nat.mul_succ,← bump_add,BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
  exact congrArg (bump (24*i) + ·) (BitVec.add_comm (- (0xc00 : Addr)) 24)

theorem branch (hi : i < 128) :
    (if condHolds 5 (addSpec (cursor i) 24).2 then 0x2023d0#64 else 0x2023e0#64) =
      next (i+1) := by
  change (if (!(cursor i + 24 == 0)) then 0x2023d0#64 else 0x2023e0#64) = _
  rw [advance]
  by_cases last : i+1 = 128
  · rw [last]; decide
  · have nz : cursor (i+1) ≠ 0#64 := by
      intro zero
      have eq : bump (24*(i+1)) = 0xc00 := by
        simpa using BitVec.sub_eq_iff_eq_add.mp zero
      rw [addr_eq,bump,addr_nat (by omega)] at eq
      change 24*(i+1) = 3072 at eq
      omega
    simp [next,last,nz]

theorem entry (pc : x.pc = 0x2023c0) : Cert 3 x (Scan x 0 0) := by
  apply Cert.atPc pc
  reg_step ip2023c0 with [Form.xor32]
  reg_step ip2023c2 with [Form.xor32]
  direct_step ip2023c9
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [cursor,bump]
  · simp [bump]
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem finish (hi : i < 128) (pc : y.pc = 0x2023da) (ax : y.regs[0] = cursor i)
    (cx : y.regs[1] = bump c) (rest : KeepsRegs [0,1] x.regs y.regs)
    (ram : y.ram = x.ram) : Cert 2 y (Scan x (i+1) c) := by
  apply Cert.atPc pc
  refine .issue ip2023da rfl trivial fun _ => ?_
  change Cert 1 ⟨0x2023de,Vector.set y.regs 0 (y.regs[0]+24),
    (addSpec y.regs[0] 24).2.store y.flags,y.ram⟩ _
  rw [ax]
  refine Cert.jcc ip2023de 0x2023d0 0x2023e0 (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,advance]
  apply Cert.done
  refine ⟨branch hi,?_,?_,?_,ram⟩
  · simp
  · simp [cx]
  · intro j hj free
    have ne : 0 ≠ j := fun eq => free (by simp [eq])
    simpa [ne] using rest j hj free

theorem accumulate (hi : i < 128) (hc : c ≤ 128) (pc : y.pc = 0x2023d7)
    (ax : y.regs[0] = cursor i) (cx : y.regs[1] = bump c)
    (rest : KeepsRegs [0,1] x.regs y.regs) (ram : y.ram = x.ram)
    {refs : BitVec 32} (flags : StatusFlags.ofRFLAGS y.flags = cmpSpec refs 1) :
    Cert 3 y (Scan x (i+1) (c + if refs = 0 then 1 else 0)) := by
  refine (count_step pc hc cx flags).bind (m := 2) ?_
  rintro z ⟨ip,rs,mem⟩
  refine finish hi ip ?_ ?_ ?_ (mem.trans ram)
  · simp [rs,View.put,ax]
  · simp [rs,View.put,bump]
  · intro j hj free
    have ne : 1 ≠ j := fun eq => free (by simp [eq])
    simpa [rs,View.put,ne] using rest j hj free

end Kernel.Proofs.Direct.FsRun.Count
