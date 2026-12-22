import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.FsRun.BadFd
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def ebadf : Addr := 0xfffffffffffffff7

structure Check (entry exit : Addr) (d : BitVec 8) : Prop where
  load : Site entry (Form.signed32 0x48 0xc0 0xfffffff7)
  cmp : Site (entry+7) (Form.compare8 0x48 0xfe 31)
  above : Site (entry+7+4) (Form.jcc 7 d)
  target : entry+7+4+2+d.signExtend 64 = exit
  low : exit.toNat < 2^30
  test : Site exit (Form.test64 0x48 0xc0)
  branch : Site (exit+3) (Form.jcc 4 1)
  ok : (exit+3+2+(1#8).signExtend 64).toNat < 2^30
  ret : Site (exit+3+2) Form.ret

local macro "fd_sites" : tactic => `(tactic|
  exact ⟨⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,
    ⟨Form.compare8_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
      Form.compare8_local _ _ _,by decide +kernel,by intro s t; rfl⟩,
    ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,
    by decide,by decide,
    ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl,
      Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩,
    ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩,
    by decide,⟨Form.ret_ok,Form.ret_local,by decide +kernel,by intro s t; rfl⟩⟩)

theorem closeSites : Check 0x202ac0 0x202aea 0x1d := by fd_sites
theorem fcntlSites : Check 0x202ec0 0x202eec 0x1f := by fd_sites

theorem above (fd : Addr) (bound : 32 ≤ fd.toNat) :
    condHolds 7 (cmpSpec fd 31) = true := by
  have cf : (cmpSpec fd 31).CF = false := by
    change decide (fd.toNat < 31) = false
    exact decide_eq_false (by omega)
  have zf : (cmpSpec fd 31).ZF = false := by
    change (fd - 31 == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro sub
    have eq : fd = 31 := by simpa using BitVec.sub_eq_iff_eq_add.mp sub
    rw [eq] at bound
    exact absurd bound (by decide)
  rw [condHolds_7,cf,zf]
  rfl

structure Return (x : View) (ret : Addr) : Prop where
  stack : Inside Inputs x.regs[4] 8
  word : memLoad x.ram x.regs[4] 64 = ret
  low : ret.toNat < 2^30

structure Post (x : View) (ret : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = x.regs[4]+8
  result : y.regs[0] = ebadf
  rest : KeepsRegs [0,4] x.regs y.regs
  ram : y.ram = x.ram

variable {entry exit ret : Addr} {d : BitVec 8} {x : View}

def route (nr : Nat) : Addr :=
  if nr = 5 then 0x202ac0 else if nr = 28 then 0x202df0 else 0x202ec0

end Kernel.Proofs.Direct.FsRun.BadFd
