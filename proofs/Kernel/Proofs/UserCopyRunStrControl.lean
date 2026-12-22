import Kernel.Proofs.UserCopyRunStrSites
import Kernel.Proofs.UserCopyRunString
import Kernel.Proofs.UserCopyRunInvert
import Kernel.Proofs.UserMapRunMul32

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem ip205ddd : Site 0x205ddd (UserMap.sub64 0x48 0xc7) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip205e4c : Site 0x205e4c (PrepMap.test32 0xc0) :=
  ⟨PrepMap.test32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

structure Live (i : Fin 16) (s k : Addr) (x y : View) : Prop where
  sp : y.regs[4] = s
  bp : y.regs[5] = s+48
  slot : y.regs[13] = bump i.val
  va : y.regs[15] = x.regs[2]
  len : y.regs[14] = x.regs[1]
  pos : y.regs[3] = k

variable {i : Fin 16} {s k ret : Addr} {x y z : View}

theorem begin_loop (a : Start s x y) (ne : x.regs[1] ≠ 0)
    (proc : x.regs[7] = Transport.proc .pinned i) :
    Cert 8 y (fun z => z.pc = 0x205df0 ∧ Live i s 0 x z ∧ z.ram = y.ram) := by
  have pc := a.pc.trans (ite_eq_right ne)
  have arg := (a.regs 7 (by decide) (by decide)).trans proc
  have count := a.regs 1 (by decide) (by decide)
  have src := a.regs 2 (by decide) (by decide)
  apply Cert.atPc pc
  str_begin []
  reg_step ip205ddd with [UserMap.sub64,Form.sub_value,arg]
  str_capture [arg]
  reg_step ip205de4 with [imul32X,Form.mul_value,UserMap.proc_slot32]
  str_init []
  apply Cert.done
  refine ⟨rfl,⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [a.sp,a.bp,src,count,Form.xor_self]

theorem advance (pc : y.pc = 0x205e50) (a : Live i s k x y) :
    Cert 3 y (fun z => z.pc = (if x.regs[1] = k+1 then 0x205e58 else 0x205df0) ∧
      Live i s (k+1) x z ∧ z.ram = y.ram) := by
  have ne (a b : Addr) : condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch _ _
  apply Cert.atPc pc
  str_advance [a.pos,a.len]
  apply Cert.done
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_⟩,rfl⟩
  all_goals simp [ne,a.sp,a.bp,a.slot,a.va,a.len]

structure Leave (s v : Addr) (x y : View) : Prop where
  pc : y.pc = 0x205e64
  sp : y.regs[4] = s
  code : y.regs[0] = v
  mem : y.ram = x.ram

theorem exhausted (pc : y.pc = 0x205e58) (sp : y.regs[4] = s) :
    Cert 2 y (Leave s 0xffffffffffffffea y) := by
  apply Cert.atPc pc
  str_full [sp]
  apply Cert.done
  exact ⟨rfl,by simp [sp],by simp,rfl⟩

theorem fault (pc : y.pc = 0x205dfc) (sp : y.regs[4] = s) (zero : y.regs[0] = 0) :
    Cert 7 y (Leave s 0xfffffffffffffff2 y) := by
  have z (af : Bool) : condHolds 4#4 (testSpec af 0#64 0#64) = true := rfl
  have t (af : Bool) : condHolds 5#4 (testSpec af 1#32 1#32) = true := rfl
  apply Cert.atPc pc
  str_check [zero]
  simp [z]
  str_bad [sp]
  reg_step ip205e4c with [PrepMap.test32]
  str_fault_jump []
  simp [t]
  str_answer []
  apply Cert.done
  exact ⟨rfl,by simp [sp],by simp,rfl⟩

theorem back {v : Addr} (a : Leave s v y z) (stack : Inside Workspace s 64)
    (low : ret.toNat < 2^30) (w : Words (s+8) ret x y.ram) :
    Cert 8 z (fun t => Back s ret x z t ∧ t.regs[0] = v ∧ t.ram = y.ram) := by
  have wz : Words (s+8) ret x z.ram := a.mem.symm ▸ w
  refine (finish a.pc a.sp stack low wz).weaken ?_
  intro t h
  exact ⟨h,(h.regs 0 (by decide) (by decide)).trans a.code,h.mem.trans a.mem⟩

end Kernel.Proofs.Direct.UserCopy.Str
