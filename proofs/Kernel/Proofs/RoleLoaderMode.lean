import Kernel.Proofs.NicExecForms
import Kernel.Proofs.UserMapRunCmp
import Kernel.Proofs.UserMapRunMul32
import Kernel.Proofs.PrepCertExtra
import Kernel.Proofs.RoleLoaderCommit

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem ip20181a : Site 0x20181a (Form.legacyStoreImm32 (.base 3 (.d32 0x2cc)) 1) :=
  ⟨Form.legacyStoreImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201824 : Site 0x201824 (Form.imm32 0xb8 0x20d210) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201829 : Site 0x201829 (Form.move 0x48 0xd9) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.move_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20182c : Site 0x20182c (UserMap.sub64 0x48 0xc1) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20182f : Site 0x20182f (Form.shr64 0x48 0xe9 4) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip201833 : Site 0x201833 (UserMap.imul32Imm32 0xc1 0xb823ee09) :=
  ⟨UserMap.imul32Imm32_ok _ _ rfl,Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel,by intro s t; rfl⟩

theorem ip201839 : Site 0x201839 (UserMap.cmpMem32Reg 0 (.rip 0xb9b9)) :=
  ⟨UserMap.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    UserMap.cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20183f : Site 0x20183f (Form.jcc 5 0xa) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20184b : Site 0x20184b (UserMap.cmpMem32Reg 0 (.rip 0xb99f)) :=
  ⟨UserMap.cmpMem32Reg_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    UserMap.cmpMem32Reg_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip201851 : Site 0x201851 (Form.jcc 5 7) :=
  ⟨Form.jcc_ok _ _,Form.jcc_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20186c : Site 0x20186c (PrepCert.Form.xor32X 0x45 0xe4) :=
  ⟨PrepCert.Form.xor32X_bus _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

structure Indexed (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201839
  slot : y.regs[0] = bump i.val
  regs : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = memStore x.ram (proc i + 0x2cc) 1#32

variable {i : Fin 16} {x y z : View} {entry sp : Addr}

theorem mode_index (pc : x.pc = 0x20181a) (bx : x.regs[3] = proc i) :
    Cert 6 x (Indexed i x) := by
  apply Cert.atPc pc
  refine Cert.issue ip20181a rfl ?_ fun _ => ?_
  · change Inside Workspace (x.regs[3]+0x2cc#64) 4
    rw [bx]
    exact (proc_inside i).sub 716 4 (by decide)
  change Cert 5 ⟨0x201824,x.regs,x.flags,memStore x.ram (x.regs[3]+0x2cc#64) 1#32⟩ _
  rw [bx]
  direct_step ip201824
  direct_step ip201829
  reg_step ip20182c with [bx,UserMap.sub64,UserMap.sub_value]
  reg_step ip20182f with [bx]
  reg_step ip201833 with [UserMap.imul32Imm32,UserMap.imul_value]
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simpa [proc] using UserMap.proc_slot32 i
  · intro j hj free
    simp at free
    simp (disch := omega)

theorem Indexed.frame (h : Indexed i x y) :
    Frame (fun p => ¬ Window ((proc i).toNat + 716) 4 p) x.ram y.ram := by
  have := proc_nat i
  have pos : (proc i + 0x2cc).toNat = (proc i).toNat + 716 := addr_sum _ 716 (by omega)
  rw [h.mem]
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  unfold Window at hp
  omega

theorem Indexed.context (h : Indexed i x y) (saved : Saved x.ram i entry sp)
    (fx : Fx x.ram (proc i)) : Context y.ram i entry sp := by
  rw [h.mem]
  exact set_mode saved fx

theorem Indexed.counters (h : Indexed i x y) {pid : BitVec 32} (old : Counters x.ram pid) :
    Counters y.ram pid := by
  refine old.frame (h.frame.mono ?_)
  intro p hp
  have := proc_nat i
  unfold Controls at hp
  unfold Window
  omega

theorem idle_branch (i : Fin 16) :
    condHolds 5#4 (cmpSpec 0xffffffff#32 ((bump i.val).setWidth 32)) = true := by
  refine (neq_branch 0xffffffff#32 ((bump i.val).setWidth 32)).trans ?_
  exact (by decide +kernel : ∀ j : Fin 16, (!(0xffffffff#32 == (bump j.val).setWidth 32)) = true) i

structure Skipped (x y : View) : Prop where
  pc : y.pc = 0x20185a
  regs : y.regs = x.regs
  mem : y.ram = x.ram

structure ModeReady (i : Fin 16) (entry sp : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20185a
  regs : KeepsRegs [0,1] x.regs y.regs
  context : Context y.ram i entry sp
  frame : Frame (fun p => ¬ Window ((proc i).toNat + 716) 4 p) x.ram y.ram

end Kernel.Proofs.Direct.RoleLoader
