import Kernel.Proofs.UserAllocRunLeaf

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Guarantees SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem ip2055da : Site 0x2055da (Form.shr64 0x49 0xe9 12) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2055de : Site 0x2055de (Form.storeImm 0x4b (.sib 10 (some 9) 3 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip2055ed : Site 0x2055ed (Form.jmp8 0xa1) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip207b5d : Site 0x207b5d (Form.shr64 0x49 0xe9 21) :=
  ⟨Form.shr64_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207b61 : Site 0x207b61 (Form.storeImm 0x4a (.sib 2 (some 9) 3 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.storeImm_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip207b74 : Site 0x207b74 (Form.jmp8 0xca) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip207a40 : Site 0x207a40 (Form.orImm32 0x49 0xcc 0xe7) :=
  ⟨Form.orImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip207a47 : Site 0x207a47 (Form.store64 0x4d 4 (.sib 14 (some 3) 3 .none)) :=
  ⟨Form.store64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide)
    rfl rfl,Form.store64_local _ _ _,by decide +kernel,by intro s t; rfl⟩

structure WritePost (s : Fin 16) (p : Nat) (j : Fin 512) (value : Addr)
    (delta : Addr → Addr) (reg : Nat) (pc : Addr) (x y : View) : Prop where
  pc_eq : y.pc = pc
  regs : KeepsRegs [reg] x.regs y.regs
  update : Updated s p j value delta x.ram y.ram

def remove4K (n : Addr) := n - 1
def remove2M (n : Addr) := n + 0xfffffffffffffe00
def install2M (n : Addr) := n + 0x200

theorem dec_value (f : StatusFlags) (x : Addr) : (decSpec f x).1 = remove4K x := rfl

variable {s : Fin 16} {x : View} {d : Nat} {j : Fin 512}

theorem clear4K (pc : x.pc = 0x2055da) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (hd : d < 32) (dest : x.regs[10] + ((x.regs[9] >>> 12) <<< 3) = cell s (3+d) j) :
    Cert 4 x (WritePost s (3+d) j 0 remove4K 9 0x205590 x) := by
  apply Cert.atPc pc
  slot_step ip2055da with [dest]
  slot_step ip2055de with [dest]
  · exact leaf_workspace s (by omega) (by omega) j
  slot_step ip2055e6 with [decMem64,Direct.UserAlloc.decMem64,dec_value,arg]
  · exact counter_workspace s
  refine Cert.jump ip2055ed 0x205590 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_⟩
  · intro k hk ne
    simp at ne
    simp [Ne.symm ne]
  · exact cleared s (by omega) (by omega) j remove4K _

theorem clear2M (pc : x.pc = 0x207b5d) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (hd : d < 32) (dest : x.regs[2] + ((x.regs[9] >>> 21) <<< 3) = cell s (35+d) j) :
    Cert 4 x (WritePost s (35+d) j 0 remove2M 9 0x207b40 x) := by
  apply Cert.atPc pc
  slot_step ip207b5d with [dest]
  slot_step ip207b61 with [dest]
  · exact leaf_workspace s (by omega) (by omega) j
  slot_step ip207b69 with [addMem64,Direct.UserAlloc.addMem64,arg]
  · exact counter_workspace s
  refine Cert.jump ip207b74 0x207b40 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,?_⟩
  · intro k hk ne
    simp at ne
    simp [Ne.symm ne]
  · exact cleared s (by omega) (by omega) j remove2M _

theorem map2M (pc : x.pc = 0x207a40) (arg : x.regs[15] = Transport.proc KernelLinkMap.pinned s)
    (hd : d < 32) (dest : x.regs[14] + (x.regs[3] <<< 3) = cell s (35+d) j)
    (base : x.regs[12] = base2M s d j)
    (fit : offset2M d j + hugePageSize ≤ hugeBytes s) :
    Cert 3 x (WritePost s (35+d) j (base2M s d j ||| 0xe7) install2M 12 0x207a56 x) := by
  apply Cert.atPc pc
  slot_step ip207a40 with [base]
  slot_step ip207a47 with [dest]
  · exact leaf_workspace s (by omega) (by omega) j
  slot_step ip207a4b with [addMem64,Direct.UserAlloc.addMem64,arg]
  · exact counter_workspace s
  apply Cert.done
  refine ⟨rfl,?_,?_⟩
  · intro k hk ne
    simp at ne
    simp [Ne.symm ne]
  · exact installed s hd j fit install2M _

end Kernel.Proofs.Direct.SlotModel.UserAlloc
