import Kernel.Proofs.RoleLoaderStore
import Kernel.Proofs.NicExecForms

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

abbrev endpointFlags := Form.legacyStoreImm8 (.sib 0 (some 2) 2 (.d32 0x20d51a)) 2

theorem ip208236 : Site 0x208236 endpointFlags :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip208257 : Site 0x208257 endpointFlags :=
  ⟨Form.legacyStoreImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.legacyStoreImm8_local _ _,by decide +kernel,by intro s t; rfl⟩

structure StoredFD (pc : Addr) (i : Fin 16) (d : Fin 32) (n : Nat) (x y : View) : Prop where
  pcOut : y.pc = pc+16
  regs : y.regs = x.regs
  ram : y.ram = putFD x.ram (fd i d) n

theorem store_pair {pc : Addr} {i : Fin 16} {d : Fin 32} {n : Nat} {x : View}
    (first : Site pc endpointStore) (second : Site (pc+8) endpointFlags)
    (ip : x.pc = pc) (slot : x.regs[0] = bump (912*i.val)) (idx : x.regs[2] = bump d.val)
    (cx : x.regs[1].setWidth 16 = BitVec.ofNat 16 (n+1)) :
    Cert 2 x (StoredFD pc i d n x) := by
  have addr : x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64 = fd i d + 2 := by
    rw [slot,idx]
    exact fd_flags i d
  refine store_handle first ip slot idx cx ?_
  refine Cert.issue second rfl ?_ fun _ => ?_
  · change Inside Workspace (x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64) 1
    rw [addr]
    exact (fd_workspace i d).sub 2 1 (by decide)
  change Cert 0 ⟨pc+8+8,x.regs,x.flags,
    memStore (memStore x.ram (fd i d) (BitVec.ofNat 16 (n+1)))
      (x.regs[0] + (x.regs[2] <<< 2) + 0x20d51a#64) 2#8⟩ _
  rw [addr]
  apply Cert.done
  exact ⟨by simp [BitVec.add_assoc],rfl,rfl⟩

end Kernel.Proofs.Direct.RoleLoader
