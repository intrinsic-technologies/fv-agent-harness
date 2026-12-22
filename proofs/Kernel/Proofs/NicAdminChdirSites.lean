import Kernel.Proofs.FamilyPathsResolveSites
import Kernel.Proofs.FsRecoveryCloseForms

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204d29 : Site 0x204d29 (Form.push 0x55) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d2a : Site 0x204d2a (Form.move 0x48 0xe5) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d2d : Site 0x204d2d (Form.push 0x53) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d2e : Site 0x204d2e (Form.push 0x50) :=
  ⟨Form.push_ok _ (by decide), Form.push_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d2f : Site 0x204d2f (Form.move 0x48 0xfb) :=
  ⟨Form.move_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.move_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d32 : Site 0x204d32 (Form.lea 0x48 1 (.base 5 (.d8 0xf0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d36 : Site 0x204d36 (Form.lea 0x4c 0 (.base 5 (.d8 0xf4))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d3a : Site 0x204d3a (Form.imm32 0xba 0x629300) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d3f : Site 0x204d3f (Form.imm32X 0x41 0xb9 0x629400) :=
  ⟨Form.imm32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by decide), Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d45 : Site 0x204d45 (Form.call 0xfffff1c6) :=
  ⟨Form.call_ok _, Form.call_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d4a : Site 0x204d4a (Form.test64 0x48 0xc0) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d4d : Site 0x204d4d (Form.jcc 4 0x0f) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d4f : Site 0x204d4f (Form.add8 0x48 0xc4 0x08) :=
  ⟨Form.add8_ok _ _ _ (by unfold RexWPrefix; decide) (by decide) (by decide), Form.add8_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d53 : Site 0x204d53 (Form.pop 0x5b) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d54 : Site 0x204d54 (Form.pop 0x5d) :=
  ⟨Form.pop_ok _ (by decide), Form.pop_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d55 : Site 0x204d55 (Form.ret) :=
  ⟨Form.ret_ok, Form.ret_local,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d5e : Site 0x204d5e (Form.load32 1 (.base 5 (.d8 0xf4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d61 : Site 0x204d61 (Form.imm32 0xb8 0xffffffff) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d66 : Site 0x204d66 (Form.cmp64 0x48 0xc1) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d69 : Site 0x204d69 (Form.jcc32 4 0xcc) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d6f : Site 0x204d6f (Form.mulImm32 0x48 0xd1 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d76 : Site 0x204d76 (Form.imm32 0xbe 0xf000) :=
  ⟨Form.imm32_ok _ _ (by decide), Form.imm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d7b : Site 0x204d7b (EntryRestore.Nic.Wait.mask 6 (.base 2 (.d32 0x222af0))) :=
  ⟨EntryRestore.Nic.Wait.mask_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, EntryRestore.Nic.Wait.mask_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d81 : Site 0x204d81 (Form.signed32 0x48 0xc0 0xffffffec) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d88 : Site 0x204d88 (Direct.PrepMap.cmpImm32 0xfe 0x4000) :=
  ⟨PrepMap.cmpImm32_ok _ _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d8e : Site 0x204d8e (Form.jcc 5 0xbf) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d90 : Site 0x204d90 (Form.load32 0 (.base 2 (.d32 0x222af4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d96 : Site 0x204d96 (Form.load32 6 (.base 2 (.d32 0x222af0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d9c : Site 0x204d9c (Form.move32 0xf7) :=
  ⟨Form.move32_ok _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204d9e : Site 0x204d9e (Form.shr32 0xef 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204da7 : Site 0x204da7 (Form.cmov32 5 0xfe) :=
  ⟨Form.cmov32_ok _ _ rfl, Form.cmov32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204daa : Site 0x204daa (Form.signed32 0x48 0xc0 0xfffffff3) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204db1 : Site 0x204db1 (Form.testF6 (.rex 0x40) 0xc7 1) :=
  ⟨Form.testF6_ok _ _ _ (by decide) (by decide) (by decide), Form.testF6_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204db5 : Site 0x204db5 (Form.jcc 4 0x98) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204db7 : Site 0x204db7 (Form.load32 6 (.base 3 (.d32 0x2d4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dbd : Site 0x204dbd (FsRecovery.Fork.incMem32 (.base 2 (.d32 0x222b00))) :=
  ⟨FsRecovery.Fork.incMem32_ok _ (by unfold AddrMode.Valid; decide) rfl rfl, FsRecovery.Fork.incMem32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dc3 : Site 0x204dc3 (Form.store32 1 (.base 3 (.d32 0x2d4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dc9 : Site 0x204dc9 (Form.mulImm32 0x48 0xc6 0x2068) :=
  ⟨Form.mulImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dd0 : Site 0x204dd0 (Form.load32 1 (.base 0 (.d32 0x222b00))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dd6 : Site 0x204dd6 (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dd8 : Site 0x204dd8 (Form.store32 1 (.base 0 (.d32 0x222b00))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.store32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dde : Site 0x204dde (Form.test64 0x48 0xf6) :=
  ⟨Form.test64_ok _ _ (by unfold RexWPrefix; decide) rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204de1 : Site 0x204de1 (Form.jcc32 4 0x83) :=
  ⟨Form.jcc32_ok _ _, Form.jcc32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204de7 : Site 0x204de7 (Form.lea 0x48 2 (.base 0 (.d32 0x222ae0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dee : Site 0x204dee (Form.cmpMem8 0x48 (.base 2 .none) 0) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.cmpMem8_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204df2 : Site 0x204df2 (Form.jcc 4 0x76) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dfa : Site 0x204dfa (Form.jcc 5 0x6e) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dfc : Site 0x204dfc (Form.xor32 0xf6) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204dfe : Site 0x204dfe (Form.jmp8 0x0c) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e00 : Site 0x204e00 (Form.inc64 0x48 0xc6) :=
  ⟨Form.inc64_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e03 : Site 0x204e03 (Form.cmpImm32 0x48 0xfe 0x800) :=
  ⟨Form.cmpImm32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e0a : Site 0x204e0a (Form.jcc 4 0x3b) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e0c : Site 0x204e0c (Form.load32 1 (.sib 0 (some 6) 2 (.d32 0x222b48))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, Form.load32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e13 : Site 0x204e13 (Form.test32 0xc9) :=
  ⟨Form.test32_ok _ rfl, Form.test32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e15 : Site 0x204e15 (Form.jcc 4 0xe9) :=
  ⟨Form.jcc_ok _ _, Form.jcc_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e17 : Site 0x204e17 (RandomRun.dec32 0xc9) :=
  ⟨RandomRun.dec32_ok _ rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e19 : Site 0x204e19 (Form.signed32 0x48 0xc7 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e20 : Site 0x204e20 (FsRecovery.Inode.rolCL 0x48 0xc7) :=
  ⟨FsRecovery.Inode.rolCL_ok _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e23 : Site 0x204e23 (Form.shr32 0xe9 6) :=
  ⟨Form.shr32_ok _ _ rfl rfl, Form.shr32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e26 : Site 0x204e26 (FsRecovery.Inode.andMem64 0x48 7 (.abs (some 1) 3 0x429300)) :=
  ⟨FsRecovery.Inode.andMem64_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, FsRecovery.Inode.andMem64_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e2e : Site 0x204e2e (FsRecovery.Fork.storeImm32 (.sib 0 (some 6) 2 (.d32 0x222b48)) 0) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, FsRecovery.Fork.storeImm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e39 : Site 0x204e39 (Form.jmp8 0xc5) :=
  ⟨Form.jmp8_ok _, Form.jmp8_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e3b : Site 0x204e3b (Form.signed32 0x48 0xc0 0xfffffffe) :=
  ⟨Form.signed32_ok _ _ _ (by unfold RexWPrefix; decide) rfl rfl, Form.local_of_mem (fun _ _ _ g => ⟨g, fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e42 : Site 0x204e42 (Form.jmp32 0xffffff08) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e47 : Site 0x204e47 (Form.storeImm 0x48 (.base 0 (.d32 0x222ae8)) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e52 : Site 0x204e52 (Form.storeImm 0x48 (.base 2 .none) 0) :=
  ⟨Form.storeImm_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl, Form.storeImm_local _ _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e59 : Site 0x204e59 (FsRecovery.Fork.storeImm32 (.base 0 (.d32 0x222af0)) 0) :=
  ⟨FsRecovery.Fork.storeImm32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, FsRecovery.Fork.storeImm32_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e63 : Site 0x204e63 (FsRecovery.Inode.storeImm8 (.base 0 (.d32 0x222b08)) 0) :=
  ⟨FsRecovery.Inode.storeImm8_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl, FsRecovery.Inode.storeImm8_local _ _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e6a : Site 0x204e6a (Form.xor32 0xc0) :=
  ⟨Form.xor32_ok _ rfl, Form.xor32_local _,
    by decide +kernel, by intro s t; rfl⟩

theorem ip204e6c : Site 0x204e6c (Form.jmp32 0xfffffede) :=
  ⟨Form.jmp32_ok _, Form.jmp32_local _,
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcessRun

namespace Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

slot_rule ProcessRun.ip204d29
slot_rule ProcessRun.ip204d2a
slot_rule ProcessRun.ip204d2d
slot_rule ProcessRun.ip204d2e
slot_rule ProcessRun.ip204d2f
slot_rule ProcessRun.ip204d32
slot_rule ProcessRun.ip204d36
slot_rule ProcessRun.ip204d3a
slot_rule ProcessRun.ip204d3f
slot_rule ProcessRun.ip204d45
slot_rule ProcessRun.ip204d4a
slot_rule ProcessRun.ip204d4d
slot_rule ProcessRun.ip204d4f
slot_rule ProcessRun.ip204d53
slot_rule ProcessRun.ip204d54
slot_rule ProcessRun.ip204d55
slot_rule ProcessRun.ip204d5e
slot_rule ProcessRun.ip204d61
slot_rule ProcessRun.ip204d66
slot_rule ProcessRun.ip204d69
slot_rule ProcessRun.ip204d6f
slot_rule ProcessRun.ip204d76
slot_rule ProcessRun.ip204d7b
slot_rule ProcessRun.ip204d81
slot_rule ProcessRun.ip204d88
slot_rule ProcessRun.ip204d8e
slot_rule ProcessRun.ip204d90
slot_rule ProcessRun.ip204d96
slot_rule ProcessRun.ip204d9c
slot_rule ProcessRun.ip204d9e
slot_rule ProcessRun.ip204da7
slot_rule ProcessRun.ip204daa
slot_rule ProcessRun.ip204db1
slot_rule ProcessRun.ip204db5
slot_rule ProcessRun.ip204db7
slot_rule ProcessRun.ip204dbd
slot_rule ProcessRun.ip204dc3
slot_rule ProcessRun.ip204dc9
slot_rule ProcessRun.ip204dd0
slot_rule ProcessRun.ip204dd6
slot_rule ProcessRun.ip204dd8
slot_rule ProcessRun.ip204dde
slot_rule ProcessRun.ip204de1
slot_rule ProcessRun.ip204de7
slot_rule ProcessRun.ip204dee
slot_rule ProcessRun.ip204df2
slot_rule ProcessRun.ip204dfa
slot_rule ProcessRun.ip204dfc
slot_rule ProcessRun.ip204dfe
slot_rule ProcessRun.ip204e00
slot_rule ProcessRun.ip204e03
slot_rule ProcessRun.ip204e0a
slot_rule ProcessRun.ip204e0c
slot_rule ProcessRun.ip204e13
slot_rule ProcessRun.ip204e15
slot_rule ProcessRun.ip204e17
slot_rule ProcessRun.ip204e19
slot_rule ProcessRun.ip204e20
slot_rule ProcessRun.ip204e23
slot_rule ProcessRun.ip204e26
slot_rule ProcessRun.ip204e2e
slot_rule ProcessRun.ip204e39
slot_rule ProcessRun.ip204e3b
slot_rule ProcessRun.ip204e42
slot_rule ProcessRun.ip204e47
slot_rule ProcessRun.ip204e52
slot_rule ProcessRun.ip204e59
slot_rule ProcessRun.ip204e63
slot_rule ProcessRun.ip204e6a
slot_rule ProcessRun.ip204e6c
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip204df4 : Site 0x204df4 (FsRecovery.Close.orLoad32 1 (.base 0 (.d32 0x222afc))) :=
  ⟨FsRecovery.Close.orLoad32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    FsRecovery.Close.orLoad32_local _ _, by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun
