import Kernel.Proofs.ProcRecoveryColdScan
import Kernel.Proofs.RegistryPCIdent

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Registry
open Kernel.Proofs.KernelObjects.ElfLoader ProcRecovery.Magic LoaderBoundary.Direction
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

elf_header_guards
boundary_direction ProcRecovery.Cold.Library.WordCompare.Elf.accepted

theorem identStep {x y : View} {pc a mid after : Addr} (disp jump : BitVec 32) (v : UInt8)
    (start : PC.IdentAt x pc y) (byte : memLoad x.ram a 8 = v.toBitVec)
    (cmp : Encoded pc (cmpByte (.rip disp) v).bytes) (jne : Encoded mid (Form.jcc32 5 jump).bytes)
    (ea : pc+7+disp.signExtend 64 = a) (fall : pc+7 = mid)
    (dest : mid+6+jump.signExtend 64 = 0x206198) (endPc : mid+6 = after)
    (first : (pc == 0x202310) = false) (second : (mid == 0x202310) = false)
    (inp : Inside Inputs a 1) :
    Guard 2 y (PC.IdentAt x after) := by
  have s : Direct.Site pc (cmpByte (.rip disp) v) :=
    ⟨cmpByte_ok (.rip disp) v True.intro rfl rfl,
      cmpByte_local _ _,cmp,by intro s t; rfl⟩
  have j : Direct.Site mid (Form.jcc32 5 jump) :=
    ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,jne,by intro s t; rfl⟩
  obtain ⟨ip,rs,mem⟩ := start
  refine .issue (stamp _ _ _ s first (by intro x q; exact dfBit_store _ x.flags))
    ip ?_ (fun _ => .nil) fun _ => ?_
  · change Inside Inputs (y.pc+7+disp.signExtend 64) 1
    rw [ip,ea]; exact inp
  change Guard 1 ⟨y.pc+7,y.regs,(cmpSpec (memLoad y.ram
    (y.pc+7+disp.signExtend 64) 8) (v.toBitVec.signExtend 8)).store y.flags,y.ram⟩ _
  rw [ip,ea,fall]
  refine Checked.ProcRecovery.Cold.Library.Cert.jcc32
    (stamp _ _ _ j second (by intro x q; rfl)) 0x206198 after dest endPc (by decide) rfl
    (.done ⟨?_,rs,mem⟩)
  have ne (b c : BitVec 8) : condHolds 5#4 (cmpSpec b c) = !(b == c) := neq_branch b c
  simp [ne,mem,byte]

theorem identified {x : View}
    (ip : x.pc = 0x205f7e) (valid : EhdrMagicValid x.ram) :
    Guard 12 x (Post 0x205fcc true x) := by
  obtain ⟨a,b,c,d,e,f,_⟩ := valid
  have start : PC.IdentAt x 0x205f7e x := ⟨ip,rfl,rfl⟩
  refine (identStep (a := 0x629580) (mid := 0x205f85) (after := 0x205f8b) 0x4235fb 0x20d 0x7f
    start a (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) rfl rfl (by direct_bounds)).bind (m := 10) fun _ start => ?_
  refine (identStep (a := 0x629581) (mid := 0x205f92) (after := 0x205f98) 0x4235ef 0x200 0x45
    start b (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) rfl rfl (by direct_bounds)).bind (m := 8) fun _ start => ?_
  refine (identStep (a := 0x629582) (mid := 0x205f9f) (after := 0x205fa5) 0x4235e3 0x1f3 0x4c
    start c (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) rfl rfl (by direct_bounds)).bind (m := 6) fun _ start => ?_
  refine (identStep (a := 0x629583) (mid := 0x205fac) (after := 0x205fb2) 0x4235d7 0x1e6 0x46
    start d (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) rfl rfl (by direct_bounds)).bind (m := 4) fun _ start => ?_
  refine (identStep (a := 0x629584) (mid := 0x205fb9) (after := 0x205fbf) 0x4235cb 0x1d9 0x2
    start e (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) rfl rfl (by direct_bounds)).bind (m := 2) fun _ start => ?_
  refine (identStep (a := 0x629585) (mid := 0x205fc6) (after := 0x205fcc) 0x4235bf 0x1cc 0x1
    start f (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) rfl rfl (by direct_bounds)).weaken fun _ start => ?_
  exact ⟨start.1,start.2.1,start.2.2⟩

theorem accepted {x : View} (ip : x.pc = 0x205f7e) (h : EhdrMagicValid x.ram) :
    Guard 18 x (fun y => y.pc = 0x205ff6 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  have fields := ((Header.all_iff _).mp h).1
  refine (identified ip h).bind (m := 6) fun y b => ?_
  have pc : y.pc = 0x205fcc := b.pc
  have valid : WordCompare.Elf.Valid y.ram := b.ram.symm ▸ fields.2
  refine (Checked.ProcRecovery.Cold.Library.WordCompare.Elf.accepted pc valid).weaken ?_
  rintro z ⟨p,r,m⟩
  exact ⟨p,r.trans b.regs,m.trans b.ram⟩

end Kernel.Proofs.Direct.ProcRecovery.Cold
