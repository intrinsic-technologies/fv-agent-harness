import Kernel.Proofs.NetRunDestroySetup
import Kernel.Proofs.NetRunDestroyWire
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.NetRun.Destroy
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def start : DestroyCommand → Addr
  | .sq => 0x20a05b
  | .cq => 0x20a0c1

def returnPc : DestroyCommand → Addr
  | .sq => 0x20a0bd
  | .cq => 0x20a122

structure AtAdmin (c : DestroyCommand) (a : Addr) (x y : View) : Prop where
  pc : y.pc = 0x209d70
  sp : y.regs[4] = a-72
  cmd : y.regs[7] = a
  reply : y.regs[6] = a-64
  timeout : y.regs[2] = 10000000
  spins : y.regs[1] = 1000000
  keep : KeepsRegs [1,2,4,6,7] x.regs y.regs
  push : y.ram = memStore (prepared c a x.ram) (a-72) (returnPc c)

variable {x y : View} {a : Addr} {c : DestroyCommand}

private theorem patches_frame {P : Addr → Prop} (m : Ram) (apart : Apart P a 64)
    (ps : List Patch) (valid : ps.all Patch.fits) :
    Frame P m (ps.foldr (Patch.write a) m) := by
  induction ps with
  | nil => exact Frame.refl _
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at valid
    have fit : p.off + p.bits / 8 ≤ 64 := of_decide_eq_true valid.1
    refine (ih valid.2).trans ?_
    rw [List.foldr_cons,Patch.write]
    apply BootPT.store_frame_of_bytes
    intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (apart.sub _ 1 (by decide) (by omega)).not_mem (by decide)

theorem AtAdmin.frame {P : Addr → Prop} (h : AtAdmin c a x y)
    (cmd : Apart P a 64) (slot : Apart P (a-72) 8) : Frame P x.ram y.ram := by
  rw [h.push]
  exact (patches_frame x.ram cmd _ (patches_valid c)).trans (BootPT.store_frame _ _ _ slot)

theorem AtAdmin.word (h : AtAdmin c a x y) : memLoad y.ram (a-72) 64 = returnPc c := by
  rw [h.push]
  exact (WordAt.write _ _ _).read

theorem AtAdmin.command (h : AtAdmin c a x y) (i : Nat) (hi : i < 64) :
    peek y.ram (a + BitVec.ofNat 64 i) = some (initialByte c i) := by
  rw [h.push]
  exact stack_after_call _ _ _ _ i hi

theorem ip20a0a6 : Site 0x20a0a6 (Form.lea 0x48 7 (.base 5 (.d8 0xc0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a0aa : Site 0x20a0aa (Form.lea 0x48 6 (.base 5 (.d8 0x80))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a0ae : Site 0x20a0ae (Form.imm32 0xba 10000000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0b3 : Site 0x20a0b3 (Form.imm32 0xb9 1000000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a0b8 : Site 0x20a0b8 (Form.call 0xfffffcb3) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a10b : Site 0x20a10b (Form.lea 0x48 7 (.base 5 (.d8 0xc0))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a10f : Site 0x20a10f (Form.lea 0x48 6 (.base 5 (.d8 0x80))) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip20a113 : Site 0x20a113 (Form.imm32 0xba 10000000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a118 : Site 0x20a118 (Form.imm32 0xb9 1000000) :=
  ⟨Form.imm32_ok _ _ (by decide),Form.imm32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip20a11d : Site 0x20a11d (Form.call 0xfffffc4e) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRun.Destroy
