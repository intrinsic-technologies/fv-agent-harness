import Kernel.Proofs.ConsoleRunCopy

namespace Kernel.Proofs.Direct.Console.Report
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

inductive Chunk : Addr → Addr → Nat → Addr → List UInt8 → Prop where
  | banner : Chunk 0x20a158 0x20a15d 0 0x20c479 Report.banner
  | platform : Chunk 0x20a18e 0x20a193 17 0x20c3f0 Report.platform
  | arrow : Chunk 0x20a258 0x20a25d 152 0x20c4fe Report.arrow
  | submitted : Chunk 0x20a35b 0x20a360 182 0x20c503 Report.submitted
  | online : Chunk 0x20a3b4 0x20a3b9 204 0x20c4a1 enabled
  | offline : Chunk 0x20a3cb 0x20a3d0 204 0x20c498 disabled
  | endOnline : Chunk 0x20a3e4 0x20a3e9 264 0x20c4de marker
  | endOffline : Chunk 0x20a3e4 0x20a3e9 212 0x20c4de marker

variable {x : View} {a pc ret : Addr} {bytes : List UInt8} {i : Nat}

theorem Chunk.literal (h : Chunk pc ret i a bytes) : Literal a bytes := by
  cases h with
  | banner => exact banner_rom
  | platform => exact platform_rom
  | arrow => exact arrow_rom
  | submitted => exact submitted_rom
  | online => exact enabled_rom
  | offline => exact disabled_rom
  | endOnline | endOffline => exact marker_rom

theorem Chunk.fits (h : Chunk pc ret i a bytes) : i+bytes.length ≤ 280 := by
  cases h <;> decide +kernel

theorem Chunk.low (h : Chunk pc ret i a bytes) : ret.toNat < 2^30 := by
  cases h <;> decide

theorem Chunk.site (h : Chunk pc ret i a bytes) :
    ∃ disp : BitVec 32, Site pc (Form.call disp) ∧ pc+5+disp.signExtend 64 = 0x206e60 ∧
      pc+5 = ret := by
  cases h
  · exact ⟨0xffffcd03,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffcccd,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffcc03,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffcb00,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffcaa7,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffca90,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffca77,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩
  · exact ⟨0xffffca77,⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩,rfl,rfl⟩

theorem Chunk.invoke [Kernel.Proofs.NetworkConfig] (h : Chunk pc ret i a bytes) (ip : x.pc = pc)
    (sp : x.regs[4] = 0x123fd40) (code : Immutable x.ram) (dst : x.regs[7] = Tx.atByte i)
    (src : x.regs[6] = a) (len : x.regs[2] = bump bytes.length) :
    NicExec.GuardCert (PrepCopy.Bus.cost bytes.length+1) x (Copied x ret i bytes) := by
  obtain ⟨_,site,target,after⟩ := h.site
  exact copy site target after h.low ip sp code h.literal h.fits dst src len

end Kernel.Proofs.Direct.Console.Report
