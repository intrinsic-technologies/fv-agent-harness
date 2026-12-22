import Harness.Proofs.ProcessResultsStored

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (strCode strFound)
open Controller (word natWord)

variable {s t : CPU} {off count : Nat}

theorem incrementString (h : Binary.Site strCode s 0x1202) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.PutBlock s t 0x1206 0x10000c008
      (memLoad s.external 0x10000c008 64 + gpr s 8) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; unfold Area; decide
  have pre : DataRmwPre (pcAt 0x1202) (fun s => am.addr s (pcAt 0x1202 + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x4c :: 0x01 :: am.modrm 0 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x100001202 0x4c (by decide) 0 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x100001202 0x4c (by decide) 0 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x1206 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x100001202 0x4c (by decide) 0 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x100001202 0x4c (by decide) 0 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x100001202 +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 8) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write (by unfold Area; decide)⟩,path⟩

theorem stringUpdated (h : Binary.Site strCode s 0x1202) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (got : gpr s 8 = word count)
    (old : memLoad s.external 0x10000c008 64 = word off)
    (fits : off + count ≤ 16384) :
    ∃ t, ToolsTrace.LocalPath strCode s t ∧ Binary.Site strCode t 0x1206 ∧
      gpr t = gpr s ∧ Changed s.external t.external (SpanAt 0x10000c008 8) ∧
      memLoad t.external 0x10000c008 64 = word (off + count) ∧
      Resident t.external 0x10000c008 (le32 (off + count)) := by
  obtain ⟨t,w⟩ := incrementString h mem ptr
  have eq : memLoad s.external 0x10000c008 64 + gpr s 8 = word (off + count) := by
    rw [old,got]; exact (BitVec.ofNat_add ..).symm
  rw [eq] at w
  obtain ⟨delta,value,size⟩ := afterCount mem w fits
  have live := delta.live mem
  exact ⟨t,w.path h.tracked,⟨w.ready,w.rip,wide,live.code strFound⟩,w.regs,delta,value,size⟩

end JobChannel.HTTPS.Agent.ProcessResults
