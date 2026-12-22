import Harness.Proofs.ProcessResultsDecimalCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Decimal
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open Controller (word natWord)

variable {origin s t : CPU}

private theorem x14d0 (h : ToolsTrace.Cursor minusCode origin s 0x14d0)
    (read : DataReadable s (gpr s 9 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14d5 ∧ gpr t = setReg (gpr s) 1 ((memLoad s.external (gpr s 9 + (gpr s 0 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14d5
    (movzx_r32_m8_rex_effect_step_data 0x1000014d0 0x41 (by decide) 1 (.sib 9 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000014d0 0x41 (by decide) 1 (.sib 9 (some 0) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)

private theorem x14d5 (h : Binary.Site minusCode s 0x14d5)
    (w : DataWritable s (gpr s 8 + (gpr s 0 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x14d9 (gpr s 8 + (gpr s 0 <<< 0) + 0) (octet s 1) := by
  refine ToolsTrace.putBlock (n := 8) h 0x14d9 w (octet s 1)
    (mov_m8_r8_rex_effect_step_data 0x1000014d5 0x41 (by decide) 1 (.sib 8 (some 0) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x1000014d5 0x41 (by decide) 1 (.sib 8 (some 0) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem x14d9 (h : ToolsTrace.Cursor minusCode origin s 0x14d9) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14dc ∧ gpr t = setReg (gpr s) 0 (gpr s 0 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14dc
    (inc_r64_effect_step 0x1000014d9 0x48 0xc0 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000014d9 0x48 0xc0 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)

private theorem x14dc (h : ToolsTrace.Cursor minusCode origin s 0x14dc) :
    ∃ t, ToolsTrace.Cursor minusCode origin t 0x14df ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 10 == gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x14df
    (cmp_r64_r64_effect_step 0x1000014dc 0x49 0xc2 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000014dc 0x49 0xc2 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 10) (gpr s 0) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x14df (h : ToolsTrace.Cursor minusCode origin s 0x14df) :
    ∃ t, ToolsTrace.Cursor minusCode origin t (if cond s 5 then 0x14d0 else 0x14e1) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x14d0 else 0x14e1)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000014df)
      (jcc_rel8_effect_step 0x1000014df 5 0xef) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000014df)
      (jcc_rel8_effect_exact 0x1000014df 5 0xef) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x14d0 else pcAt 0x14e1) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem copyStep (h : Binary.Site minusCode s 0x14d0) (mem : Loaded s.external)
    (read : Area (gpr s 9 + gpr s 0) 1) (write : Area (gpr s 8 + gpr s 0) 1)
    (low : 0x10000c000 ≤ (gpr s 8 + gpr s 0).toNat) :
    ∃ t, ToolsTrace.LocalPath minusCode s t ∧ Binary.Site minusCode t
        (if gpr s 10 = gpr s 0 + 1 then 0x14e1 else 0x14d0) ∧
      t.external = memStore s.external (gpr s 8 + gpr s 0)
        (memLoad s.external (gpr s 9 + gpr s 0) 8) ∧
      gpr t 0 = gpr s 0 + 1 ∧ ∀ j, j ≠ 0 → j ≠ 1 → gpr t j = gpr s j := by
  obtain ⟨a,pa,ea⟩ := x14d0 h.tracked (mem.read (by simpa using read))
  obtain ⟨b,store⟩ := x14d5 pa.toSite
    (by rw [ea]; exact (mem.write (by simpa [setReg] using write)).of_external_eq pa.mem)
  have val : octet a 1 = memLoad s.external (gpr s 9 + gpr s 0) 8 := by
    rw [octet,ea]
    simp [setReg]
  have mb := store.mem
  rw [pa.mem,val,ea] at mb
  change b.external = memStore s.external (gpr s 8 + (gpr s 0 <<< 0) + 0)
    (memLoad s.external (gpr s 9 + gpr s 0) 8) at mb
  simp at mb
  have loaded : Loaded b.external := by
    rw [mb]
    exact (change _ _ (n := 8) _ ⟨low,by unfold Area at write; omega⟩).live mem
  have site : Binary.Site minusCode b 0x14d9 :=
    ⟨store.ready,store.rip,wide,loaded.code minusFound⟩
  obtain ⟨c,pc,ec⟩ := x14d9 site.tracked
  obtain ⟨d,pd,ed,ne⟩ := x14dc pc
  obtain ⟨e,pe,ee⟩ := x14df pd
  refine ⟨e,(store.path pa).join pe.route,?_,pe.mem.trans mb,?_,?_⟩
  · rw [ne,ec,store.regs,ea] at pe
    simpa [setReg,ite_not] using pe.toSite
  · rw [ee,ed,ec,store.regs,ea]
    rfl
  · intro j h1 h8
    rw [ee,ed,ec,store.regs,ea,setReg,ite_eq_right h1,setReg,ite_eq_right h8]

private theorem increment (h : Binary.Site minusCode s 0x14e1) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.PutBlock s t 0x14e5 0x10000c008
      (memLoad s.external 0x10000c008 64 + gpr s 10) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; unfold Area; decide
  have pre : DataRmwPre (pcAt 0x14e1) (fun s => am.addr s (pcAt 0x14e1 + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x4c :: 0x01 :: am.modrm 2 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x1000014e1 0x4c (by decide) 2 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x1000014e1 0x4c (by decide) 2 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x14e5 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x1000014e1 0x4c (by decide) 2 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x1000014e1 0x4c (by decide) 2 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x1000014e1 +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 10) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write (by unfold Area; decide)⟩,path⟩

theorem minusCertified : Certified minusCopy :=
  ⟨minusFound,by decide,fun h m r w lo => copyStep h m r w lo,
    fun h m ptr => increment h m ptr,by unfold Copy.free; decide,
    by unfold Copy.free; decide,by unfold Copy.free; decide,by unfold Copy.free; decide⟩

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
