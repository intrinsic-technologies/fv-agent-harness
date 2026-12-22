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

private theorem x13d0 (h : ToolsTrace.Cursor signedCode origin s 0x13d0)
    (read : DataReadable s (gpr s 8 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13d5 ∧ gpr t = setReg (gpr s) 2 ((memLoad s.external (gpr s 8 + (gpr s 1 <<< 0) + 0) 8).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13d5
    (movzx_r32_m8_rex_effect_step_data 0x1000013d0 0x41 (by decide) 2 (.sib 8 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (movzx_r32_m8_rex_effect_exact_data 0x1000013d0 0x41 (by decide) 2 (.sib 8 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl)

private theorem x13d5 (h : Binary.Site signedCode s 0x13d5)
    (w : DataWritable s (gpr s 0 + (gpr s 1 <<< 0) + 0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x13d8 (gpr s 0 + (gpr s 1 <<< 0) + 0) (octet s 2) := by
  refine ToolsTrace.putBlock (n := 8) h 0x13d8 w (octet s 2)
    (mov_m8_r8_effect_step_data 0x1000013d5 2 (by decide) (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_effect_exact_data 0x1000013d5 2 (by decide) (.sib 0 (some 1) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem x13d8 (h : ToolsTrace.Cursor signedCode origin s 0x13d8) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13db ∧ gpr t = setReg (gpr s) 1 (gpr s 1 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13db
    (inc_r64_effect_step 0x1000013d8 0x48 0xc1 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x1000013d8 0x48 0xc1 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl)

private theorem x13db (h : ToolsTrace.Cursor signedCode origin s 0x13db) :
    ∃ t, ToolsTrace.Cursor signedCode origin t 0x13de ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 9 == gpr s 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x13de
    (cmp_r64_r64_effect_step 0x1000013db 0x49 0xc9 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x1000013db 0x49 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have f : CoreTransfer.status t = cmpSpec (gpr s 9) (gpr s 1) := sameFlags e.flags
  rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem x13de (h : ToolsTrace.Cursor signedCode origin s 0x13de) :
    ∃ t, ToolsTrace.Cursor signedCode origin t (if cond s 5 then 0x13d0 else 0x13e0) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x13d0 else 0x13e0)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000013de)
      (jcc_rel8_effect_step 0x1000013de 5 0xf0) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000013de)
      (jcc_rel8_effect_exact 0x1000013de 5 0xf0) (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x13d0 else pcAt 0x13e0) = _
                          cases cond s 5 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem copyStep (h : Binary.Site signedCode s 0x13d0) (mem : Loaded s.external)
    (read : Area (gpr s 8 + gpr s 1) 1) (write : Area (gpr s 0 + gpr s 1) 1)
    (low : 0x10000c000 ≤ (gpr s 0 + gpr s 1).toNat) :
    ∃ t, ToolsTrace.LocalPath signedCode s t ∧ Binary.Site signedCode t
        (if gpr s 9 = gpr s 1 + 1 then 0x13e0 else 0x13d0) ∧
      t.external = memStore s.external (gpr s 0 + gpr s 1)
        (memLoad s.external (gpr s 8 + gpr s 1) 8) ∧
      gpr t 1 = gpr s 1 + 1 ∧ ∀ j, j ≠ 1 → j ≠ 2 → gpr t j = gpr s j := by
  obtain ⟨a,pa,ea⟩ := x13d0 h.tracked (mem.read (by simpa using read))
  obtain ⟨b,store⟩ := x13d5 pa.toSite
    (by rw [ea]; exact (mem.write (by simpa [setReg] using write)).of_external_eq pa.mem)
  have val : octet a 2 = memLoad s.external (gpr s 8 + gpr s 1) 8 := by
    rw [octet,ea]
    simp [setReg]
  have mb := store.mem
  rw [pa.mem,val,ea] at mb
  change b.external = memStore s.external (gpr s 0 + (gpr s 1 <<< 0) + 0)
    (memLoad s.external (gpr s 8 + gpr s 1) 8) at mb
  simp at mb
  have loaded : Loaded b.external := by
    rw [mb]
    exact (change _ _ (n := 8) _ ⟨low,by unfold Area at write; omega⟩).live mem
  have site : Binary.Site signedCode b 0x13d8 :=
    ⟨store.ready,store.rip,wide,loaded.code signedFound⟩
  obtain ⟨c,pc,ec⟩ := x13d8 site.tracked
  obtain ⟨d,pd,ed,ne⟩ := x13db pc
  obtain ⟨e,pe,ee⟩ := x13de pd
  refine ⟨e,(store.path pa).join pe.route,?_,pe.mem.trans mb,?_,?_⟩
  · rw [ne,ec,store.regs,ea] at pe
    simpa [setReg,ite_not] using pe.toSite
  · rw [ee,ed,ec,store.regs,ea]
    rfl
  · intro j h1 h8
    rw [ee,ed,ec,store.regs,ea,setReg,ite_eq_right h1,setReg,ite_eq_right h8]

private theorem increment (h : Binary.Site signedCode s 0x13e0) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.PutBlock s t 0x13e4 0x10000c008
      (memLoad s.external 0x10000c008 64 + gpr s 9) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; unfold Area; decide
  have pre : DataRmwPre (pcAt 0x13e0) (fun s => am.addr s (pcAt 0x13e0 + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x4c :: 0x01 :: am.modrm 1 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x1000013e0 0x4c (by decide) 1 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x1000013e0 0x4c (by decide) 1 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x13e4 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x1000013e0 0x4c (by decide) 1 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x1000013e0 0x4c (by decide) 1 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x1000013e0 +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 9) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write (by unfold Area; decide)⟩,path⟩

theorem signedCertified : Certified signedCopy :=
  ⟨signedFound,by decide,fun h m r w lo => copyStep h m r w lo,
    fun h m ptr => increment h m ptr,by unfold Copy.free; decide,
    by unfold Copy.free; decide,by unfold Copy.free; decide,by unfold Copy.free; decide⟩

end JobChannel.HTTPS.Agent.ProcessResults.Decimal
