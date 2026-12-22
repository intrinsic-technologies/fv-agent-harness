import Harness.Proofs.ProcessResultsOverflowCommon

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults.Overflow
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (charPutCode charPutFound)
open Controller (word natWord)
variable {s a t u origin : CPU} {bs xs : Bytes} {off : Nat}

private theorem pc123f (h : ToolsTrace.Cursor charPutCode origin s 0x123f) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1242 ∧
      gpr t = setReg (gpr s) 1 (gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1242
    (mov_r64_r64_effect_step 0x10000123f 0x48 0xd1 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000123f 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 1) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl)⟩

private theorem pc1242 (h : ToolsTrace.Cursor charPutCode origin s 0x1242) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1245 ∧
      gpr t = gpr s ∧ cond t 4 = (gpr s 1 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1245
    (test_r64_r64_effect_step 0x100001242 0x48 0xc9 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001242 0x48 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).ZF = ((gpr s 1 &&& gpr s 1) == 0) := e.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem pc1245 (h : ToolsTrace.Cursor charPutCode origin s 0x1245) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t (if cond s 4 then 0x125d else 0x1247) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x125d else 0x1247)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001245) (jcc_rel8_effect_step 0x100001245 4 0x16) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001245) (jcc_rel8_effect_exact 0x100001245 4 0x16) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x125d else pcAt 0x1247) = _
                          cases cond s 4 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

theorem branchChar (h : Binary.Site charPutCode s 0x1242) :
    ∃ t, ToolsTrace.Cursor charPutCode s t (if gpr s 1 = 0 then 0x125d else 0x1247) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ea,z⟩ := pc1242 h.tracked
  obtain ⟨t,pt,et⟩ := pc1245 pa
  simp only [z,beq_iff_eq] at pt
  exact ⟨t,pt,et.trans ea⟩

theorem skipChar (h : Binary.Site charPutCode s 0x123f) (zero : gpr s 2 = 0) :
    ∃ t, ToolsTrace.Cursor charPutCode s t 0x125d ∧ gpr t 1 = 0 ∧ Keep s t [1] := by
  obtain ⟨a,pa,ea⟩ := pc123f h.tracked
  obtain ⟨t,pt,et⟩ := branchChar pa.toSite
  have empty : gpr a 1 = 0 := by rw [ea,zero]; rfl
  rw [ite_eq_left empty] at pt
  refine ⟨t,pa.join pt,by rw [et,empty],?_⟩
  intro j hj
  rw [et,ea,setReg,ite_eq_right (by simpa only [List.mem_singleton] using hj)]

private theorem pc1248 (h : ToolsTrace.Cursor charPutCode origin s 0x1248) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x124b ∧
      gpr t = setReg (gpr s) 5 (gpr s 4) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x124b
    (mov_r64_r64_effect_step 0x100001248 0x48 0xe5 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001248 0x48 0xe5 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 5) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 5,.rip]; simp; exact ne) rfl)⟩

private theorem pc124b (h : ToolsTrace.Cursor charPutCode origin s 0x124b)
    (read : DataReadable s (gpr s 7 + 0) 8) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x124e ∧
      gpr t = setReg (gpr s) 0 (gpr s 0 + memLoad s.external (gpr s 7 + 0) 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x124e
    (add_r64_m64_effect_step_data 0x10000124b 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    (add_r64_m64_effect_exact_data 0x10000124b 0x48 (by decide) 0 (.base 7 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 0) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl)⟩

private theorem pc124e (h : ToolsTrace.Cursor charPutCode origin s 0x124e) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1250 ∧
      gpr t = setReg (gpr s) 2 (((dword s 2) ^^^ (dword s 2)).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1250
    (xor_r32_r32_effect_step 0x10000124e 0xd2 (by decide))
    (xor_r32_r32_effect_exact 0x10000124e 0xd2 (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 2) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl)⟩

theorem addressChar (h : Binary.Site charPutCode s 0x1248) (live : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (len : gpr s 0 = word off)
    (base : memLoad s.external 0x10000c000 64 = replyBufferAddr) :
    ∃ t, ToolsTrace.Cursor charPutCode s t 0x1250 ∧ gpr t 0 = bump replyBufferAddr off ∧
      gpr t 2 = 0 ∧ Keep s t [0,2,5] := by
  obtain ⟨a,pa,ea⟩ := pc1248 h.tracked
  have la : Loaded a.external := pa.mem.symm ▸ live
  have a7 : gpr a 7 = 0x10000c000 := by rw [ea]; exact ptr
  have a0 : gpr a 0 = word off := by rw [ea]; exact len
  obtain ⟨b,pb,eb⟩ := pc124b pa (la.read (by rw [a7]; unfold Area; decide))
  obtain ⟨t,pt,et⟩ := pc124e pb
  refine ⟨t,pt,?_,?_,?_⟩
  · rw [et,eb,pa.mem,a0,a7]
    change word off + memLoad s.external 0x10000c000 64 = _
    rw [base,BitVec.add_comm]; rfl
  · rw [et,BitVec.xor_self]; rfl
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    rw [et,eb,ea]
    simp only [setReg,ite_eq_right ne.1,ite_eq_right ne.2.1,ite_eq_right ne.2.2]

theorem store1250 (h : Binary.Site charPutCode s 0x1250)
    (w : DataWritable s (gpr s 0 + (gpr s 2 <<< 0) + 0x0) 1) :
    ∃ t, ToolsTrace.PutBlock s t 0x1254 (gpr s 0 + (gpr s 2 <<< 0) + 0x0) (octet s 6) := by
  refine ToolsTrace.putBlock h 0x1254 w (octet s 6)
    (mov_m8_r8_rex_effect_step_data 0x100001250 0x40 (by decide) 6 (.sib 0 (some 2) 0 .none) (by decide) (by decide) (by decide))
    (mov_m8_r8_rex_effect_exact_data 0x100001250 0x40 (by decide) 6 (.sib 0 (some 2) 0 .none) (by decide) (by decide) (by decide))
    ⟨h.rip,w⟩ rfl rfl (by rw [movM8R8Effect,storeResult]; rfl) rfl
    (fun _ e r => e.agrees.agree (.reg r) (by simp [movM8R8Effect]) rfl)

private theorem increase (h : ToolsTrace.Cursor charPutCode origin s 0x1254) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x1257 ∧ gpr t = setReg (gpr s) 2 (gpr s 2 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1257
    (inc_r64_effect_step 0x100001254 0x48 0xc2 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001254 0x48 0xc2 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,written (t := t) (s := s) (d := 2) e.writes ?_⟩
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.flags,.rip]; simp; exact ne) rfl

private theorem compareCount (h : ToolsTrace.Cursor charPutCode origin s 0x1257) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t 0x125a ∧ gpr t = gpr s ∧
      cond t 5 = !(gpr s 1 == gpr s 2) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x125a
    (cmp_r64_r64_effect_step 0x100001257 0x48 0xd1 (by decide) (by decide))
    (cmp_r64_r64_effect_exact 0x100001257 0x48 0xd1 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 1) (gpr s 2) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem again (h : ToolsTrace.Cursor charPutCode origin s 0x125a) :
    ∃ t, ToolsTrace.Cursor charPutCode origin t (if cond s 5 then 0x1250 else 0x125c) ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1250 else 0x125c)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000125a)
      (jcc_rel8_effect_step 0x10000125a 5 0xf4)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000125a)
      (jcc_rel8_effect_exact 0x10000125a 5 0xf4)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1250 else pcAt 0x125c) = _
                          cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem endChar (site : Binary.Site charPutCode s 0x1254)
    (one : gpr s 1 = 1) (zero : gpr s 2 = 0) :
    ∃ t, ToolsTrace.Cursor charPutCode s t 0x125c ∧ Keep s t [2] := by
  obtain ⟨a,pa,ea⟩ := increase site.tracked
  obtain ⟨b,pb,eb,ne⟩ := compareCount pa
  obtain ⟨t,pt,et⟩ := again pb
  have eq : gpr a 1 = gpr a 2 := by
    rw [ea]
    change gpr s 1 = gpr s 2 + 1
    simp only [one,zero]
    rfl
  rw [ne,eq,beq_self_eq_true,ite_eq_right (by decide)] at pt
  refine ⟨t,pt,?_⟩
  intro j hj
  rw [et,eb,ea,setReg,ite_eq_right (by simpa only [List.mem_singleton] using hj)]

theorem incrementChar (h : Binary.Site charPutCode s 0x125d) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) :
    ∃ t, ToolsTrace.PutBlock s t 0x1261 0x10000c008
      (memLoad s.external 0x10000c008 64 + gpr s 1) := by
  let am := AddrMode.base 7 (.d8 8)
  have area : Area (gpr s 7 + 8) 8 := by rw [ptr]; unfold Area; decide
  have pre : DataRmwPre (pcAt 0x125d) (fun s => am.addr s (pcAt 0x125d + 4)) 8 s :=
    ⟨h.rip,mem.write area,mem.area _ _ area⟩
  have code := h.part (0x48 :: 0x01 :: am.modrm 1 :: am.tail) rfl (by unfold am; decide +kernel)
  obtain ⟨t,step,ready,e⟩ :=
    add_m64_r64_effect_step_data 0x10000125d 0x48 (by decide) 1 am
      (by decide) (by decide) (by decide) s h.ready code pre
  have m := add_m64_r64_effect_exact_data 0x10000125d 0x48 (by decide) 1 am
    (by decide) (by decide) (by decide) s h.ready code pre t step
  have ip : t.RIP = pcAt 0x1261 := e.rip
  have path := ToolsTrace.record h
    (add_m64_r64_effect_step_data 0x10000125d 0x48 (by decide) 1 am
      (by decide) (by decide) (by decide))
    (add_m64_r64_effect_exact_data 0x10000125d 0x48 (by decide) 1 am
      (by decide) (by decide) (by decide)) pre rfl (by unfold am; decide +kernel)
    step (by unfold ToolsTrace.EncodingAt am; kernel_rfl)
    (ToolsTrace.writeAccess (mem.write area))
    (by rw [ip]; unfold ToolsTrace.Enough; kernel_rfl)
  dsimp only [am] at m e
  have regs : gpr t = gpr s := funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.mem _ _,.flags,.rip]; simp) rfl
  simp only [applyWrites,addMREffect,List.foldl_cons,List.foldl_nil,Write.apply] at m
  have addrEq : (AddrMode.base 7 (.d8 8)).addr s (0x10000125d +
      BitVec.ofNat 64 (3 + (AddrMode.base 7 (.d8 8)).tail.length)) = gpr s 7 + 8 := rfl
  rw [addrEq] at m
  change t.external = memStore s.external (gpr s 7 + 8)
    (memLoad s.external (gpr s 7 + 8) 64 + gpr s 1) at m
  rw [ptr] at m
  exact ⟨t,⟨step,ready,ip,regs,m,mem.write (by unfold Area; decide)⟩,path⟩

theorem charUpdated {count : Nat} (h : Binary.Site charPutCode s 0x125d) (mem : Loaded s.external)
    (ptr : gpr s 7 = 0x10000c000) (got : gpr s 1 = word count)
    (old : memLoad s.external 0x10000c008 64 = word off)
    (fits : off + count ≤ 16384) :
    ∃ t, ToolsTrace.LocalPath charPutCode s t ∧ Binary.Site charPutCode t 0x1261 ∧
      gpr t = gpr s ∧ Changed s.external t.external (SpanAt 0x10000c008 8) ∧
      memLoad t.external 0x10000c008 64 = word (off + count) ∧
      Resident t.external 0x10000c008 (le32 (off + count)) := by
  obtain ⟨t,w⟩ := incrementChar h mem ptr
  have eq : memLoad s.external 0x10000c008 64 + gpr s 1 = word (off + count) := by
    rw [old,got]; exact (BitVec.ofNat_add ..).symm
  rw [eq] at w
  obtain ⟨delta,value,size⟩ := afterCount mem w fits
  have live := delta.live mem
  exact ⟨t,w.path h.tracked,⟨w.ready,w.rip,wide,live.code charPutFound⟩,w.regs,delta,value,size⟩

end JobChannel.HTTPS.Agent.ProcessResults.Overflow
