import Harness.Proofs.ProcessToolsMainReadError

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs
open ToolsElf (preludeCode preludeFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s origin : CPU}

theorem exit50 (ip : s.RIP = pcAt 0x50) (ready : ReadyToStep s) (flag : gpr s 14 = 1)
    (loaded : Loaded s.external) (sp : stackPtr s = 0x103feff80) (ret : ReturnPC s.external) :
    ∃ t, Path OffGate s t ∧ ExitTrap t := by
  have at50 : Binary.Site preludeCode s 0x50 := ⟨ready,ip,wide,loaded.code preludeFound⟩
  obtain ⟨u,p,e⟩ := ToolsTrace.exec at50.tracked 0x55
    (mov_r32_imm32_effect_step 0x100000050 0xb8 (by decide) 1)
    (mov_r32_imm32_effect_exact 0x100000050 0xb8 (by decide) 1)
    ip rfl rfl rfl rfl
  have g : gpr u = setReg (gpr s) 0 1 := by
    refine written (t := u) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl
  have fl : dword u 14 = 1 := by rw [dword,g]; change (gpr s 14).setWidth 32 = _; rw [flag]; rfl
  have eq : stackPtr u = stackPtr s := congrFun g 4
  obtain ⟨t,path,trap⟩ := exit55 p.toSite fl (by rw [p.mem]; exact loaded)
    (eq.trans sp) (by rw [p.mem]; exact ret)
  exact ⟨t,(Path.early (.ofLocal p.route)).join path,trap⟩

private theorem endOfInput (ip : s.RIP = pcAt 0x18f) (ready : ReadyToStep s)
    (flag : gpr s 14 = 1) (loaded : Loaded s.external) (sp : stackPtr s = 0x103feff80)
    (ret : ReturnPC s.external) : ∃ t, Path OffGate s t ∧ ExitTrap t := by
  have site : Binary.Site ToolsElf.inputCode s 0x18f := ⟨ready,ip,wide,loaded.code ToolsElf.inputFound⟩
  obtain ⟨a,p,e⟩ := ToolsTrace.exec site.tracked 0x191
    (xor_r32_r32_effect_step 0x10000018f 0xc0 (by decide))
    (xor_r32_r32_effect_exact 0x10000018f 0xc0 (by decide))
    ip rfl rfl rfl rfl
  have g : gpr a = setReg (gpr s) 0 ((dword s 0 ^^^ dword s 0).setWidth 64) := by
    refine written (t := a) (s := s) (d := 0) e.writes ?_
    intro j ne
    exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.flags,.rip]; simp; exact ne) rfl
  obtain ⟨u,q,f⟩ := ToolsTrace.exec p 0x55
    (jmp_rel32_effect_step_data 0x100000191 0xfffffebf (Nat.lt_of_lt_of_le (by decide) p.wide))
    (jmp_rel32_effect_exact_data 0x100000191 0xfffffebf (Nat.lt_of_lt_of_le (by decide) p.wide))
    p.rip rfl rfl rfl rfl
  have gu : gpr u = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have fl : dword u 14 = 1 := by
    rw [dword,gu,g]; change (gpr s 14).setWidth 32 = _; rw [flag]; rfl
  have eq : stackPtr u = stackPtr s := congrFun (gu.trans g) 4
  have mem : Loaded u.external := by rw [q.mem]; exact loaded
  have ep : Binary.Site preludeCode u 0x55 := ⟨q.ready,q.rip,wide,mem.code preludeFound⟩
  obtain ⟨t,path,trap⟩ := exit55 ep fl mem (eq.trans sp) (by rw [q.mem]; exact ret)
  exact ⟨t,(Path.early (.ofLocal q.route)).join path,trap⟩

theorem signBranch (h : ToolsTrace.Cursor preludeCode origin s 0xde) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t (if cond s 8 then 0x50 else 0xe4) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x50 else 0xe4)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000de)
      (jcc_rel32_effect_step 0x1000000de 8 0xffffff6c)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000de)
      (jcc_rel32_effect_exact 0x1000000de 8 0xffffff6c)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by
      change (if cond s 8 then pcAt 0x50 else pcAt 0xe4) = _
      cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j)
    (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem checkError (h : ToolsTrace.Cursor preludeCode origin s 0xd5) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t (if dword s 9 == 0 then 0x18f else 0xde) ∧
      gpr t = gpr s ∧ cond t 8 = (dword s 9).msb := by
  obtain ⟨a,p,e⟩ := ToolsTrace.exec h 0xd8
    (test_r32_r32_rex_effect_step 0x1000000d5 0x45 0xc9 (by decide) (by decide))
    (test_r32_r32_rex_effect_exact 0x1000000d5 0x45 0xc9 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have ga : gpr a = gpr s :=
    funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have z : (CoreTransfer.status a).ZF = ((dword s 9 &&& dword s 9) == 0) := e.flags.2.2.2.1
  have sf : (CoreTransfer.status a).SF = (dword s 9 &&& dword s 9).msb := e.flags.2.2.2.2.1
  obtain ⟨t,q,f⟩ := ToolsTrace.exec p (if dword s 9 == 0 then 0x18f else 0xde)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x1000000d8)
      (jcc_rel32_effect_step 0x1000000d8 4 0xb1)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) p.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x1000000d8)
      (jcc_rel32_effect_exact 0x1000000d8 4 0xb1)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) p.wide⟩))
    p.rip rfl rfl rfl (by
      change (if cond a 4 then pcAt 0x18f else pcAt 0xde) = _
      rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]
      cases (dword s 9 == 0) <;> rfl)
  have gt : gpr t = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have flags : CoreTransfer.status t = CoreTransfer.status a :=
    f.agrees.agree .flags (by change _ ∉ [Component.rip]; decide) rfl
  refine ⟨t,q,gt.trans ga,?_⟩
  rw [CoreTransfer.cond,condHolds_8,flags,sf,BitVec.and_self]

theorem headerStop (h : Binary.Site preludeCode s 0xaa) (stop : (gpr s 0).toInt ≤ 0)
    (flag : gpr s 14 = 1) (loaded : Loaded s.external) (sp : stackPtr s = 0x103feff80)
    (ret : ReturnPC s.external) : ∃ t, Path OffGate s t ∧ ExitTrap t := by
  obtain ⟨u,p,err,stack,fl⟩ := readError (body := false) h stop
  obtain ⟨a,q,g,sf⟩ := checkError p
  have ra : gpr a 14 = 1 := (congrFun g 14).trans (fl.trans flag)
  have sa : stackPtr a = 0x103feff80 := (congrFun g 4).trans (stack.trans sp)
  rcases err with zero | neg
  · rw [zero] at q
    change ToolsTrace.Cursor preludeCode s a 0x18f at q
    obtain ⟨t,path,trap⟩ := endOfInput q.rip q.ready ra (by rw [q.mem]; exact loaded) sa
      (by rw [q.mem]; exact ret)
    exact ⟨t,(Path.early (.ofLocal q.route)).join path,trap⟩
  · rw [neg] at q sf
    change ToolsTrace.Cursor preludeCode s a 0xde at q
    obtain ⟨b,r,gb⟩ := signBranch q
    rw [sf] at r
    change ToolsTrace.Cursor preludeCode s b 0x50 at r
    obtain ⟨t,path,trap⟩ := exit50 r.rip r.ready ((congrFun gb 14).trans ra)
      (by rw [r.mem]; exact loaded) ((congrFun gb 4).trans sa) (by rw [r.mem]; exact ret)
    exact ⟨t,(Path.early (.ofLocal r.route)).join path,trap⟩

theorem payloadStop (h : Binary.Site ToolsElf.inputCode s 0x13b) (stop : (gpr s 0).toInt ≤ 0)
    (flag : gpr s 14 = 1) (loaded : Loaded s.external) (sp : stackPtr s = 0x103feff80)
    (ret : ReturnPC s.external) : ∃ t, Path OffGate s t ∧ ExitTrap t := by
  obtain ⟨u,p,err,stack,fl⟩ := readError (body := true) h stop
  change ToolsTrace.Cursor ToolsElf.inputCode s u 0x166 at p
  obtain ⟨a,q,e⟩ := ToolsTrace.exec p 0x16a
    (cmp_r32_imm8_rex_effect_step 0x100000166 0x41 0xf9 1 (by decide) (by decide) (by decide))
    (cmp_r32_imm8_rex_effect_exact 0x100000166 0x41 0xf9 1 (by decide) (by decide) (by decide))
    p.rip rfl rfl rfl rfl
  have ga : gpr a = gpr u :=
    funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  have nz : cond a 5 = true := by
    have flags : CoreTransfer.status a = cmpSpec (dword u 9) 1 := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,flags,cmpSpec_ZF]
    rcases err with z | m
    · rw [z]; rfl
    · rw [m]; rfl
  obtain ⟨b,r,f⟩ := ToolsTrace.exec q 0x50
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000016a)
      (jcc_rel32_effect_step 0x10000016a 5 0xfffffee0)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000016a)
      (jcc_rel32_effect_exact 0x10000016a 5 0xfffffee0)
      (fun _ ip => ⟨ip,fun _ => Nat.lt_of_lt_of_le (by decide) q.wide⟩))
    q.rip rfl rfl rfl (by
      change (if cond a 5 then pcAt 0x50 else pcAt 0x170) = _
      rw [ite_eq_left nz])
  have gb : gpr b = gpr a :=
    funext fun j => f.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl
  have g := gb.trans ga
  obtain ⟨t,path,trap⟩ := exit50 r.rip r.ready ((congrFun g 14).trans (fl.trans flag))
    (by rw [r.mem]; exact loaded) ((congrFun g 4).trans (stack.trans sp)) (by rw [r.mem]; exact ret)
  exact ⟨t,(Path.early (.ofLocal r.route)).join path,trap⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
