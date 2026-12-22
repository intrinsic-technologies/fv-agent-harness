import Harness.Proofs.ProcessResultsWriteFileFacts
import Harness.Proofs.ProcessResultsWriteFileGuard
import Harness.Proofs.ProcessResultsStatGuardSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.ProcessResults.WriteFile
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsEffects (body1e7f body1e7fFound body2000Found)

variable {s t u origin : CPU} {f : Frame} {a : Tools.Action}

private theorem pc192b (h : ToolsTrace.Cursor replyCode origin s 0x192b) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x192e ∧ gpr t = setReg (gpr s) 3 (gpr s 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x192e
    (mov_r64_r64_effect_step 0x10000192b 0x48 0xc3 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x10000192b 0x48 0xc3 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 3) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.rip]; simp; exact ne) rfl)⟩

private theorem pc192e (h : ToolsTrace.Cursor replyCode origin s 0x192e) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1931 ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1931
    (test_r64_r64_effect_step 0x10000192e 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x10000192e 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).SF = (gpr s 0 &&& gpr s 0).msb := e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem pc1931 (h : ToolsTrace.Cursor replyCode origin s 0x1931) :
    ∃ t, ToolsTrace.Cursor replyCode origin t (if cond s 8 then 0x1f31 else 0x1937) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1f31 else 0x1937)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001931) (jcc_rel32_effect_step 0x100001931 8 0x5fa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001931) (jcc_rel32_effect_exact 0x100001931 8 0x5fa) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1f31 else pcAt 0x1937) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1956 (h : ToolsTrace.Cursor replyCode origin s 0x1956) :
    ∃ t, ToolsTrace.Cursor replyCode origin t 0x1959 ∧
      gpr t = gpr s ∧ cond t 8 = (gpr s 14).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1959
    (test_r64_r64_effect_step 0x100001956 0x4d 0xf6 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001956 0x4d 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl,?_⟩
  have z : (CoreTransfer.status t).SF = (gpr s 14 &&& gpr s 14).msb := e.flags.2.2.2.2.1
  rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem pc1959 (h : ToolsTrace.Cursor replyCode origin s 0x1959) :
    ∃ t, ToolsTrace.Cursor replyCode origin t (if cond s 8 then 0x1fe0 else 0x195f) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1fe0 else 0x195f)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001959) (jcc_rel32_effect_step 0x100001959 8 0x681) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001959) (jcc_rel32_effect_exact 0x100001959 8 0x681) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1fe0 else pcAt 0x195f) = _
                          cases cond s 8 <;> rfl)
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1f31 (h : ToolsTrace.Cursor body1e7f origin s 0x1f31) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1f38 ∧ gpr t = setReg (gpr s) 7 0x10000306d := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f38
    (lea_r64_effect_step 0x100001f31 0x48 (by decide) 7 (.rip 0x1135) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f31 0x48 (by decide) 7 (.rip 0x1135) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1f38 (h : ToolsTrace.Cursor body1e7f origin s 0x1f38) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1f3b ∧ gpr t = setReg (gpr s) 6 (gpr s 3) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1f3b
    (mov_r64_r64_effect_step 0x100001f38 0x48 0xde (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001f38 0x48 0xde (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1f3b (h : ToolsTrace.Cursor body1e7f origin s 0x1f3b) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x207d ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207d
    (jmp_rel32_effect_step_data 0x100001f3b 0x13d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel32_effect_exact_data 0x100001f3b 0x13d (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1fe0 (h : ToolsTrace.Cursor body1e7f origin s 0x1fe0) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1fe7 ∧ gpr t = setReg (gpr s) 7 0x100003090 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1fe7
    (lea_r64_effect_step 0x100001fe0 0x48 (by decide) 7 (.rip 0x10a9) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001fe0 0x48 (by decide) 7 (.rip 0x10a9) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 7) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl)⟩

private theorem pc1fe7 (h : ToolsTrace.Cursor body1e7f origin s 0x1fe7) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ffb ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ffb
    (jmp_rel8_effect_step_data 0x100001fe7 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001fe7 0x12 (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem pc1ffb (h : ToolsTrace.Cursor body1e7f origin s 0x1ffb) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x1ffe ∧ gpr t = setReg (gpr s) 6 (gpr s 14) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1ffe
    (mov_r64_r64_effect_step 0x100001ffb 0x4c 0xf6 (by decide) (by decide))
    (mov_r64_r64_effect_exact 0x100001ffb 0x4c 0xf6 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,written (t := t) (s := s) (d := 6) e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl)⟩

private theorem pc1ffe (h : ToolsTrace.Cursor body1e7f origin s 0x1ffe) :
    ∃ t, ToolsTrace.Cursor body1e7f origin t 0x207d ∧ gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x207d
    (jmp_rel8_effect_step_data 0x100001ffe 0x7d (Nat.lt_of_lt_of_le (by decide) wide))
    (jmp_rel8_effect_exact_data 0x100001ffe 0x7d (Nat.lt_of_lt_of_le (by decide) wide))
    h.rip rfl rfl rfl rfl
  exact ⟨t,go,funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl⟩

private theorem failure {pc : Nat} {name : String} {v : Word}
    (tail : Stat.GuardedAt207d) (prepared : Tools.prepare f = some a)
    (h : Returned s a pc) (run : SafePath s t)
    (ready : ReadyToStep t) (ip : t.RIP = pcAt 0x207d)
    (mem : t.external = s.external) (sp : stackPtr t = stackPtr s)
    (msg : Message (gpr t 7) (literal name)) (code : gpr t 6 = v) :
    ∃ u, SafePath s u ∧ Output s u (false,ResultIO.failure name a.first.bytes v.toInt) := by
  have buf := h.buf.same mem
  have low := h.low
  have size := (Tools.prepare_safe prepared).first.2.1
  obtain ⟨u,path,out⟩ := tail ⟨ready,ip,wide,buf.image.code body2000Found⟩ buf
    (by unfold ToolsShared.Room; rw [sp]; exact room h) (by rw [sp]; omega) msg code
    (by rw [mem]; exact h.path) (pathClean prepared) (by omega)
  exact ⟨u,run.join path,out.earlier (.same sp mem)⟩

theorem failedOpen (tail : Stat.GuardedAt207d) (prepared : Tools.prepare f = some a)
    (h : Returned s a 0x192b) (neg : (gpr s 0).toInt < 0) :
    ∃ t, SafePath s t ∧ Output s t (ResultIO.formatted a (.failed .openFile (gpr s 0).toInt)) := by
  obtain ⟨b,pb,eb⟩ := pc192b h.start
  obtain ⟨c,pc,ec,sign⟩ := pc192e pb
  obtain ⟨d,pd,ed⟩ := pc1931 pc
  have eq : gpr b 0 = gpr s 0 := by rw [eb]; rfl
  rw [sign,eq,BitVec.msb_eq_toInt,decide_eq_true neg,ite_eq_left rfl] at pd
  have site : Binary.Site body1e7f d 0x1f31 :=
    ⟨pd.ready,pd.rip,wide,(h.buf.same pd.mem).image.code body1e7fFound⟩
  obtain ⟨e,pe,ee⟩ := pc1f31 site.tracked
  obtain ⟨g,pg,eg⟩ := pc1f38 pe
  obtain ⟨t,pt,et⟩ := pc1f3b pg
  apply failure (name := "open") (v := gpr s 0) tail prepared h
    ((guarded pd.route).join (guarded pt.route)) pt.ready pt.rip (pt.mem.trans pd.mem)
  · change gpr t 4 = gpr s 4
    rw [et,eg,ee,ed,ec,eb]
    rfl
  · rw [et,eg,ee]
    exact .nameopen
  · rw [et,eg,ee,ed,ec,eb]
    rfl

theorem closed (h : Returned s a 0x1956) :
    ∃ t, ToolsTrace.Cursor replyCode s t
      (if (gpr s 14).toInt < 0 then 0x1fe0 else 0x195f) ∧ gpr t = gpr s := by
  obtain ⟨b,pb,eb,sign⟩ := pc1956 h.start
  obtain ⟨t,pt,et⟩ := pc1959 pb
  simp only [sign,BitVec.msb_eq_toInt,decide_eq_true_eq] at pt
  exact ⟨t,pt,et.trans eb⟩

theorem failedWrite (tail : Stat.GuardedAt207d) (prepared : Tools.prepare f = some a)
    (h : Returned s a 0x1956) (neg : (gpr s 14).toInt < 0) :
    ∃ t, SafePath s t ∧ Output s t (ResultIO.formatted a (.failed .write (gpr s 14).toInt)) := by
  obtain ⟨b,pb,eb⟩ := closed h
  rw [ite_eq_left neg] at pb
  have site : Binary.Site body1e7f b 0x1fe0 :=
    ⟨pb.ready,pb.rip,wide,(h.buf.same pb.mem).image.code body1e7fFound⟩
  obtain ⟨c,pc,ec⟩ := pc1fe0 site.tracked
  obtain ⟨d,pd,ed⟩ := pc1fe7 pc
  obtain ⟨e,pe,ee⟩ := pc1ffb pd
  obtain ⟨t,pt,et⟩ := pc1ffe pe
  apply failure (name := "write") (v := gpr s 14) tail prepared h
    ((guarded pb.route).join (guarded pt.route)) pt.ready pt.rip (pt.mem.trans pb.mem)
  · change gpr t 4 = gpr s 4
    rw [et,ee,ed,ec,eb]
    rfl
  · rw [et,ee,ed,ec]
    exact .namewrite
  · rw [et,ee,ed,ec,eb]
    rfl

end JobChannel.HTTPS.Agent.ProcessResults.WriteFile
