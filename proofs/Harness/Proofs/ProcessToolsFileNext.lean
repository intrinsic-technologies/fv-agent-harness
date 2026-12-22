import Harness.Proofs.ProcessToolsFileLeave

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word successor distinct)
open ToolsShared ToolsArgs ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {t s origin a b u y : CPU} {i : Nat} {e : Entry} {v : BitVec 32} {ok : Bool}

private theorem at1861 (h : ToolsTrace.Cursor installer origin s 0x1861) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1863 ∧
      gpr t = gpr s ∧
      cond t 4 = ((dword s 0) == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1863
    (test_r32_r32_effect_step 0x100001861 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100001861 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = (((dword s 0) &&& (dword s 0)) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at1863 (h : ToolsTrace.Cursor installer origin s 0x1863)
    (read : DataReadable s (gpr s 5 + (-0x2c#64)) 4) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1867 ∧
      gpr t = setReg (gpr s) 12 ((memLoad s.external (gpr s 5 + (-0x2c#64)) 32).setWidth 64) ∧ CoreTransfer.status t = CoreTransfer.status s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1867
    (mov_r32_m32_effect_step_data 0x100001863 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    (mov_r32_m32_effect_exact_data 0x100001863 0x44 (by decide) 4 (.base 5 (.d8 0xd4)) (by decide) (by decide) (by decide))
    ⟨h.rip,read⟩ rfl rfl rfl rfl
  refine ⟨t,go,?_,e.agrees.agree .flags (by change _ ∉ [Component.reg 12,.rip]; decide) rfl⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at1867 (h : ToolsTrace.Cursor installer origin s 0x1867) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x186b ∧
      gpr t = setReg (gpr s) 12 ((if cond s 4 then dword s 0 else dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x186b
    (X86Proofs.Lift.StepEffect.atFlags fun c => (cmov_r32_r32_rex_effect_step 0x100001867 4 0x44 (by decide) 0xe0 (by decide) c))
    (X86Proofs.Lift.StepExact.atFlags fun c => (cmov_r32_r32_rex_effect_exact 0x100001867 4 0x44 (by decide) 0xe0 (by decide) c))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at186b (h : ToolsTrace.Cursor installer origin s 0x186b) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x186d ∧
      gpr t = setReg (gpr s) 1 (mergeGPR 8 1 (gpr s 1)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x186d
    (mov_r8_imm8_effect_step 0x10000186b 0xb1 (by decide) 0x1)
    (mov_r8_imm8_effect_exact 0x10000186b 0xb1 (by decide) 0x1)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 1) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

private theorem at1873 (h : ToolsTrace.Cursor installer origin s 0x1873) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1876 ∧
      gpr t = setReg (gpr s) 3 (gpr s 3 + 1) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1876
    (inc_r64_effect_step 0x100001873 0x48 0xc3 (by decide) (by decide) (by decide))
    (inc_r64_effect_exact 0x100001873 0x48 0xc3 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 3) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 3,.flags,.rip]; simp; exact ne) rfl

private theorem at1876 (h : ToolsTrace.Cursor installer origin s 0x1876) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x1879 ∧
      gpr t = setReg (gpr s) 0 ((dword s 12).setWidth 64) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1879
    (mov_r32_r32_rex_effect_step 0x100001876 0x44 0xe0 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x100001876 0x44 0xe0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

private theorem at1879 (h : ToolsTrace.Cursor installer origin s 0x1879) :
    ∃ t, ToolsTrace.Cursor installer origin t 0x187d ∧
      gpr t = gpr s ∧
      cond t 5 = !((gpr s 3) == (0x4#64)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x187d
    (cmp_r64_imm8_effect_step 0x100001879 0x48 0xfb 0x4 (by decide) (by decide) (by decide))
    (cmp_r64_imm8_effect_exact 0x100001879 0x48 0xfb 0x4 (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have f : CoreTransfer.status t = cmpSpec (gpr s 3) (0x4#64) := sameFlags e.flags
    rw [CoreTransfer.cond,condHolds_5,f,cmpSpec_ZF]

private theorem at187d (h : ToolsTrace.Cursor installer origin s 0x187d) :
    ∃ t, ToolsTrace.Cursor installer origin t (if cond s 5 then 0x1770 else 0x1883) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 5 then 0x1770 else 0x1883)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x10000187d) (jcc_rel32_effect_step 0x10000187d 5 0xfffffeed) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x10000187d) (jcc_rel32_effect_exact 0x10000187d 5 0xfffffeed) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 5 then pcAt 0x1770 else pcAt 0x1883) = _; cases cond s 5 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem nextRegs (h : Binary.Site installer s 0x1873) :
    ∃ t, ToolsTrace.Cursor installer s t (if gpr s 3 + 1 = 4 then 0x1883 else 0x1770) ∧
      gpr t 3 = gpr s 3 + 1 ∧ gpr t 0 = (dword s 12).setWidth 64 ∧
      gpr t 12 = gpr s 12 ∧ stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at1873 h.tracked
  obtain ⟨b,pb,eb⟩ := at1876 pa
  obtain ⟨c,pc,ec,f⟩ := at1879 pb
  obtain ⟨t,pt,et⟩ := at187d pc
  have n : gpr b 3 = gpr s 3 + 1 := by rw [eb,ea]; rfl
  simp only [f,n,Bool.not_eq_true',beq_eq_false_iff_ne,ite_not] at pt
  refine ⟨t,pt,by rw [et,ec,n],by rw [et,ec,eb,dword,ea]; rfl,?_⟩
  change gpr t 12 = gpr s 12 ∧ gpr t 4 = gpr s 4 ∧ gpr t 5 = gpr s 5
  rw [et,ec,eb,ea]
  exact ⟨rfl,rfl,rfl⟩

def accumulated (v : BitVec 32) (ok : Bool) : BitVec 32 := if ok then v else 0

structure Boundary (t : CPU) (i : Nat) (v : BitVec 32) : Prop where
  site : Binary.Site installer t (if i = 4 then 0x1883 else 0x1770)
  mem : Loaded t.external
  words : DataWords t.external
  sp : stackPtr t = 0x103feff30
  bp : gpr t 5 = 0x103feff70
  index : gpr t 3 = word i
  flag : dword t 12 = v
  result : gpr t 0 = v.setWidth 64

theorem FileReturn.advance (h : FileReturn s i e v ok) :
    ∃ t, ParserRoute s t ∧ t.external = s.external ∧ Boundary t (i+1) (accumulated v ok) := by
  obtain ⟨limit,_⟩ := List.getElem?_eq_some_iff.mp h.entry
  change i < 4 at limit
  have address : gpr s 5 + (-44#64) = 0x103feff44 := by rw [h.bp]; rfl
  obtain ⟨a,pa,ea,fa⟩ := at1861 h.site.tracked
  obtain ⟨b,pb,eb,fb⟩ := at1863 pa (by
    refine DataReadable.of_external_eq ?_ pa.mem
    rw [ea,address]
    exact h.mem.read (by unfold Area; decide))
  obtain ⟨c,pc,ec⟩ := at1867 pb
  obtain ⟨d,pd,ed⟩ := at186b pc
  obtain ⟨w,pw,ew⟩ := at186d pd
  obtain ⟨f,pf,ef,test⟩ := at186f pw
  obtain ⟨g,pg,eg⟩ := at1871 pf
  have one : octet w 1 = 1 := by
    rw [octet,ew,ed]
    exact Refine.setWidth_mergeGPR (n := 8) (k := 8) _ _ (by decide) (by decide) |>.trans
      (BitVec.setWidth_eq _)
  rw [test,one] at pg
  obtain ⟨t,pt,inc,ret,keep,sp,bp⟩ := nextRegs pg.toSite
  have frame : gpr g 3 = word i ∧ stackPtr g = stackPtr s ∧ gpr g 5 = gpr s 5 := by
    change gpr g 3 = word i ∧ gpr g 4 = gpr s 4 ∧ gpr g 5 = gpr s 5
    rw [eg,ef,ew,ed,ec,eb,ea]
    exact ⟨h.index,rfl,rfl⟩
  rw [frame.1,successor] at pt inc
  have endTest : (word (i+1) = 4) ↔ i+1 = 4 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  simp only [endTest] at pt
  have z : cond b 4 = (dword s 0 == 0) := by rw [← fa,CoreTransfer.cond,fb]; rfl
  have eax : dword b 0 = dword s 0 := by rw [dword,eb,ea]; rfl
  have old : dword b 12 = v := by
    rw [dword,eb,ea,pa.mem,address,h.locals.flag]
    exact low32 _
  have flag : dword g 12 = accumulated v ok := by
    have result : gpr g 12 = (if cond b 4 then dword b 0 else dword b 12).setWidth 64 := by
      rw [eg,ef,ew,ed,ec]; rfl
    rw [dword,result,low32,z,eax,old,dword,h.value]
    cases ok <;> rfl
  have path := pg.join pt
  refine ⟨t,.ofLocal path.route,path.mem,path.toSite,by rw [path.mem]; exact h.mem,
    by rw [path.mem]; exact h.words,sp.trans (frame.2.1.trans h.sp),
    bp.trans (frame.2.2.trans h.bp),inc,?_,?_⟩
  · rw [dword,keep]
    exact flag
  · rw [ret,flag]

end JobChannel.HTTPS.Agent.ProcessTools.Installer
