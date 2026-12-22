import Harness.Proofs.ProcessToolsMainExit
import Harness.Proofs.ProcessToolsInstallerEnd
import Harness.Proofs.ProcessToolsTemplate

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Main
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word natWord)
open ToolsShared ToolsArgs
open ToolsElf (preludeCode preludeFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {origin s t u : CPU}

private theorem at33 (h : ToolsTrace.Cursor preludeCode origin s 0x33) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x35 ∧
      gpr t = gpr s ∧
      cond t 4 = (dword s 0 == 0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x35
    (test_r32_r32_effect_step 0x100000033 0xc0 (by decide))
    (test_r32_r32_effect_exact 0x100000033 0xc0 (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).ZF = ((dword s 0 &&& dword s 0) == 0) := e.flags.2.2.2.1
    rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self]

private theorem at35 (h : ToolsTrace.Cursor preludeCode origin s 0x35) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t (if cond s 4 then 0x41d else 0x3b) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 4 then 0x41d else 0x3b)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100000035) (jcc_rel32_effect_step 0x100000035 4 0x3e2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100000035) (jcc_rel32_effect_exact 0x100000035 4 0x3e2) (fun _ ip => ⟨ip, fun _ => (Nat.lt_of_lt_of_le (by decide) h.wide)⟩))
    h.rip rfl rfl rfl (by change (if cond s 4 then pcAt 0x41d else pcAt 0x3b) = _; cases cond s 4 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem at3b (h : ToolsTrace.Cursor preludeCode origin s 0x3b) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x41 ∧
      gpr t = setReg (gpr s) 13 (0x1000) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x41
    (mov_r32_imm32_rex_effect_step 0x10000003b 0x41 0xbd (by decide) (by decide) 0x1000)
    (mov_r32_imm32_rex_effect_exact 0x10000003b 0x41 0xbd (by decide) (by decide) 0x1000)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 13) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 13,.rip]; simp; exact ne) rfl

private theorem at41 (h : ToolsTrace.Cursor preludeCode origin s 0x41) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x48 ∧
      gpr t = setReg (gpr s) 12 (0x10001c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x48
    (lea_r64_effect_step 0x100000041 0x4c (by decide) 4 (.rip 0x1c088) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100000041 0x4c (by decide) 4 (.rip 0x1c088) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 12) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 12,.rip]; simp; exact ne) rfl

private theorem at48 (h : ToolsTrace.Cursor preludeCode origin s 0x48) :
    ∃ t, ToolsTrace.Cursor preludeCode origin t 0x60 ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x60
    (jmp_rel8_effect_step_data 0x100000048 0x16 (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel8_effect_exact_data 0x100000048 0x16 (Nat.lt_of_lt_of_le (by decide) h.wide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

theorem ReturnPC.keep {m m' : Mem} {P : Nat → Prop} (h : ReturnPC m)
    (diff : Changed m m' P) (off : ∀ j, 0x103feffb8 ≤ j → j < 0x103feffc0 → ¬ P j) :
    ReturnPC m' :=
  (diff.load 0x103feffb8 64 (by decide) off).trans h

theorem ReturnPC.setup {m m' : Mem} (h : ReturnPC m)
    (diff : Changed m m' Installer.SetupArea) : ReturnPC m' :=
  h.keep diff (by unfold Installer.SetupArea StackBelow; intros; omega)

theorem enter (mem : Loaded s.external) (ready : ReadyToStep s)
    (ip : s.RIP = Startup.entry) (sp : stackPtr s = 0x103feffc0) (words : DataWords s.external) :
    ∃ t, Path OffGate s t ∧ InstallEntry t ∧ DataWords t.external ∧ ReturnPC t.external := by
  obtain ⟨a,p,ra,ia,sa,top,ma,da⟩ := start_main mem ready ip sp
  obtain ⟨b,t,q,r,h,dt⟩ := main_setup ma ra ia sa
  have addr : (0x103feffb8 : Word).toNat = 0x103feffb8 := rfl
  have w : DataWords a.external := words.kept da (by unfold SpanAt; intros; omega)
  have ret : ReturnPC a.external := by
    change memLoad a.external (stackPtr a) 64 = pcAt 0x13 at top
    rw [sa] at top
    exact top
  exact ⟨t,Path.early ((ParserRoute.ofLocal p).join ((ParserRoute.ofLocal q).join
    (.ofLocal r))),h,w.kept dt (by unfold StackBelow; intros; omega),
    ret.keep dt (by unfold StackBelow; intros; omega)⟩

structure Outer (s : CPU) : Prop where
  loaded : Loaded s.external
  sp : stackPtr s = 0x103feff80
  bp : gpr s 5 = 0x103feffb0
  ret : ReturnPC s.external
  argv : ArgvWords s.external

theorem Outer.same (h : Outer s) (mem : t.external = s.external)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5) : Outer t :=
  ⟨by rw [mem]; exact h.loaded,sp.trans h.sp,bp.trans h.bp,
    by rw [mem]; exact h.ret,by rw [mem]; exact h.argv⟩

structure Registers (s : CPU) : Prop extends Outer s where
  cap : gpr s 13 = 4096
  base : gpr s 12 = 0x10001c0d0

theorem Registers.same (h : Registers s) (mem : t.external = s.external)
    (sp : gpr t 4 = gpr s 4) (bp : gpr t 5 = gpr s 5)
    (cap : gpr t 13 = gpr s 13) (base : gpr t 12 = gpr s 12) : Registers t :=
  ⟨h.toOuter.same mem sp bp,cap.trans h.cap,base.trans h.base⟩

theorem installed {v : BitVec 32} (h : Installer.MainResult s v)
    (ret : ReturnPC s.external) :
    ∃ t, Path OffGate s t ∧
      ((v = 0 ∧ Binary.Site preludeCode t 0x41d ∧ Outer t) ∨
       (v ≠ 0 ∧ Binary.Site preludeCode t 0x60 ∧ Registers t ∧ DataWords t.external)) := by
  have init : Outer s := ⟨h.mem,h.sp,h.bp,ret,h.words.argv⟩
  obtain ⟨a,pa,ga,test⟩ := at33 h.site.tracked
  obtain ⟨b,pb,gb⟩ := at35 pa
  have val : dword s 0 = v := by
    rw [dword,h.value,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  simp only [test,val,beq_iff_eq] at pb
  by_cases zero : v = 0
  · rw [ite_eq_left zero] at pb
    have regs := gb.trans ga
    exact ⟨b,.early (.ofLocal pb.route),.inl ⟨zero,pb.toSite,
      init.same pb.mem (congrFun regs 4) (congrFun regs 5)⟩⟩
  rw [ite_eq_right zero] at pb
  obtain ⟨c,pc,gc⟩ := at3b pb
  obtain ⟨d,pd,gd⟩ := at41 pc
  obtain ⟨t,pt,gt⟩ := at48 pd
  rw [gd,gc,gb,ga] at gt
  exact ⟨t,.early (.ofLocal pt.route),.inr ⟨zero,pt.toSite,
    ⟨init.same pt.mem (congrFun gt 4) (congrFun gt 5),congrFun gt 13,congrFun gt 12⟩,
    by rw [pt.mem]; exact h.words⟩⟩

end JobChannel.HTTPS.Agent.ProcessTools.Main
