import Harness.Proofs.WorkRename.Spec
import Harness.Proofs.ProcessToolsWrap

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.WorkRename
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ToolsElf

variable {s t origin : CPU}

private theorem at19ce (h : ToolsTrace.Cursor ToolsEffects.body19ce origin s 0x19ce) :
    ∃ t, ToolsTrace.Cursor ToolsEffects.body19ce origin t 0x19d5 ∧
      gpr t = setReg (gpr s) 6 (0x10002c0d0) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19d5
    (lea_r64_effect_step 0x1000019ce 0x48 (by decide) 6 (.rip 0x2a6fb) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019ce 0x48 (by decide) 6 (.rip 0x2a6fb) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 6) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.rip]; simp; exact ne) rfl

private theorem at19d5 (h : ToolsTrace.Cursor ToolsEffects.body19ce origin s 0x19d5) :
    ∃ t, ToolsTrace.Cursor ToolsEffects.body19ce origin t 0x19dc ∧
      gpr t = setReg (gpr s) 2 (0x100040220) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19dc
    (lea_r64_effect_step 0x1000019d5 0x48 (by decide) 2 (.rip 0x3e844) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x1000019d5 0x48 (by decide) 2 (.rip 0x3e844) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 2) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 2,.rip]; simp; exact ne) rfl

private theorem at19dc (h : ToolsTrace.Cursor ToolsEffects.body19ce origin s 0x19dc) :
    ∃ t, ToolsTrace.Cursor ToolsEffects.body19ce origin t 0x19e1 ∧
      gpr t = setReg (gpr s) 7 (0xf) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x19e1
    (mov_r32_imm32_effect_step 0x1000019dc 0xbf (by decide) 0xf)
    (mov_r32_imm32_effect_exact 0x1000019dc 0xbf (by decide) 0xf)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 7) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem args (p : Binary.Site ToolsEffects.body19ce s 0x19ce) :
    ∃ t, ToolsTrace.Cursor ToolsEffects.body19ce s t 0x19e1 ∧
      gpr t 7 = 15 ∧ gpr t 6 = 0x10002c0d0 ∧ gpr t 2 = 0x100040220 ∧
      stackPtr t = stackPtr s ∧ gpr t 5 = gpr s 5 := by
  obtain ⟨a,pa,ea⟩ := at19ce p.tracked
  obtain ⟨b,pb,eb⟩ := at19d5 pa
  obtain ⟨c,pc,ec⟩ := at19dc pb
  refine ⟨c,pc,?_⟩
  change gpr c 7 = 15 ∧ gpr c 6 = 0x10002c0d0 ∧ gpr c 2 = 0x100040220 ∧
    gpr c 4 = gpr s 4 ∧ gpr c 5 = gpr s 5
  rw [ec,eb,ea]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem compiledRename : CompiledRename := by
  intro s rd ip mem lo hi
  obtain ⟨b,path,nr,src,dst,sp,bp⟩ := args ⟨rd,ip,wide,mem.code ToolsEffects.body19ceFound⟩
  have eight : (8 : Word).toNat = 8 := rfl
  have pos : (pushAddr b).toNat = (stackPtr s).toNat - 8 := by
    rw [pushAddr,sp,sub_nat (by omega),eight]
  have mb : Loaded b.external := path.mem.symm ▸ mem
  obtain ⟨a,push⟩ := ToolsTrace.direct path.toSite (mb.write (.inr (by omega)))
    0x2250 0x19e6 0x86a rfl rfl rfl rfl (by decide)
  have room : ToolsShared.Room a := by
    unfold ToolsShared.Room
    rw [push.sp]
    omega
  have first : Changed b.external a.external (SpanAt (pushAddr b) 8) := by
    rw [push.mem]; exact change _ _ _ (by omega)
  have ma := first.live mb
  have top : stackTop a = pcAt 0x19e6 := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  have layout := libLayout room ma (by rw [top]; decide) wrapperFound
  obtain ⟨t,run,rax,rdi,rsi⟩ :=
    ProcessTools.Wrapper.enter ⟨push.ready,push.rip,wide,ma.code wrapperFound⟩ layout
  obtain ⟨_,saved,_,ret⟩ := layout.slot t run.mem
  refine ⟨t,⟨b,a,path,push,run⟩,run.ready,run.rip,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [rax,push.keep 7 (by decide),nr]
  · rw [rdi,push.keep 6 (by decide),src]
  · rw [rsi,push.keep 2 (by decide),dst]
  · have pos' := room.push
    rw [push.sp] at pos'
    rw [run.mem,← path.mem]
    exact (first.widen (Q := Spills s 2) (by unfold SpanAt Spills; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Spills; intros; omega))
  · rw [run.sp,pushAddr,push.sp,pushAddr,sp]
  · rw [run.sp,saved,push.keep 5 (by decide),bp]
  · rw [run.sp,pushAddr,BitVec.sub_add_cancel,ret,top]

end JobChannel.HTTPS.Agent.WorkRename
