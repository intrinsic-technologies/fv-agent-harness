import Harness.Proofs.ProcessResultsStatPath

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

namespace JobChannel.HTTPS.Agent.ProcessResults.Stat
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open ToolsEffects (body1b4c body1e7f body1e7fFound body2000 body2000Found)
open _root_.JobChannel.Harness
open Kernel.Spec.Guarantees.ProcessView

variable {s t u origin : CPU} {r : KernelRun} {k n : Nat}

def Success : Prop :=
  ∀ {s : CPU} {mode uid size : Nat}, Binary.Site body1b4c s 0x1b6a →
    ToolsShared.Room s → StackRoom s → gpr s 5 = stackPtr s + 0xc0 → PartialReply s [] →
    Fields s mode uid size →
    ∃ t, ProcessTools.Path ProcessTools.OffGate s t ∧ Output s t (true,ResultIO.metadata
      (decide (mode &&& 0o170000 = 0o40000)) (mode % 512) uid size)

theorem replay (service : Stat.Call r k n) (fmt : Format) : Replay r k n := by
  intro i f a live j s session tag current entry
  obtain ⟨e,l,t,order,visit,ret⟩ := service session tag current entry
  obtain ⟨u,o,route,invoke,out⟩ := fmt tag entry ret
  obtain ⟨last,le,h⟩ := session.route visit route
  exact ⟨[e],last,u,o,Nat.le_trans order le,h,invoke,out⟩

private theorem at1b61 (h : ToolsTrace.Cursor body1b4c origin s 0x1b61) :
    ∃ t, ToolsTrace.Cursor body1b4c origin t 0x1b64 ∧
      gpr t = gpr s ∧
      cond t 8 = (gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x1b64
    (test_r64_r64_effect_step 0x100001b61 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100001b61 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_8,z,BitVec.and_self]

private theorem at1b64 (h : ToolsTrace.Cursor body1b4c origin s 0x1b64) :
    ∃ t, ToolsTrace.Cursor body1b4c origin t (if cond s 8 then 0x1f11 else 0x1b6a) ∧
      gpr t = gpr s := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h (if cond s 8 then 0x1f11 else 0x1b6a)
    (StepEffect.mono_pre (pre' := fun s => s.RIP = 0x100001b64) (jcc_rel32_effect_step 0x100001b64 8 0x3a7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    (StepExact.mono_pre (pre' := fun s => s.RIP = 0x100001b64) (jcc_rel32_effect_exact 0x100001b64 8 0x3a7) (fun _ ip => ⟨ip, fun _ => Nat.lt_of_lt_of_le (by decide) h.wide⟩))
    h.rip rfl rfl rfl (by change (if cond s 8 then pcAt 0x1f11 else pcAt 0x1b6a) = _; cases cond s 8 <;> rfl)
  refine ⟨t,go,?_⟩
  exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem statusTest (h : Binary.Site body1b4c s 0x1b61) :
    ∃ t, ToolsTrace.Cursor body1b4c s t (if (gpr s 0).msb then 0x1f11 else 0x1b6a) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ea,f⟩ := at1b61 h.tracked
  obtain ⟨t,pt,et⟩ := at1b64 pa
  rw [f] at pt
  exact ⟨t,pt,et.trans ea⟩

private theorem errorArg (h : Binary.Site body1e7f s 0x1f11) :
    ∃ t, ToolsTrace.Cursor body1e7f s t 0x207a ∧ gpr t = setReg (gpr s) 7 0x10000329d := by
  obtain ⟨a,pa,ea⟩ := ToolsTrace.exec h.tracked 0x1f18
    (lea_r64_effect_step 0x100001f11 0x48 (by decide) 7 (.rip 0x1385) (by decide) (by decide) (by decide))
    (lea_r64_effect_exact 0x100001f11 0x48 (by decide) 7 (.rip 0x1385) (by decide) (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  have regs : gpr a = setReg (gpr s) 7 0x10000329d := by
    refine written (t := a) (s := s) (d := 7) ea.writes ?_
    intro j ne
    exact ea.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl
  obtain ⟨t,pt,et⟩ := ToolsTrace.exec pa 0x207a
    (jmp_rel32_effect_step_data 0x100001f18 0x15d (Nat.lt_of_lt_of_le (by decide) h.wide))
    (jmp_rel32_effect_exact_data 0x100001f18 0x15d (Nat.lt_of_lt_of_le (by decide) h.wide))
    pa.rip rfl rfl rfl rfl
  refine ⟨t,pt,Eq.trans ?_ regs⟩
  exact funext fun j => et.agrees.agree (.reg j) (by change _ ∉ [Component.rip]; simp) rfl

private theorem validPath {a : Tools.Action} {f : Frame} (entry : Entry s f a) :
    0 ∉ a.first.bytes ∧ a.first.bytes.length ≤ 299 := by
  obtain ⟨p,eq,len,clean,_⟩ := (ToolsArgs.canonical_buffer
    (Tools.prepare_safe entry.prepared).first.2).layout
  rw [List.append_cancel_right eq]
  exact ⟨clean,by omega⟩

theorem format (ok : Success) (failed : GuardedAt207a) : GuardedFormat := by
  intro r k a e s t f tag entry ret
  obtain ⟨x,px,ex⟩ := statusTest ret.site
  rw [BitVec.msb_eq_toInt,ret.result] at px
  have sp : stackPtr x = stackPtr t := by change gpr x 4 = _; rw [ex]; rfl
  have space := entry.space
  have low := entry.low
  unfold StackRoom at space
  have room : ToolsShared.Room x := by rw [ToolsShared.Room,sp,ret.sp]; omega
  have saved := SavedSlots.same sp px.mem
  by_cases err : e.code r < 0
  · rw [ite_eq_left (decide_eq_true err)] at px
    obtain ⟨y,py,ey⟩ := errorArg ⟨px.ready,px.rip,wide,(ret.buf.same px.mem).image.code body1e7fFound⟩
    have ptr : stackPtr y = stackPtr x := by change gpr y 4 = _; rw [ey]; rfl
    have buf := (ret.buf.same px.mem).same py.mem
    have path : Resident y.external 0x10002c0d0 (a.first.bytes ++ [0]) := by
      rw [py.mem,px.mem]; exact ret.first
    obtain ⟨clean,len⟩ := validPath entry
    obtain ⟨z,trace,out⟩ := failed (name := "stat") (v := gpr t 0)
      ⟨py.ready,py.rip,wide,buf.image.code body2000Found⟩ buf
      (by rw [ToolsShared.Room,ptr]; exact room)
      (by rw [ptr,sp,ret.sp]; omega) (by rw [ey]; exact Message.namestat)
      (by rw [ey,ex]; rfl) path clean len
    rw [ret.result] at out
    refine ⟨z,.failed .stat (e.code r),((guardedLocal px.route).join (guardedLocal py.route)).join trace,
      ?_,out.earlier ((ret.toSavedSlots.trans saved).trans (.same ptr py.mem))⟩
    simp only [ResultIO.Invoke,tag]
    exact ⟨e,rfl,ret.file,by rw [ite_eq_left err]⟩
  · rw [decide_eq_false err,ite_eq_right (by decide : ¬ false = true)] at px
    obtain ⟨inode,atPath,fields⟩ := ret.fields (by omega)
    have bp : gpr x 5 = stackPtr x + 0xc0 := by rw [ex,ret.bp,entry.bp,sp,ret.sp]
    have fx : Fields x (Files.mode (fsRam r e.issue) inode) (Files.owner (fsRam r e.issue) inode)
        (Files.size (fsRam r e.issue) inode) :=
      ⟨by rw [px.mem,sp]; exact fields.modeEq,by rw [px.mem,sp]; exact fields.uidEq,
        by rw [px.mem,sp]; exact fields.sizeEq⟩
    obtain ⟨z,trace,out⟩ := ok px.toSite room (by rw [StackRoom,sp,ret.sp]; exact space) bp (ret.buf.same px.mem) fx
    let m := fsRam r e.issue
    let mode := Files.mode m inode
    refine ⟨z,.info (decide (mode &&& 0o170000 = 0o40000)) (mode % 512)
        (Files.owner m inode) (Files.size m inode),
      (guardedLocal px.route).join trace,?_,out.earlier (ret.toSavedSlots.trans saved)⟩
    simp only [ResultIO.Invoke,tag]
    refine ⟨e,rfl,ret.file,?_⟩
    rw [ite_eq_right err]
    exact ⟨inode,atPath,rfl⟩

end JobChannel.HTTPS.Agent.ProcessResults.Stat
