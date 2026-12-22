import Harness.Proofs.ProcessToolsChmod

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (installCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {t s origin a b u y : CPU} {i : Nat} {e : Entry} {v : BitVec 32} {ok : Bool}

private theorem resetFlag (h : Binary.Site installCode s 0x2235) :
    ∃ t, ToolsTrace.Cursor installCode s t 0x2238 ∧ gpr t = setReg (gpr s) 15 0 := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h.tracked 0x2238
    (xor_r32_r32_rex_effect_step 0x100002235 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100002235 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  have z : ((dword s 15 ^^^ dword s 15).setWidth 64) = 0 := by rw [BitVec.xor_self]; rfl
  rw [← z]
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

private theorem signTest (h : ToolsTrace.Cursor installCode origin s 0x2238) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x223b ∧
      gpr t = gpr s ∧ cond t 9 = !(gpr s 0).msb := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x223b
    (test_r64_r64_effect_step 0x100002238 0x48 0xc0 (by decide) (by decide))
    (test_r64_r64_effect_exact 0x100002238 0x48 0xc0 (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_,?_⟩
  · exact funext fun j => e.agrees.agree (.reg j) (by change _ ∉ [Component.flags,.rip]; simp) rfl
  · have z : (CoreTransfer.status t).SF = ((gpr s 0) &&& (gpr s 0)).msb := e.flags.2.2.2.2.1
    rw [CoreTransfer.cond,condHolds_9,z,BitVec.and_self]

private theorem setFlag (h : ToolsTrace.Cursor installCode origin s 0x223b) :
    ∃ t, ToolsTrace.Cursor installCode origin t 0x223f ∧
      gpr t = setReg (gpr s) 15 (mergeGPR 8 (if cond s 9 then 1 else 0) (gpr s 15)) := by
  obtain ⟨t,go,e⟩ := ToolsTrace.exec h 0x223f
    (X86Proofs.Lift.StepEffect.atFlags fun c =>
      setcc_r8_rex_effect_step 0x10000223b 9 0x41 (by decide) 0xc7 (by decide) c)
    (X86Proofs.Lift.StepExact.atFlags fun c =>
      setcc_r8_rex_effect_exact 0x10000223b 9 0x41 (by decide) 0xc7 (by decide) c)
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.rip]; simp; exact ne) rfl

theorem ChmodTrap.finish (h : ChmodTrap s a u e) (call : ChmodCall t s e)
    (mem : Loaded t.external) (post : Wrapper.Resumed u b) :
    ∃ z, Path OffGate b z ∧ FileDone t z (!(gpr b 0).msb) := by
  obtain ⟨y,back,frame,site,ret⟩ := h.leave call mem post
  obtain ⟨c,p,gc⟩ := resetFlag site
  obtain ⟨d,q,gd,test⟩ := signTest p
  obtain ⟨z,r,gz⟩ := setFlag q
  have other (j : Reg) (ne : j ≠ 15) : gpr z j = gpr y j := by
    rw [gz,gd,gc]
    simp only [setReg,ite_eq_right ne]
  have result : FileFrame t z :=
    ⟨by rw [r.mem]; exact frame.diff,by rw [r.mem]; exact frame.stack,
      (other 4 (by decide)).trans frame.sp,(other 5 (by decide)).trans frame.bp⟩
  refine ⟨z,back.join (.late r.route),result,r.toSite,?_⟩
  have code : gpr c 0 = gpr b 0 := (congrFun gc 0).trans ret
  have zero : gpr d 15 = 0 := by rw [gd,gc]; rfl
  rw [gz,test,code,zero]
  cases (gpr b 0).msb <;> rfl

private theorem moveFlag (h : FileDone t s ok) :
    ∃ a, ToolsTrace.Cursor installCode s a 0x2242 ∧
      gpr a = setReg (gpr s) 0 (if ok then 1 else 0) := by
  obtain ⟨a,go,e⟩ := ToolsTrace.exec h.site.tracked 0x2242
    (mov_r32_r32_rex_effect_step 0x10000223f 0x44 0xf8 (by decide) (by decide))
    (mov_r32_r32_rex_effect_exact 0x10000223f 0x44 0xf8 (by decide) (by decide))
    h.site.rip rfl rfl rfl rfl
  have value : (dword s 15).setWidth 64 = (if ok then 1 else 0) := by
    rw [dword,h.flag]
    cases ok <;> rfl
  refine ⟨a,go,?_⟩
  rw [← value]
  refine written (t := a) (s := s) (d := 0) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 0,.rip]; simp; exact ne) rfl

structure FileReturn (s : CPU) (i : Nat) (e : Entry) (v : BitVec 32) (ok : Bool) : Prop
    extends RowFrame s i e where
  site : Binary.Site installer s 0x1861
  locals : Locals s.external e v
  value : gpr s 0 = if ok then 1 else 0

theorem FileDone.leave (h : FileDone t s ok) (call : FileCall t i e v) :
    ∃ u, Path OffGate s u ∧ Changed t.external u.external Below ∧ FileReturn u i e v ok := by
  obtain ⟨a,p,ga⟩ := moveFlag h
  have start : Unwind installCode s a 0x2242 0x103feff00 (savedFile t) :=
    ⟨p,by rw [p.mem]; exact h.diff.live call.mem,
      (congrFun ga 4).trans h.sp,by rw [p.mem]; exact h.stack⟩
  unfold savedFile at start
  obtain ⟨b,q,vb,kb⟩ := start.pop 0x2243 3 1
    (pop_r64_effect_step_data 0x100002242 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002242 0x5b (by decide)) rfl rfl rfl
  obtain ⟨c,g,_,kc⟩ := q.pop 0x2245 12 2
    (pop_r64_rex_effect_step_data 0x100002243 0x41 0x5c (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002243 0x41 0x5c (by decide) (by decide)) rfl rfl rfl
  obtain ⟨d,o,vd,kd⟩ := g.pop 0x2247 14 2
    (pop_r64_rex_effect_step_data 0x100002245 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002245 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨w,r,_,kw⟩ := o.pop 0x2249 15 2
    (pop_r64_rex_effect_step_data 0x100002247 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x100002247 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨z,last,vz,kz⟩ := r.pop 0x224a 5 1
    (pop_r64_effect_step_data 0x100002249 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100002249 0x5d (by decide)) rfl rfl rfl
  obtain ⟨u,path,ready,ip,sp,mem,ku⟩ := last.back rfl rfl
  have diff : Changed t.external u.external Below := by rw [mem]; exact h.diff
  have row : RowFrame u i e := by
    refine ⟨diff.live call.mem,call.words.kept diff (by unfold Below StackBelow; intros; omega),
      call.entry,sp,(ku 5 (by decide)).trans (vz.trans call.bp),?_,?_⟩
    · rw [ku 3 (by decide),kz 3 (by decide),kw 3 (by decide),kd 3 (by decide),
        kc 3 (by decide),vb,call.index]
    · rw [ku 14 (by decide),kz 14 (by decide),kw 14 (by decide),vd,call.offset]
  refine ⟨u,.late path,diff,row,⟨ready,ip,wide,row.mem.code installerFound⟩,
    call.locals.kept (diff.widen (fun _ => Or.inl)),?_⟩
  rw [ku 0 (by decide),kz 0 (by decide),kw 0 (by decide),kd 0 (by decide),
    kc 0 (by decide),kb 0 (by decide),ga]
  rfl

end JobChannel.HTTPS.Agent.ProcessTools.Installer
