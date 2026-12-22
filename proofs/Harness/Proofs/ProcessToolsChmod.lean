import Harness.Proofs.ProcessToolsClose

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (installCode installFound wrapperCode wrapperFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {t s a b u x y : CPU} {fd result : Word} {e : Entry}

structure ChmodCall (t s : CPU) (e : Entry) : Prop extends FileFrame t s where
  site : Binary.Site installCode s 0x2230
  nr : gpr s 7 = 10
  ptr : gpr s 6 = pcAt e.addr
  mode : gpr s 2 = word e.mode

theorem CloseTrap.back (h : CloseTrap t u e fd result) (post : Resumed u b) :
    ∃ s, Path OffGate b s ∧
      ((result.msb || (gpr b 0).msb) = true ∧ FileDone t s false ∨
       (result.msb || (gpr b 0).msb) = false ∧ ChmodCall t s e) := by
  have start : Binary.Site installCode b 0x221b :=
    ⟨post.ready,by rw [post.ip,h.site.rip]; rfl,h.site.wide,
      CodeIn.of_external_eq post.mem h.site.text⟩
  obtain ⟨x,p,g⟩ := ToolsElf.afterClose_traced start
  rw [post.regs 2 (by decide),h.status] at p
  have kept (r : Reg) (hr : r ∈ unchangedRegs) : gpr x r = gpr u r :=
    (congrFun g r).trans (post.regs r hr)
  have frame : FileFrame t x :=
    ⟨by rw [p.mem,post.mem]; exact h.diff,by rw [p.mem,post.mem]; exact h.stack,
      (kept 4 (by decide)).trans h.sp,(kept 5 (by decide)).trans h.bp⟩
  by_cases bad : (result.msb || (gpr b 0).msb) = true
  · rw [ite_eq_left bad] at p
    exact ⟨x,.late p.route,.inl ⟨bad,frame,p.toSite,(kept 15 (by decide)).trans h.zero⟩⟩
  rw [ite_eq_right bad] at p
  obtain ⟨s,q,nr,ptr,mode,keep⟩ := ToolsElf.chmodInstall_traced p.toSite
  have done : FileFrame t s :=
    ⟨by rw [q.mem]; exact frame.diff,by rw [q.mem]; exact frame.stack,
      (keep 4 (by decide)).trans frame.sp,(keep 5 (by decide)).trans frame.bp⟩
  exact ⟨s,.late (p.route.join q.route),.inr ⟨Bool.eq_false_iff.mpr bad,done,q.toSite,nr,
    ptr.trans ((kept 14 (by decide)).trans h.name),mode.trans ((kept 3 (by decide)).trans h.mode)⟩⟩

structure ChmodTrap (s a u : CPU) (e : Entry) : Prop where
  push : ToolsTrace.Pushed s a 0x2250 (pcAt 0x2235)
  layout : LibLayout wrapperCode a
  atTrap : LibAt wrapperCode a u 0x225d (libSpill a)
  diff : Changed s.external u.external FullArea
  nr : gpr u 0 = 10
  ptr : gpr u 7 = pcAt e.addr
  mode : gpr u 6 = word e.mode

theorem ChmodCall.enter (h : ChmodCall t s e) (mem : Loaded t.external) :
    ∃ a u, Path OffGate s u ∧ ChmodTrap s a u e := by
  have live := h.diff.live mem
  have pushed : pushAddr s = 0x103fefef8 := by rw [pushAddr,h.sp]; rfl
  obtain ⟨a,push⟩ := ToolsElf.call2230_traced h.site
    (live.write (by rw [pushed]; unfold Area; decide))
  have room : ToolsShared.Room a := by unfold ToolsShared.Room; rw [push.sp,pushed]; decide
  have top : stackTop a = pcAt 0x2235 := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  have first : Changed s.external a.external FullArea := by
    rw [push.mem,pushed]
    exact (change _ _ _ (by decide)).widen (by
      change ∀ i, 0x103fefef8 ≤ i ∧ i < 0x103feff00 → StackBelow _ i
      unfold StackBelow
      intros
      omega)
  have second : Changed a.external (libSpill a) FullArea := by
    have addr : pushAddr a = 0x103fefef0 := by rw [pushAddr,push.sp,pushed]; rfl
    refine (spill room).widen ?_
    rw [addr]
    change ∀ i, 0x103fefef0 ≤ i ∧ i < 0x103fefef8 → StackBelow _ i
    unfold StackBelow
    intros
    omega
  have loaded := first.live live
  have layout := libLayout room loaded (by rw [top]; decide) wrapperFound
  obtain ⟨u,pos,nr,ptr,mode⟩ :=
    Wrapper.enter ⟨push.ready,push.rip,h.site.wide,loaded.code wrapperFound⟩ layout
  have delta : Changed s.external u.external FullArea := by rw [pos.mem]; exact first.trans second
  have off : OffGate s := by unfold OffGate; rw [h.site.rip]; decide
  exact ⟨a,u,.cons off push.trace (.late pos.path),push,layout,pos,delta,
    nr.trans ((push.keep 7 (by decide)).trans h.nr),
    ptr.trans ((push.keep 6 (by decide)).trans h.ptr),
    mode.trans ((push.keep 2 (by decide)).trans h.mode)⟩

theorem ChmodTrap.leave (h : ChmodTrap s a u e) (call : ChmodCall t s e)
    (mem : Loaded t.external) (post : Wrapper.Resumed u b) :
    ∃ y, Path OffGate b y ∧ FileFrame t y ∧ Binary.Site installCode y 0x2235 ∧
      gpr y 0 = gpr b 0 := by
  obtain ⟨y,back⟩ := Wrapper.back h.push h.layout h.atTrap post
  have change : Changed s.external y.external FullArea := by rw [back.mem,post.mem]; exact h.diff
  have frame : FileFrame t y :=
    ⟨call.diff.trans (change.widen (by unfold FullArea Below StackBelow; intros; omega)),
      call.stack.keep change (by
        change ∀ i, StackBelow 0x103feff00 i → i < 0x103feff00
        exact fun _ hi => hi.2),
      back.sp.trans call.sp,(back.regs 5 (by decide)).trans call.bp⟩
  exact ⟨y,.late back.path,frame,⟨back.ready,back.ip,wide,(frame.diff.live mem).code installFound⟩,
    back.result⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer
