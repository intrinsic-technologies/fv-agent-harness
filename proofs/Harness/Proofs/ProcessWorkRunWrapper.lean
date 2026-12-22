import Harness.Proofs.ProcessToolsWrap
import Harness.Proofs.ProcessWorkRunGuard
import Harness.Proofs.ToolsSharedLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Harness.Proofs.ProcessWorkRun.Wrapper
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.HTTPS.Agent.ProcessResults
open ToolsShared ToolsArgs ToolsElf
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u origin : CPU} {ret : Nat}

private theorem restore (site : Binary.Site wrapperCode t 0x225f) (layout : LibMemory wrapperCode s t.external)
    (sp : stackPtr t = pushAddr s)
    (resume : ToolsTrace.needed (stackTop s) = 0) :
    ∃ u, ToolsTrace.LocalPath wrapperCode t u ∧ ReadyToStep u ∧ u.RIP = stackTop s ∧
      u.external = t.external ∧ stackPtr u = stackPtr s + 8 ∧ gpr u 5 = gpr s 5 ∧
      ∀ r : Reg, r ≠ 4 → r ≠ 5 → gpr u r = gpr t r := by
  obtain ⟨slot,val,ra,tar⟩ := layout.slot t rfl
  have top : stackTop t = gpr s 5 := by
    change memLoad t.external (stackPtr t) 64 = _
    rw [sp,val]
  obtain ⟨d,rd,ip,pop⟩ := ToolsTrace.popReg site (by rw [sp]; exact slot) 0x2260 5 1
    (pop_r64_effect_step_data (pcAt 0x225f) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt 0x225f) 0x5d (by decide)) rfl rfl rfl
  have stack : stackPtr d = stackPtr s := by rw [pop.rsp,sp,pushAddr]; exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop s := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,stack,tar]
  have ds : Binary.Site wrapperCode d 0x2260 :=
    ⟨rd,ip,site.wide,CodeIn.of_external_eq pop.mem site.text⟩
  obtain ⟨u,r⟩ := ToolsTrace.ret ds (by rw [stack]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact layout.target) rfl rfl
  have first : Member wrapperCode t := by rw [Member,site.rip]; decide
  have last : Member wrapperCode d := by rw [Member,ip]; decide
  have result := r.rip.trans target
  refine ⟨u,.cons first pop.trace (.cons last (r.trace (by rw [result,resume])) (.nil _)),
    r.ready,result,r.mem.trans pop.mem,by rw [r.rsp,stack],(r.keep 5 (by decide)).trans
    (pop.set.trans top),?_⟩
  intro x x4 x5
  exact (r.keep x (by simpa using x4)).trans (pop.keep x (by simp; exact ⟨x4,x5⟩))

structure Frame (s a t : CPU) (ret : Nat) : Prop where
  pushed : ToolsTrace.Pushed s a 0x2250 (pcAt ret)
  entered : LibAt wrapperCode a t 0x225d (libSpill a)
  loaded : Loaded a.external
  room : ToolsShared.Room a
  top : stackTop a = pcAt ret
  stack : (stackPtr a).toNat = (stackPtr s).toNat - 8
  low : 0x103ef0408 ≤ (stackPtr s).toNat
  writes : Changed s.external t.external (Spills s 2)
  number : gpr t 0 = gpr s 7
  arg0 : gpr t 7 = gpr s 6
  arg1 : gpr t 6 = gpr s 2

theorem enter (off : ProcessTools.OffGate s) (push : ToolsTrace.Pushed s a 0x2250 (pcAt ret))
    (image : Loaded s.external) (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat ≤ 0x103ff0000)
    (small : (pcAt ret).toNat < memoryLimit Mem) :
    ∃ t, Guard s t ∧ Frame s a t ret := by
  have addr : (pushAddr s).toNat = (stackPtr s).toNat - 8 :=
    sub_nat (by change 8 ≤ _; omega)
  have stack := congrArg BitVec.toNat push.sp |>.trans addr
  have room : ToolsShared.Room a := by unfold ToolsShared.Room; omega
  have top : stackTop a = pcAt ret := by
    change memLoad a.external (stackPtr a) 64 = _
    rw [push.sp,push.slot]
  have first : Changed s.external a.external (Spills s 2) := by
    rw [push.mem]
    exact (change _ _ _ (by omega)).widen (by unfold SpanAt Spills; intros; omega)
  have second : Changed a.external (libSpill a) (Spills s 2) := by
    have := room.push
    exact (spill room).widen (by unfold SpanAt Spills; intros; omega)
  have live := first.live image
  have layout := libLayout room live (by rw [top]; exact small) wrapperFound
  have site : Binary.Site wrapperCode a 0x2250 :=
    ⟨push.ready,push.rip,ToolsShared.wide,live.code wrapperFound⟩
  obtain ⟨t,h,n,x,y⟩ := ProcessTools.Wrapper.enter site layout
  refine ⟨t,.cons off push.trace (guarded h.path),push,h,live,room,top,stack,low,?_,
    n.trans (push.keep 7 (by decide)),x.trans (push.keep 6 (by decide)),
    y.trans (push.keep 2 (by decide))⟩
  rw [h.mem]
  exact first.trans second

theorem Frame.leave (h : Frame s a t ret) {P : Nat → Prop}
    (small : (pcAt ret).toNat < memoryLimit Mem)
    (ready : ReadyToStep u) (ip : u.RIP = pcAt 0x225f) (sp : stackPtr u = stackPtr t)
    (changed : Changed t.external u.external P)
    (off : ∀ i, P i → (stackPtr s).toNat ≤ i) :
    ∃ v, Guard u v ∧ ReadyToStep v ∧ v.RIP = pcAt ret ∧ v.external = u.external ∧
      stackPtr v = stackPtr s ∧ gpr v 5 = gpr s 5 ∧ gpr v 0 = gpr u 0 ∧
      (gpr u 15 = gpr t 15 → gpr v 15 = gpr s 15) := by
  rw [h.entered.mem] at changed
  have layout := libMemory h.room h.loaded (by rw [h.top]; exact small) wrapperFound changed
    (by
      intro i _ hi p
      have := off i p
      have := h.stack
      have := h.low
      omega)
  have site : Binary.Site wrapperCode u 0x225f :=
    ⟨ready,ip,ToolsShared.wide,layout.code u rfl⟩
  obtain ⟨v,path,ok,dest,mem,stk,bp,kept⟩ := restore site layout
    (sp.trans h.entered.sp) (by rw [h.top]; exact h.pushed.resume)
  refine ⟨v,guarded path,ok,dest.trans h.top,mem,?_,bp.trans (h.pushed.keep 5 (by decide)),
    kept 0 (by decide) (by decide),?_⟩
  · rw [stk,h.pushed.sp,pushAddr,BitVec.sub_add_cancel]
  · intro same
    rw [kept 15 (by decide) (by decide),same,h.entered.saved 15 (by decide)]
    exact h.pushed.keep 15 (by decide)

end Harness.Proofs.ProcessWorkRun.Wrapper
