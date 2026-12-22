import Harness.Proofs.WorkChmodGuard
import Harness.Proofs.WorkChmodGuardSpec
import Harness.Proofs.ProcessToolsWrap

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

namespace JobChannel.HTTPS.Agent.WorkChmod
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ProcessResults Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsElf (modeGuardCode modeGuardFound octalCode octalFound goodMode modeBounds octalArithmetic)
open Controller (word natWord)

variable {s t u : CPU} {xs : Bytes}
open ToolsElf (wrapperCode wrapperFound)

private theorem leave {a : CPU} (entry : ToolsShared.Room a)
    (layout : LibLayout wrapperCode a) (trap : LibAt wrapperCode a t 0x225d (libSpill a))
    (site : Binary.Site wrapperCode u 0x225f) (image : Loaded u.external)
    (mem : Changed t.external u.external (fun _ => False))
    (sp : stackPtr u = stackPtr t) (resume : ToolsTrace.needed (stackTop a) = 0) :
    ∃ v, Safe u v ∧ ReadyToStep v ∧ v.RIP = stackTop a ∧
      v.external = u.external ∧ stackPtr v = stackPtr a + 8 ∧ gpr v 5 = gpr a 5 ∧
      gpr v 0 = gpr u 0 := by
  obtain ⟨_,val,_,tar⟩ := layout.slot t trap.mem
  have addr := entry.push
  unfold ToolsShared.Room at entry
  have top : stackTop u = gpr a 5 := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [sp,trap.sp,mem.load _ _ (by omega) (by intros; trivial),val]
  have read : DataReadable u (stackPtr u) 8 := by
    rw [sp,trap.sp]
    exact image.read (.inr (by omega))
  obtain ⟨d,rd,ip,pop⟩ := ToolsTrace.popReg site read 0x2260 5 1
    (pop_r64_effect_step_data (pcAt 0x225f) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt 0x225f) 0x5d (by decide)) rfl rfl rfl
  have stack : stackPtr d = stackPtr a := by
    rw [pop.rsp,sp,trap.sp,pushAddr]
    exact BitVec.sub_add_cancel _ _
  have target : stackTop d = stackTop a := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,stack,mem.load _ _ (by omega) (by intros; trivial),tar]
  have ds : Binary.Site wrapperCode d 0x2260 :=
    ⟨rd,ip,site.wide,CodeIn.of_external_eq pop.mem site.text⟩
  have ra : DataReadable u (stackPtr a) 8 := image.read (.inr (by omega))
  obtain ⟨v,r⟩ := ToolsTrace.ret ds (by rw [stack]; exact ra.of_external_eq pop.mem)
    (by rw [target]; exact layout.target) rfl rfl
  have result := r.rip.trans target
  exact ⟨v,continuation site.rip pop.trace
      (continuation ip (r.trace (by rw [result,resume])) (.nil _)),r.ready,
    result,r.mem.trans pop.mem,by rw [r.rsp,stack],
    (r.keep 5 (by decide)).trans (pop.set.trans top),
    (r.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩

theorem guardedTrap {md : Nat} (ready : ReadyToStep t) (ip : t.RIP = pcAt 0x225d)
    (frame : Changed s.external t.external (Spills s 2)) (nr : gpr t 0 = 10)
    (path : gpr t 7 = 0x10002c0d0) (mode : (gpr t 6).toNat = md)
    (back : ∀ u : CPU, ReadyToStep u → u.RIP = pcAt 0x225f →
      Changed t.external u.external (fun _ => False) → stackPtr u = stackPtr t →
      ∃ v, Safe u v ∧ Exit s v 0x1f97 ∧ gpr v 0 = gpr u 0) : GuardedTrap s t md := by
  refine ⟨⟨ready,ip,frame,nr,path,mode,?_⟩,back⟩
  intro u ok atPc kept sp
  obtain ⟨v,p,out,res⟩ := back u ok atPc kept sp
  exact ⟨v,Safe.route p,out,res⟩

theorem wrapper {md : Nat} (site : Binary.Site octalCode s 0x1f92)
    (mem : Loaded s.external) (low : 0x103ef0408 ≤ (stackPtr s).toNat)
    (high : (stackPtr s).toNat + 8 ≤ 0x103ff0000)
    (nr : gpr s 7 = 10) (path : gpr s 6 = 0x10002c0d0)
    (mode : (gpr s 2).toNat = md) : ∃ t, Safe s t ∧ GuardedTrap s t md := by
  have room : ToolsShared.Room s := ⟨by omega,high⟩
  have addr := room.push
  obtain ⟨a,p⟩ := call1f92 site (mem.write (.inr (by omega)))
  obtain ⟨dest,ret,first,diff⟩ := pushed p low high
  have image := first.live mem
  have layout := libLayout dest image (by rw [ret]; decide) wrapperFound
  have start : Binary.Site wrapperCode a 0x2250 :=
    ⟨p.ready,p.rip,site.wide,image.code wrapperFound⟩
  obtain ⟨t,trap,num,arg,mdReg⟩ := ProcessTools.Wrapper.enter start layout
  have change : Changed s.external t.external (Spills s 2) := by
    rw [trap.mem]; exact diff
  refine ⟨t,continuation site.rip p.trace (late trap.path),
    guardedTrap trap.ready trap.rip change ?_ ?_ ?_ ?_⟩
  · rw [num,p.keep 7 (by decide),nr]
  · rw [arg,p.keep 6 (by decide),path]
  · rw [mdReg,p.keep 2 (by decide),mode]
  · intro u ready ip frame sp
    have load := frame.live (change.live mem)
    obtain ⟨v,route,ok,pc,eq,rsp,bp,rax⟩ := leave dest layout trap
      ⟨ready,ip,site.wide,load.code wrapperFound⟩ load frame sp (by rw [ret]; exact p.resume)
    refine ⟨v,route,⟨ok,pc.trans ret,?_,?_,bp.trans (p.keep 5 (by decide))⟩,rax⟩
    · rw [eq]
      exact change.trans (frame.widen (fun _ h => h.elim))
    · rw [rsp,p.sp,pushAddr,BitVec.sub_add_cancel]

end JobChannel.HTTPS.Agent.WorkChmod
