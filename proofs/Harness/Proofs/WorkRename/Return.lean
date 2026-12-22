import Harness.Proofs.WorkRename.Spec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.WorkRename
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared ToolsArgs ToolsElf

variable {s t v : CPU}

theorem Trap.leave (h : Trap s t) (lo : 0x103ef0408 ≤ (stackPtr s).toNat)
    (hi : (stackPtr s).toNat ≤ 0x103ff0000) (image : Loaded s.external)
    (rd : ReadyToStep v) (ip : v.RIP = pcAt 0x225f) (sp : stackPtr v = stackPtr t)
    (mem : Changed t.external v.external (fun _ => False)) :
    ∃ u, ToolsTrace.LocalPath wrapperCode v u ∧ ReadyToStep u ∧ u.RIP = pcAt 0x19e6 ∧
      Changed s.external u.external (Spills s 2) ∧ stackPtr u = stackPtr s ∧
      gpr u 5 = gpr s 5 ∧ gpr u 0 = gpr v 0 := by
  have eight : (8 : Word).toNat = 8 := rfl
  have pos : (stackPtr s - 8).toNat = (stackPtr s).toNat - 8 := by
    rw [sub_nat (by omega),eight]
  have pos' : (stackPtr t).toNat = (stackPtr s).toNat - 8 - 8 := by
    rw [h.sp,sub_nat (by omega),pos,eight]
  have next : stackPtr t + 8 = stackPtr s - 8 := by rw [h.sp,BitVec.sub_add_cancel]
  have top : stackTop v = gpr s 5 := by
    change memLoad v.external (stackPtr v) 64 = _
    rw [sp,mem.load _ _ (by omega) (by simp),h.saved]
  have loaded := mem.live (h.frame.live image)
  have site : Binary.Site wrapperCode v 0x225f := ⟨rd,ip,wide,loaded.code wrapperFound⟩
  obtain ⟨d,dr,di,pop⟩ := ToolsTrace.popReg site
    (loaded.read (.inr (by rw [sp]; omega))) 0x2260 5 1
    (pop_r64_effect_step_data (pcAt 0x225f) 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data (pcAt 0x225f) 0x5d (by decide)) rfl rfl rfl
  have stack : stackPtr d = stackPtr t + 8 := by
    rw [pop.rsp,sp]
    rfl
  have target : stackTop d = pcAt 0x19e6 := by
    change memLoad d.external (stackPtr d) 64 = _
    rw [pop.mem,stack,mem.load _ _ (by rw [next]; omega) (by simp),h.ret]
  have ds : Binary.Site wrapperCode d 0x2260 :=
    ⟨dr,di,site.wide,CodeIn.of_external_eq pop.mem site.text⟩
  have ld : Loaded d.external := pop.mem.symm ▸ loaded
  obtain ⟨u,ret⟩ := ToolsTrace.ret ds (ld.read (.inr (by rw [stack,next]; omega)))
    (by rw [target]; decide) rfl rfl
  have first : Member wrapperCode v := by rw [Member,ip]; decide
  have last : Member wrapperCode d := by rw [Member,di]; decide
  have result := ret.rip.trans target
  refine ⟨u,.cons first pop.trace (.cons last (ret.trace (by rw [result]; kernel_rfl)) (.nil _)),
    ret.ready,result,?_,?_,(ret.keep 5 (by decide)).trans (pop.set.trans top),
    (ret.keep 0 (by decide)).trans (pop.keep 0 (by decide))⟩
  · rw [ret.mem,pop.mem]
    exact h.frame.trans (mem.widen (fun _ bad => False.elim bad))
  · rw [ret.rsp,stack,next,BitVec.sub_add_cancel]

end JobChannel.HTTPS.Agent.WorkRename
