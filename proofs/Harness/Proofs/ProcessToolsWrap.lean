import Harness.Proofs.ToolsElfInvoke
import Harness.Proofs.ProcessToolsLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace JobChannel.HTTPS.Agent.ProcessTools.Wrapper
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open ToolsShared ToolsArgs ToolsElf
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t a u origin : CPU} {ret : Nat}

theorem enter (site : Binary.Site wrapperCode s 0x2250) (layout : LibLayout wrapperCode s) :
    ∃ t, LibAt wrapperCode s t 0x225d (libSpill s) ∧
      gpr t 0 = gpr s 7 ∧ gpr t 7 = gpr s 6 ∧ gpr t 6 = gpr s 2 := by
  obtain ⟨a,h,keep⟩ := libEnter site layout 0x2251 0x2254 (fun p => at2251 p) rfl rfl rfl
  obtain ⟨b,pb,gb⟩ := at2254 h.toSite.tracked
  obtain ⟨c,pc,gc⟩ := at2257 pb
  obtain ⟨t,pt,gt⟩ := at225a pc
  refine ⟨t,h.move pt ?_,?_⟩
  · intro r hr
    rw [gt,gc,gb]
    simp only [libFixed,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [gt,gc,gb]
    exact ⟨keep 7 (by decide) (by decide),keep 6 (by decide) (by decide),
      keep 2 (by decide) (by decide)⟩

theorem leave (site : Binary.Site wrapperCode t 0x225f) (layout : LibLayout wrapperCode s)
    (mem : t.external = libSpill s) (sp : stackPtr t = pushAddr s)
    (resume : ToolsTrace.needed (stackTop s) = 0) :
    ∃ u, ToolsTrace.LocalPath wrapperCode t u ∧ ReadyToStep u ∧ u.RIP = stackTop s ∧
      u.external = t.external ∧ stackPtr u = stackPtr s + 8 ∧ gpr u 5 = gpr s 5 ∧
      ∀ r : Reg, r ≠ 4 → r ≠ 5 → gpr u r = gpr t r := by
  obtain ⟨slot,val,ra,tar⟩ := layout.slot t mem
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

end JobChannel.HTTPS.Agent.ProcessTools.Wrapper
