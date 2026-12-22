import Harness.Proofs.ProcessToolsFullResult
import Harness.Proofs.ProcessToolsUnwind

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

namespace JobChannel.HTTPS.Agent.ProcessTools.Installer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects
open ToolsElf (fullCode installCode installFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {t y s u b : CPU} {e : Entry} {fd result : Word}

private theorem leaveFull (h : Finished y s result) (live : Loaded s.external) :
    ∃ u, Path OffGate s u ∧ Binary.Site installCode u 0x220e ∧
      u.external = s.external ∧ stackPtr u = 0x103feff00 ∧ gpr u 0 = result ∧
      ∀ j ∈ ([3,5,12,13,14,15] : List Reg), gpr u j = gpr y j := by
  obtain ⟨a,p,ga⟩ := Full.at1115 h.site.tracked
  have start : Unwind fullCode s a 0x1119 0x103fefed8 (savedFull y) := by
    refine ⟨p,by rw [p.mem]; exact live,?_,by rw [p.mem]; exact h.stack⟩
    have sp : stackPtr a = stackPtr s + 8 := by
      change gpr a 4 = gpr s 4 + 8
      rw [ga]
      rfl
    rw [sp,h.sp]
    rfl
  unfold savedFull at start
  obtain ⟨b,q,vb,kb⟩ := start.pop 0x111a 3 1
    (pop_r64_effect_step_data 0x100001119 0x5b (by decide) (by decide))
    (pop_r64_effect_exact_data 0x100001119 0x5b (by decide)) rfl rfl rfl
  obtain ⟨c,g,vc,kc⟩ := q.pop 0x111c 14 2
    (pop_r64_rex_effect_step_data 0x10000111a 0x41 0x5e (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000111a 0x41 0x5e (by decide) (by decide)) rfl rfl rfl
  obtain ⟨d,o,vd,kd⟩ := g.pop 0x111e 15 2
    (pop_r64_rex_effect_step_data 0x10000111c 0x41 0x5f (by decide) (by decide) (by decide))
    (pop_r64_rex_effect_exact_data 0x10000111c 0x41 0x5f (by decide) (by decide)) rfl rfl rfl
  obtain ⟨z,r,vz,kz⟩ := o.pop 0x111f 5 1
    (pop_r64_effect_step_data 0x10000111e 0x5d (by decide) (by decide))
    (pop_r64_effect_exact_data 0x10000111e 0x5d (by decide)) rfl rfl rfl
  obtain ⟨w,pt,gw⟩ := Full.at111f r.cursor
  have last : Unwind fullCode s w 0x1122 0x103fefef8 [pcAt 0x220e] := by
    refine ⟨pt,by rw [pt.mem]; exact live,?_,?_⟩
    · exact (congrFun gw 4).trans r.sp
    · rw [pt.mem,← r.cursor.mem]
      exact r.saved
  obtain ⟨u,path,ready,ip,sp,mem,ku⟩ := last.back rfl rfl
  have img : Loaded u.external := by rw [mem]; exact live
  refine ⟨u,.early (.ofLocal path),⟨ready,ip,wide,img.code installFound⟩,mem,sp,?_,?_⟩
  · have ret : gpr u 0 = gpr z 8 := (ku 0 (by decide)).trans (congrFun gw 0)
    rw [ret,kz 8 (by decide),kd 8 (by decide),kc 8 (by decide),kb 8 (by decide),ga]
    exact h.value
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  have past (i : Reg) (ok : i ∉ ([0,4] : List Reg)) : gpr u i = gpr z i := by
    have ne : i ≠ 0 ∧ i ≠ 4 := by simpa using ok
    rw [ku i (by simpa using ne.2),gw,setReg,ite_eq_right ne.1]
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [past 3 (by decide),kz 3 (by decide),kd 3 (by decide),kc 3 (by decide),vb]
  · exact (past 5 (by decide)).trans vz
  · rw [past 12 (by decide),kz 12 (by decide),kd 12 (by decide),kc 12 (by decide),
      kb 12 (by decide),ga]
    exact h.saved12
  · rw [past 13 (by decide),kz 13 (by decide),kd 13 (by decide),kc 13 (by decide),
      kb 13 (by decide),ga]
    exact h.saved13
  · rw [past 14 (by decide),kz 14 (by decide),kd 14 (by decide),vc]
  · rw [past 15 (by decide),kz 15 (by decide),vd]

structure CloseTrap (t u : CPU) (e : Entry) (fd result : Word) : Prop extends FileFrame t u where
  site : Binary.Site installCode u 0x2219
  nr : gpr u 0 = 5
  desc : gpr u 7 = fd
  status : gpr u 2 = result
  name : gpr u 14 = pcAt e.addr
  mode : gpr u 3 = word e.mode
  zero : gpr u 15 = 0

theorem Finished.close (h : Finished y s result) (file : FullCall t y e fd)
    (mem : Loaded t.external) : ∃ u, Path OffGate s u ∧ CloseTrap t u e fd result := by
  obtain ⟨a,path,site,same,sp,status,kept⟩ := leaveFull h (h.diff.live (file.diff.live mem))
  obtain ⟨u,go,nr,desc,write,keep⟩ := ToolsElf.closeInstall_traced site
  have ram := go.mem.trans same
  have frame : FileFrame t u := by
    refine ⟨?_,?_,(keep 4 (by decide)).trans sp,
      (keep 5 (by decide)).trans ((kept 5 (by decide)).trans file.bp)⟩
    · rw [ram]
      exact file.diff.trans (h.diff.widen (by unfold FullArea Below StackBelow; intros; omega))
    · rw [ram]
      exact file.stack.keep h.diff (by
        change ∀ i, StackBelow 0x103feff00 i → i < 0x103feff00
        exact fun _ hi => hi.2)
  exact ⟨u,path.join (.late go.route),frame,go.toSite,nr,desc.trans ((kept 12 (by decide)).trans file.close),
    write.trans status,(keep 14 (by decide)).trans ((kept 14 (by decide)).trans file.path),
    (keep 3 (by decide)).trans ((kept 3 (by decide)).trans file.mode),
    (keep 15 (by decide)).trans ((kept 15 (by decide)).trans file.zero)⟩

end JobChannel.HTTPS.Agent.ProcessTools.Installer
