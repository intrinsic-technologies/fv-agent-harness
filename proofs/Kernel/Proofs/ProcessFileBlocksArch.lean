import Kernel.Proofs.ProcessFileBlocksForkRow
import Kernel.Proofs.ProcessSwitchSimple

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (debugProtection)
open RunGuardCold (AnswerReady)
open RunGuardCold.SysArch
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

theorem archRow {P : Ram → Prop} (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) : CallRow P (fun nr => nr = 21) := by
  intro w e sig b j i n ip l entry call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 21 := BitVec.eq_of_toNat_eq num
  by_cases bad : SlotModel.SysArch.Bad (traceWith e sig b) j
  · exact framedResult frame answer entry call cov next old
      (m := SlotModel.SysArch.rejectedCost (traceWith e sig b) j) (r := SlotModel.SysArch.einval)
      (by unfold SlotModel.SysArch.rejectedCost; omega)
      fun src => SlotModel.SysArch.Framed.rejectedAnswer src.origin nr bad
  have ent := ProcessSwitch.handlerEntry entry
  obtain ⟨cost,pos,plan⟩ := acceptedPhys call nr (Classical.not_not.mp bad)
  have phys := archPhysPlan ent (debugProtection entry.here.boot) plan.history
  obtain ⟨t,f,jt,tl,_,_,path0,len,ans⟩ :=
    ProcessSwitch.byUser phys (fun s => s.priv) rfl entry.here.covered next.order next.user
  have path : Span e sig (ArchStep w e sig) (j+1) (traceWith e sig b (j+1)) t f :=
    path0.map fun _ _ _ _ _ s => ArchPhys.arch s
  have p := ent.here
  have src := ent.src
  have hb := p.boot
  have chk := (ent.log.user src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨roles,channels⟩ := archRegistry call path ch
  have fixA := (ProcessDescriptors.Fixed.call src.user.system.fixed
    ⟨j,Nat.le_refl _,call.call.entered.1⟩ call).files_span
    ⟨j,Nat.le_succ _,call.call.entered.1⟩ rfl call.covered path fun s => s.files
  obtain ⟨files,bal,ends,_⟩ := archFiles call src.user path
  have svc := archInterval call hb src.user chk src.registered path
  obtain ⟨_,_,_,_,_,_,_,sched,my,words⟩ := ans.parts
  have sel := ans.selected
  have ready : AnswerReady w e sig b (UserResources w) i 0 t f :=
    ⟨⟨j+1,_,cost,p,pos,path.map fun _ _ _ _ edge s => ArchStep.checked s edge b,len⟩,
      ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,
      ⟨my.pc.trans sched.pc,by rw [my.regs]; exact sched.sp,by rw [my.regs]; exact sched.tf,
        (my.mem.load (by direct_bounds)).trans sched.ret⟩,
      ⟨_,words.transfer my.mem⟩,ans.currentWord src.user,ans.runWord src.user,sel,ans.data,
      ans.conditions,
      ⟨roles,⟨owner,channels⟩,files,bal,ends,archTables call src.user path,sel.memory,
        svc.finish (ans.counters call),fixA⟩,
      svc.registration,ans.peers src,ans.resources hb src call path⟩
  apply answer entry ready cov next (by omega) tl
  refine frame (ans.outer.mono ?_) old
  intro q hp
  have tab : FsRun.TableBytes q := .inl hp
  have away := tab.away i
  exact outer_rec tab.records.1 tab.records.2 (tab.call i) (by omega)

end Kernel.Proofs.Direct.ProcessFiles.Regular
