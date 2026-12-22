import Kernel.Proofs.UserMapRunReloadEvent
import Kernel.Proofs.UserMapRunTrapIssue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {x : View} {o : StepObs} {s : Fin 16} {ret : Addr}

theorem kernel_ist {j : Nat} (path : Span e sig (SlotModel.KernelChecked w e sig) i b j c)
    (hw : valid w) : Frame SlotModel.Trap.Ist b.cpu.external c.cpu.external := by
  refine path.fold (fun _ a => Frame SlotModel.Trap.Ist b.cpu.external a.cpu.external)
    (Frame.refl _) ?_
  intro k a z _ prev _ h
  have stable (p : Addr) (hp : SlotModel.Trap.Ist p) : Resume.StableByte w p :=
    SlotModel.Trap.Inputs.stable hw (.inr hp)
  apply prev.trans
  rcases h with pause | ⟨_,ret⟩
  · exact pause.stable.mono stable
  obtain ⟨_,issue,svc⟩ := ret.bus
  have cpu := issue.frame
  rw [(raised_fields (sig k) a).2.2.2.2.1] at cpu
  refine (cpu.mono ?_).trans (svc.frame.mono fun p hp => (stable p hp).2)
  intro p hp hit
  have := hit.bounds
  unfold SlotModel.Trap.Ist at hp
  omega

theorem reload_event_once (handler : SlotModel.KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : SlotModel.KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (ReloadEvent w e sig) 1 i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Frame SlotModel.Trap.Ist b.cpu.external c.cpu.external ∧
        Matches {x with pc := 0x2074ef} (view c)) := by
  have ip : b.cpu.RIP = 0x2074ec := mt.pc.trans pc
  refine SlotModel.afterPausesKernel handler ready state (ip.symm ▸ Schedule.encoded_cr3.1)
    (fun _ _ _ _ _ intr => .ofKernel (.inl intr)) ?_
  intro k a _ _ ha sa kept data ma frame clear
  let z := raiseSignal (sig k) a
  have hz : SlotModel.Ready w e z := ha.raise _
  have matchZ : Matches x (view z) := by
    unfold z
    rw [view_raise]
    exact mt.trans ma
  have ipZ : z.cpu.RIP = 0x2074ec := matchZ.pc.trans pc
  have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s := (congrArg (·[7]) matchZ.regs).trans arg
  have rootZ := (SlotModel.Kept.raise a (sig k)).root.trans (kept.root.trans root)
  have issue := reload_issue hz clear ipZ argZ rootZ
  have replay : BootPair.ModelReplay w e sig k a :=
    BootPair.ModelReplay.switchRoot (i := some s) hz.world
      ⟨hz.cpuInput clear,ipZ,hz.vmx,argZ,reload_installed hz rootZ⟩
  obtain ⟨c,o,edge,tracked,_,res,carry,svc⟩ :=
    SlotModel.retire (sig := sig) (i := k) ha.toBoundary issue hz.core.rpl hz.core.priv
  have hc := issue.ready hz svc
  have eq := issue.fixed svc
  have keep := (SlotModel.Kept.raise a (sig k)).trans
    (SlotModel.Kept.ofFixed eq (issue.tables hz.world svc))
  have dc := (SlotModel.DataKept.raise a (sig k)).trans (SlotModel.DataKept.fixed eq)
  have check : ReloadChecked w e sig k a c o :=
    ⟨tracked,⟨ha.core.priv,hc.core.priv⟩,keep.root,.realizes issue.uniform.1 issue.raw,replay⟩
  have matchA := mt.trans ma
  have wr := reload_write ha (matchA.pc.trans pc) ((congrArg (·[7]) matchA.regs).trans arg)
    (kept.root.trans root) clear edge check
  refine ⟨c,o,edge,.write wr,⟨hc,(sa.raise _).fixed eq,kept.trans keep,
    data.trans dc,(frame.trans wr.frame).mono
      (fun _ hp => SlotModel.Trap.Inputs.stable ha.world (.inr hp)),res.pc,res.regs.trans matchZ.regs,res.flags.trans matchZ.flags,?_⟩,carry⟩
  exact (mt.mem.trans ma.mem).trans res.mem

theorem reload_event_ist (handler : SlotModel.KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : SlotModel.KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ReloadEvent w e sig) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ Frame SlotModel.Trap.Ist b.cpu.external c.cpu.external ∧
        ∃ y, Schedule.Back x ret y ∧ Matches y (view c)) := by
  refine (reload_event_once (i := i) handler ready state mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,sa,ka,da,ia,ma⟩
  have last := Schedule.ret_block (x := {x with pc := 0x2074ef}) Schedule.ip2074ef rfl sp rd low
  have run := SlotModel.followKernel (i := k) handler ha sa last ma
  refine (run.history.map (Q := ReloadEvent w e sig) (fun _ _ _ _ _ p => .ofKernel p)).weaken ?_
  rintro _ c ⟨path,_,hc,sc,kc,dc,y,post,mc⟩
  exact ⟨hc,sc,ka.trans kc,da.trans dc,ia.trans (kernel_ist path ha.world),y,⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

open SlotModel

theorem trap_reload_event_once (handler : Trap.Handler w e sig) (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Trap.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (ReloadEvent w e sig) 1 i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        Trap.Matches {x with pc := 0x2074ef} (view c)) := by
  have ip : b.cpu.RIP = 0x2074ec := mt.pc.trans pc
  refine Trap.afterPausesWith handler ready back seg (ip.symm ▸ Schedule.encoded_cr3.1)
    (fun _ _ _ _ _ intr => .ofTrap (.inl intr)) ?_
  intro k a _ _ ha ba sa kept data cache ma _ clear
  obtain ⟨c,o,edge,checked,hc,bc,kc,dc,cs,ss,mc,carry⟩ :=
    trap_reload_step ha ba (mt.trans ma) pc arg (kept.root.trans root) clear
  have caches : Trap.Caches a c :=
    ⟨fun h => cs.trans h,fun h => ss.trans h,fun _ h => ss.trans h⟩
  have matchA := mt.trans ma
  have wr := reload_write ha (matchA.pc.trans pc) ((congrArg (·[7]) matchA.regs).trans arg)
    (kept.root.trans root) clear edge checked
  exact ⟨c,o,edge,.write wr,⟨hc,bc,sa.transfer cs ss,kept.trans kc,
    data.trans dc,cache.trans caches,mc⟩,carry⟩

theorem trap_reload_event (handler : Trap.Handler w e sig) (ready : SlotModel.Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Trap.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Direct.Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ReloadEvent w e sig) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Schedule.Back x ret y ∧ Trap.Matches y (view c)) := by
  refine (trap_reload_event_once (i := i) handler ready back seg mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,ba,sa,ka,da,ca,ma⟩
  have last := Schedule.ret_block (x := {x with pc := 0x2074ef}) Schedule.ip2074ef rfl sp rd low
  have run := Trap.followWith (i := k) handler ha ba sa (.ofSlot last) ma
  refine (run.map (Q := ReloadEvent w e sig) (fun _ _ _ _ _ p => .ofTrap p)).weaken ?_
  rintro _ c ⟨hc,bc,sc,kc,dc,cc,y,post,mc⟩
  exact ⟨hc,bc,sc,ka.trans kc,da.trans dc,ca.trans cc,y,
    ⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

end Kernel.Proofs.Direct.UserMap
