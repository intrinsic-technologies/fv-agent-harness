import Kernel.Proofs.ScheduleRunReload
import Kernel.Proofs.ScheduleRunPrctl
import Kernel.Proofs.SlotModelKernelPlan
import Kernel.Proofs.ScheduleRunLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure ReloadChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  live : Live.Tracked w e sig i b c o
  priv : b.cpu.CPL = 0 ∧ c.cpu.CPL = 0
  root : c.cpu.CR3 = b.cpu.CR3
  replays : MacLog.Replays e (raiseSignal (sig i) b)
  modelReplay : BootPair.ModelReplay w e sig i b

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b c : PlatformState} {x : View} {o : StepObs} {s : Fin 16} {ret : Addr}

theorem ReloadChecked.ofKernel (h : SlotModel.KernelChecked w e sig i b c o) :
    ReloadChecked w e sig i b c o := ⟨h.live,h.priv,h.root,h.replays,h.modelReplay⟩

theorem ReloadChecked.run (h : ReloadChecked w e sig i b c o) : RunEdge w e sig i b c o :=
  RunEdge.live h.live

theorem reload_installed (ready : SlotModel.Ready w e b) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Schedule.Installed b.cpu.external (some s) := by
  have selected := Schedule.active_slot s
  rw [← root] at selected
  have path : Schedule.Rooted b.cpu.external b.cpu.CR3 := ready.core.mapping
  rcases path.path with ker | ⟨j,hj,branch⟩
  · rw [ker] at selected
    have impossible : none = some s := (Schedule.active_root none).symm.trans selected
    cases impossible
  · rw [hj,Schedule.active_slot] at selected
    exact Option.some.inj selected ▸ branch

def reloadEffect (x : View) : Effect := ⟨0x2074ef,x.regs,x.flags,.none⟩

theorem reload_issue (ready : SlotModel.Ready w e b) (clear : ¬ Resume.Pending b)
    (pc : b.cpu.RIP = 0x2074ec) (arg : b.cpu.GPR[7] = c6iMetalLayout.slotPml4 s)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    SlotModel.Issued e b (Schedule.switched e b (some s)) (reloadEffect (view b)) := by
  letI : Bindings := bindAt e b
  have cpu := ready.cpuInput clear
  exact ⟨Schedule.switch_uniform cpu pc ready.vmx arg (reload_installed ready root),
    trivial,(Schedule.reload_step cpu pc ready.vmx (some s) arg root).2.1⟩

theorem reload_once (handler : SlotModel.KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : SlotModel.KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (ReloadChecked w e sig) 1 i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧
        SlotModel.Kept b c ∧ SlotModel.DataKept b c ∧ Matches {x with pc := 0x2074ef} (view c)) := by
  have ip : b.cpu.RIP = 0x2074ec := mt.pc.trans pc
  refine SlotModel.afterPausesKernel handler ready state (ip.symm ▸ Schedule.encoded_cr3.1)
    (fun _ _ _ _ _ intr => .ofKernel (.inl intr)) ?_
  intro k a _ _ ha sa kept data ma _ clear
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
  refine ⟨c,o,edge,⟨tracked,⟨ha.core.priv,hc.core.priv⟩,keep.root,
    .realizes issue.uniform.1 issue.raw,replay⟩,⟨hc,(sa.raise _).fixed eq,kept.trans keep,
    data.trans dc,res.pc,res.regs.trans matchZ.regs,res.flags.trans matchZ.flags,?_⟩,carry⟩
  exact (mt.mem.trans ma.mem).trans res.mem

theorem reload (handler : SlotModel.KernelHandler w e sig) (ready : SlotModel.Ready w e b)
    (state : SlotModel.KernelState b) (mt : Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (sp : Inside Inputs x.regs[4] 8) (rd : memLoad x.ram x.regs[4] 64 = ret)
    (low : ret.toNat < 2^30) :
    Resume.PlanCost e sig (ReloadChecked w e sig) 2 i b
      (fun _ c => SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ ∃ y, Schedule.Back x ret y ∧ Matches y (view c)) := by
  refine (reload_once (i := i) handler ready state mt pc arg root).bind (m := 1) ?_
  rintro k a ⟨ha,sa,ka,da,ma⟩
  have last := Schedule.ret_block (x := {x with pc := 0x2074ef}) Schedule.ip2074ef rfl sp rd low
  have run := SlotModel.followKernel (i := k) handler ha sa last ma
  refine (run.map (Q := ReloadChecked w e sig) (fun _ _ _ _ _ p => .ofKernel p)).weaken ?_
  rintro _ c ⟨hc,sc,kc,dc,y,post,mc⟩
  exact ⟨hc,sc,ka.trans kc,da.trans dc,y,⟨post.pc,post.sp,post.keep,post.ram⟩,mc⟩

end Kernel.Proofs.Direct.UserMap
