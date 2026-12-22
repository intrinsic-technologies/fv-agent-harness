import Kernel.Proofs.AssemblySliceCostRelease
import Kernel.Proofs.KeyAfterTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserMap.CheckedUnmap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
open SlotModel
open SlotModel.FaultDispatch (ControlledCleanup followTrap)
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState) :
    Check := fun k a c o => ReloadEvent w e sig k a c o ∧ CheckedTick w e sig model k a c o

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i k : Nat} {model b c : PlatformState} {o : StepObs} {x : View} {s : Fin 16} {bp ret : Addr}

theorem trap (h : Trap.Checked w e sig k b c o) (control : RunControl b) :
    Step w e sig model k b c o :=
  ⟨.trap h,(ControlledCleanup.trap ⟨h,control⟩).tick,KeyHandoff.trap_checked h⟩

theorem write (ha : Ready w e b) (pc : b.cpu.RIP = 0x2074ec)
    (arg : b.cpu.GPR[7] = c6iMetalLayout.slotPml4 s)
    (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s)
    (clear : ¬ Resume.Pending (raiseSignal (sig k) b))
    (edge : Edge e sig k b c o) (checked : ReloadChecked w e sig k b c o) :
    Step w e sig model k b c o := by
  let z := raiseSignal (sig k) b
  have hz : Ready w e z := ha.raise _
  have ipZ : z.cpu.RIP = 0x2074ec := (congrArg View.pc (view_raise (sig k) b)).trans pc
  have argZ : z.cpu.GPR[7] = c6iMetalLayout.slotPml4 s :=
    (congrArg (fun v : View => v.regs[7]) (view_raise (sig k) b)).trans arg
  have rootZ := (Kept.raise b (sig k)).root.trans root
  have issue := reload_issue hz clear ipZ argZ rootZ
  have event : ReloadEvent w e sig k b c o :=
    .write (reload_write ha pc arg root clear edge checked)
  have ctrl : RunControl b := ⟨fun _ => pc.symm ▸ Direct.Schedule.encoded_cr3.1,ha.masked⟩
  exact ⟨event,⟨checked.priv.1,ctrl,checked.run,checked.modelReplay,.inl checked.live.uart⟩,
    KeyHandoff.scheduled_uniform ha.world ha.dma ha.bar issue.uniform edge⟩

theorem once (he : EnvValid c6iMetalLayout e) (ready : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (mt : Trap.Matches x (view b)) (pc : x.pc = 0x2074ec)
    (arg : x.regs[7] = c6iMetalLayout.slotPml4 s) (root : b.cpu.CR3 = c6iMetalLayout.slotPml4 s) :
    Resume.PlanCost e sig (Step w e sig model) 1 i b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        SlotModel.Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ Trap.Matches {x with pc := 0x2074ef} (view c)) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ UserRun.TrapBacked a.cpu.external ∧ Trap.Segments a ∧
      SlotModel.Kept b a ∧ DataKept b a ∧ Trap.Caches b a ∧ Trap.Matches x (view a))
    ⟨ready,back,seg,.refl _,.refl _,.refl _,mt⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,ba,sa,kept,data,cache,ma⟩ blocked
    have hz := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,hz.free,hz.run.movss⟩
    obtain ⟨c,o,edge,checked,hc,bc,kc,dc,cs,ss,mc,carry⟩ :=
      trap_reload_step ha ba ma pc arg (kept.root.trans root) clear
    have caches : Trap.Caches a c :=
      ⟨fun h => cs.trans h,fun h => ss.trans h,fun _ h => ss.trans h⟩
    exact ⟨c,o,edge,write ha (ma.pc.trans pc) ((congrArg (·[7]) ma.regs).trans arg)
      (kept.root.trans root) clear edge checked,
      ⟨hc,bc,sa.transfer cs ss,kept.trans kc,data.trans dc,cache.trans caches,mc⟩,carry⟩
  · rintro k a _ _ ⟨ha,ba,sa,kept,data,cache,ma⟩ go
    have ip : a.cpu.RIP = 0x2074ec := ma.pc.trans pc
    have text : inText a.cpu.RIP := ip.symm ▸ Direct.Schedule.encoded_cr3.1
    obtain ⟨_,d,c,o,r,p⟩ := Trap.handler he ha sa text go
    exact ⟨_,c,p.trip.detour (trap (.inl (.enter p)) ⟨fun _ => text,ha.masked⟩)
      (trap (.inl (.leave p)) (FaultDispatch.Journal.mid p)),
      ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
        cache.trans p.caches,ma.trans p.matchesView⟩,p.consumes⟩

end Kernel.Proofs.Direct.UserMap.CheckedUnmap
