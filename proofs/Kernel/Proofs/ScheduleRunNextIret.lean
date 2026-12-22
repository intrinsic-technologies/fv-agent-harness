import Kernel.Proofs.ScheduleRunRecorded
import Kernel.Proofs.ScheduleRunNextReturn
import Kernel.Proofs.UserRunPath

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule.UserReturn
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b c : PlatformState} {x : View} {i : Fin 16} {ip sp f : Addr} {m : Ram} {o : StepObs}

def IretCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => SlotModel.KernelInterruption w e sig k b c o ∨
    Control w e sig k b c o ∧ MacLog.Replays e (raiseSignal (sig k) b) ∧
    c.cpu.CPL = 3 ∧ ∃ ip sp fl, AtIret w e (raiseSignal (sig k) b) ip sp fl

theorem IretCheck.checked (h : IretCheck w e sig k b c o) :
    CheckedReturn w e sig k b c o :=
  h.elim (fun p => .inl (.inl p)) fun r => .inr ⟨r.1,r.2.1,r.2.2.1⟩

structure UserEntry (w : InitialWorld) (i : Fin 16) (x : View) (ip sp : Addr)
    (b c : PlatformState) : Prop where
  entered : Entered i x ip sp c
  data : DataExit b c
  ready : UserRun.Ready i c
  support : UserRun.Support w c
  clear : ¬ Resume.Pending c
  stable : Frame (Resume.StableByte w) b.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem UserEntry.atUser (h : UserEntry w i x ip sp b c)
    (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) : UserRun.AtUser w sig k i c :=
  ⟨h.ready,h.entered.conditions h.data h.support h.clear mx gdt⟩

theorem enter_selected_logged (env : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e i b) (ordinary : UserAccess.OrdinaryData b.cpu)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip sp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (Registry.PC.protect (Recorded e sig (IretCheck w e sig))) 1 k b
      (fun _ c => UserEntry w i x ip sp b c) := by
  have pc : b.cpu.RIP = 0x2071c6 := mt.pc.trans p.pc
  refine start_issue_at (P := Recorded e sig (IretCheck w e sig))
    (fun p ctl => ⟨.inl p,.pause p ctl⟩) env sel.ready sel.kernel
    (pc.symm ▸ encoded.1) ?_ ?_
  · unfold Registry.PC.skip
    rw [pc]
    decide
  intro j a ha sa keep data ma mx fr clear
  have memory := SlotModel.memoryStable sel.ready.world sel.memory fr ha.backed
  have off : a.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0 := by rw [data.debugctl,sel.off]
  have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
    ma.mem.mono fun _ hp => Inputs.tables hp
  have operands := AtIret.of_popped env ha sa clear p (mt.trans ma) stack low
  obtain ⟨c,o,edge,ctl,user,out,log,carry⟩ := handoff env ha sa clear (keep.root.trans sel.root)
    (sel.system.transfer keep.regs) (ha.image sel.image pt) memory off p (mt.trans ma) stack low
  have desc : Frame Descriptors.Area b.cpu.external a.cpu.external :=
    fr.mono fun _ hp => (Registry.slot_fixed sel.ready.world (.inl (.inr hp))).1
  have d := out.before data desc mx
  have loc : a.cpu.RIP = 0x2071c6 := ma.pc.trans pc
  exact ⟨c,o,edge,⟨.inr ⟨ctl,log,user.source.slot.user.cpl,_,_,_,operands⟩,
    .write ctl (loc.symm ▸ encoded.1) out.mxcsr⟩,
    ⟨user,d,user.ready d sel.kernel.data ordinary,ctl.support,fun h => clear (carry h),
      fr.trans (ctl.frame.mono fun _ hp => hp.2)⟩,carry⟩

theorem enter_selected (env : EnvValid c6iMetalLayout e)
    (sel : SlotModel.Selected w e i b) (ordinary : UserAccess.OrdinaryData b.cpu)
    (p : SlotModel.Schedule.Popped m x) (mt : Matches x (view b))
    (stack : UserStack x.ram ip sp (SysTransition.sanitize f)) (low : ip.toNat < 2^47) :
    Resume.PlanCost e sig (IretCheck w e sig) 1 k b (fun _ c => UserEntry w i x ip sp b c) :=
  (enter_selected_logged env sel ordinary p mt stack low).map fun _ _ _ _ _ step => step.1.1

end Kernel.Proofs.Direct.Schedule.UserReturn
