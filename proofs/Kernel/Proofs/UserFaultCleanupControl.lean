import Kernel.Proofs.UserFaultGuardControl
import Kernel.Proofs.UserFaultCleanupPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n : Nat}
  {a b c : PlatformState} {s i : Fin 16} {x : View} {Q : View → Prop} {u : Addr}

namespace ExitCursor

theorem control (cur : Trap.Cursor w e a Q n k b) (more : n ≠ 0) :
    RunControl b := by
  obtain ⟨h,_,_,_,_,_,_,proof,mt⟩ := cur
  refine ⟨fun _ => ?_,h.masked⟩
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ site hpc _ _ =>
    have eq : b.cpu.RIP = pc := mt.pc.trans hpc
    rw [eq]
    exact site.bytes.1

theorem normal :
    Resume.Normal e sig (fun j b c o => Trap.Checked w e sig j b c o ∧ RunControl b)
      (Resume.Eligible sig) (Trap.Cursor w e a Q) (fun n m => n = m+1) (fun n => n = 0) := by
  intro n j b cur more clear
  obtain ⟨m,c,obs,dec,edge,step,post,carry⟩ := Trap.normal (sig := sig) cur more clear
  exact ⟨m,c,obs,dec,edge,⟨step,control cur more⟩,post,carry⟩

theorem pauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (fun j b c o => Trap.Checked w e sig j b c o ∧ RunControl b)
      (Resume.Eligible sig) (Trap.Cursor w e a Q) (fun n => n = 0) := by
  intro n j b cur more go
  have before := control cur more
  obtain ⟨h,back,seg,keep,data,cache,y,proof,mt⟩ := cur
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg (before.text h.core.priv) go
  exact ⟨_,c,p.trip.detour ⟨.inl (.enter p),before⟩ ⟨.inl (.leave p),Journal.mid p⟩,
    ⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,
      cache.trans p.caches,y,proof,mt.trans p.matchesView⟩,p.consumes⟩

end ExitCursor

theorem followTrap (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Trap.Cert n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (fun j a c o => Trap.Checked w e sig j a c o ∧ RunControl a) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : Trap.Cursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := Trap.Cursor w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start ExitCursor.normal
    (ExitCursor.pauses (Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,y,out,my⟩

theorem followSelected (h : Trap.Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (proof : Trap.Cert n x Q) (mt : Trap.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (fun j a c o => Trap.Checked w e sig j a c o ∧ RunControl a) n k b
      (fun _ c => Trap.Selected w e s c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  apply (followTrap (k := k) (sig := sig) he h.ready h.memory.trap h.seg proof mt).history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,y,q,mc⟩
  have pt := mt.ordinary.mem.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.ordinary.mem p (Direct.Inputs.tables hp)).trans
      ((tables y q p hp).trans (pt p hp).symm)
  have steps := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    Trap.Checked.memory steps h.ready hc keep h.memory back,by rw [data.debugctl]; exact h.off⟩,
    keep,data,cache,y,q,mc⟩

def ControlledCleanup (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j b c o => CleanupStep w e sig j b c o ∧ RunControl b

theorem ControlledCleanup.trap {o : StepObs}
    (h : Trap.Checked w e sig k b c o ∧ RunControl b) : ControlledCleanup w e sig k b c o :=
  ⟨.trap h.1,h.2⟩

theorem clearControlled (he : EnvValid c6iMetalLayout e) (h : ExitMachine w e b)
    (pc : b.cpu.RIP = 0x200fed) (root : b.cpu.CR3 = c6iMetalLayout.kernelPml4) :
    Resume.PlanCost e sig (ControlledCleanup w e sig) 1 k b (fun _ c => Cleared w e b c) := by
  have cert := exit_clear (x := view b) pc
  have plan := followTrap (k := k) (sig := sig) he h.ready h.memory.trap h.seg (.ofSlot cert) (.refl _)
  apply (plan.history.map (Q := ControlledCleanup w e sig) fun _ _ _ _ _ hit => .trap hit).weaken
  rintro l c ⟨path,_,ready,back,seg,keep,data,cache,y,eq,mt⟩
  subst y
  have frame : Frame Direct.Inputs (memStore b.cpu.external 0x20d1f0 0xffffffff#32)
      c.cpu.external := mt.ordinary.mem
  have tables := (clear_tables b.cpu.external).trans
    (frame.mono fun _ hp => Direct.Inputs.tables hp)
  have checked := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1
  exact ⟨h.ordinary checked ready back seg keep data tables,mt.pc,keep.root.trans root,
    mt.regs,data,cache,frame⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
