import Kernel.Proofs.PrepCleanupFollow
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.UserFaultGuardControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Registry.PC.Journal (kept kept_input)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev RichStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o =>
    (Trap.Checked w e sig k a c o ∧ RunControl a) ∧ Frame kept a.cpu.external c.cpu.external ∧
      RunMac.BeforeStore e (raiseSignal (sig k) a)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c d : PlatformState} {o r : StepObs} {x : View} {Q : View → Prop} {z : Bool}

theorem pauseKept (p : Trap.Interruption w e sig k a c o) :
    Frame kept a.cpu.external c.cpu.external := by
  have hw : valid w := by
    cases p with
    | enter hit => exact hit.before.world
    | leave hit => exact hit.before.world
  exact p.stable.mono fun _ hp => Inputs.stable hw (kept_input hp)

theorem richNormal :
    Resume.Normal e sig (RichStep w e sig) (Resume.Eligible sig) (TrapCursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
    have trapSite : Trap.Site pc op := .ofSlot site.original.site
    obtain ⟨guard',eq⟩ := trapSite.stable mt guard
    obtain ⟨c,o,edge,ret,post,bc,res,carry⟩ :=
      Trap.ordinary (op := op) h ba clear (atSite.symm ▸ trapSite) guard'
    rw [eq] at res
    obtain ⟨t,issue,svc⟩ := ret.bus
    rw [eq] at issue
    have files : Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external :=
      trapIssueFrame (P := Registry.PC.Journal.kept) issue ret.before.world svc
        (fun _ hp => kept_input hp) fun p v hit hp => (safe _).2 p v hit hp
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      issue.beforeStore (safe _).1
    have control : RunControl a := ⟨fun _ => atSite.symm ▸ trapSite.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨.inr ⟨op,ret⟩,control⟩,files,before⟩,
        fun same => site.skip (atSite.symm.trans same)⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,
        data.trans ret.data,cache.trans ret.caches,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem richPauses (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (RichStep w e sig) (Resume.Eligible sig) (TrapCursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have no : Registry.PC.skip a := fun eq =>
    (Registry.PC.Journal.Cert.mx proof).next more (mt.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      rw [atSite]
      exact site.original.site.bytes.1
  have before : RunControl a := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  exact ⟨_,c,Registry.PC.detour p.trip no
      ⟨⟨.inl (.enter p),before⟩,pauseKept (.enter p),(Trap.Interruption.enter p).beforeStore⟩
      ⟨⟨.inl (.leave p),Journal.mid p⟩,pauseKept (.leave p),(Trap.Interruption.leave p).beforeStore⟩,
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem followRich (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Registry.PC.Journal.Cert n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (RichStep w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : TrapCursor w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := TrapCursor w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start richNormal
    (richPauses (Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,y,out,my⟩

theorem richSelected {s : Fin 16} (h : Trap.Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (proof : Registry.PC.Journal.Cert n x Q) (mt : Trap.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (RichStep w e sig) n k b
      (fun _ c => Trap.Selected w e s c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  apply (followRich (k := k) (sig := sig) he h.ready h.memory.trap h.seg proof mt).history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,y,q,mc⟩
  have pt := mt.ordinary.mem.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.ordinary.mem p (Direct.Inputs.tables hp)).trans
      ((tables y q p hp).trans (pt p hp).symm)
  have steps := path.map (Q := Trap.Checked w e sig) fun _ _ _ _ _ hit => hit.1.1.1
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    Trap.Checked.memory steps h.ready hc keep h.memory back,by rw [data.debugctl]; exact h.off⟩,
    keep,data,cache,y,q,mc⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.PrepCleanup
