import Kernel.Proofs.PrepCleanupFollowRich
import Kernel.Proofs.FsSyscallAvoidFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch.AvoidTrap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open PrepCleanup (trapIssueFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

abbrev Step (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  Registry.PC.protect fun k a c o =>
    (Trap.Checked w e sig k a c o ∧ RunControl a) ∧ Frame P a.cpu.external c.cpu.external ∧
      RunMac.BeforeStore e (raiseSignal (sig k) a)

def Cursor (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧ Kept b c ∧
    DataKept b c ∧ Trap.Caches b c ∧
    ∃ x, Registry.PC.Avoid.Cert P n x Q ∧ Trap.Matches x (view c)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b c d : PlatformState} {o r : StepObs} {x : View} {Q : View → Prop} {P : Addr → Prop}

theorem pauseFrame (inp : ∀ p, P p → Inputs p) (p : Trap.Interruption w e sig k a c o) :
    Frame P a.cpu.external c.cpu.external := by
  have hw : valid w := by
    cases p with
    | enter hit => exact hit.before.world
    | leave hit => exact hit.before.world
  exact p.stable.mono fun _ hp => Inputs.stable hw (inp _ hp)

theorem normal (inp : ∀ p, P p → Inputs p) :
    Resume.Normal e sig (Step P w e sig) (Resume.Eligible sig) (Cursor P w e b Q)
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
    have frame : Frame P a.cpu.external c.cpu.external :=
      trapIssueFrame (P := P) issue ret.before.world svc
        (fun _ hp => inp _ hp) fun p v hit hp => (safe _).2 p v hit hp
    have before : RunMac.BeforeStore e (raiseSignal (sig k) a) :=
      issue.beforeStore (safe _).1
    have control : RunControl a := ⟨fun _ => atSite.symm ▸ trapSite.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,edge,⟨⟨⟨.inr ⟨op,ret⟩,control⟩,frame,before⟩,
        fun same => site.skip (atSite.symm.trans same)⟩,
      ⟨post,bc,ret.segments seg,kept.trans ret.kept,
        data.trans ret.data,cache.trans ret.caches,_,cont _,(mt.apply _).trans res⟩,carry⟩

theorem pauses (inp : ∀ p, P p → Inputs p) (handler : Trap.Handler w e sig) :
    Resume.Pauses e sig (Step P w e sig) (Resume.Eligible sig) (Cursor P w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,ba,seg,kept,data,cache,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ Registry.PC.skip a := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      refine ⟨?_,fun eq => site.skip (atSite.symm.trans eq)⟩
      rw [atSite]
      exact site.original.site.bytes.1
  obtain ⟨ip,no⟩ := both
  have before : RunControl a := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  exact ⟨_,c,Registry.PC.detour p.trip no
      ⟨⟨.inl (.enter p),before⟩,pauseFrame inp (.enter p),(Trap.Interruption.enter p).beforeStore⟩
      ⟨⟨.inl (.leave p),Journal.mid p⟩,pauseFrame inp (.leave p),
        (Trap.Interruption.leave p).beforeStore⟩,
    ⟨p.ready,p.backing ba,p.segments,kept.trans p.kept,data.trans p.data,
      cache.trans p.caches,x,proof,mt.trans p.matchesView⟩,p.consumes⟩

theorem follow (inp : ∀ p, P p → Inputs p) (he : EnvValid c6iMetalLayout e) (h : Ready w e b)
    (back : UserRun.TrapBacked b.cpu.external) (seg : Trap.Segments b)
    (proof : Registry.PC.Avoid.Cert P n x Q) (mt : Trap.Matches x (view b)) :
    Resume.PlanCost e sig (Step P w e sig) n k b
      (fun _ c => Ready w e c ∧ UserRun.TrapBacked c.cpu.external ∧ Trap.Segments c ∧
        Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧ ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  have start : Cursor P w e b Q n k b := ⟨h,back,seg,.refl _,.refl _,.refl _,x,proof,mt⟩
  refine .segment (G := Resume.Eligible sig) (Inv := Cursor P w e b Q)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal inp)
    (pauses inp (Trap.handler he)) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨hc,bc,sc,keep,data,cache,y,fin,my⟩
  cases fin with
  | done out => exact ⟨hc,bc,sc,keep,data,cache,y,out,my⟩

theorem selected {s : Fin 16} (inp : ∀ p, P p → Inputs p) (h : Trap.Selected w e s b)
    (he : EnvValid c6iMetalLayout e)
    (proof : Registry.PC.Avoid.Cert P n x Q) (mt : Trap.Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (Step P w e sig) n k b
      (fun _ c => Trap.Selected w e s c ∧ Kept b c ∧ DataKept b c ∧ Trap.Caches b c ∧
        ∃ y, Q y ∧ Trap.Matches y (view c)) := by
  apply (follow (k := k) (sig := sig) inp he h.ready h.memory.trap h.seg proof mt).history.weaken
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

end Kernel.Proofs.Direct.SlotModel.FaultDispatch.AvoidTrap
