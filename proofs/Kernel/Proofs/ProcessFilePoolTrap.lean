import Kernel.Proofs.ProcessFilePoolTrack
import Kernel.Proofs.RunGuardPhysicalReleasePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool.TrapProof
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC.Avoid (OtherSite OtherCert)
open RunGuardCold.ScanLog (TrapCursor TrapTick trapNormal atCursor otherSites)
open SlotModel (Ready DataKept)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {a b : PlatformState} {s : Fin 16} {A P : Addr → Prop} {x : View} {Q : View → Prop}

private def Tick (P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun k b c o => TrapTick P w e sig k b c o ∧ ReleaseStep b.cpu.external c.cpu.external

private def Cursor (A P : Addr → Prop) (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n k b => TrapCursor P w e a Q n k b ∧
    ∃ x, Tracked A OtherSite n x Q ∧ Matches x (view b)

private theorem normal (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Normal e sig (Tick P w e sig) (Resume.Eligible sig) (Cursor A P w e a Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k b ⟨tr,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard _ files cont =>
    obtain ⟨m,d,r,move,edge',hit,next,_⟩ := trapNormal stable tr more blocked
    have eqn : m = n := Nat.succ.inj move.symm
    subst m
    have raised := tr.1.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have atSite : b.cpu.RIP = pc := mt.pc.trans hpc
    obtain ⟨guard',eq⟩ := site.1.original.site.stable mt guard
    obtain ⟨c,o,edge,ret,_,_,res,carry⟩ :=
      SlotModel.Trap.ordinary (op := op) tr.1 tr.2.1 clear
        (atSite.symm ▸ SlotModel.Trap.Site.ofSlot site.1.original.site) guard'
    unfold Edge at edge edge'
    have same := edge.symm.trans edge'
    injection same with state obs
    subst d
    subst r
    rw [eq] at res
    have my := (mt.apply _).trans res.ordinary
    exact ⟨n,c,o,rfl,edge,⟨hit,(files _).matched mt my⟩,⟨next,_,cont _,my⟩,carry⟩

private theorem pauses (handler : SlotModel.Trap.Handler w e sig)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (Tick P w e sig) (Resume.Eligible sig) (Cursor A P w e a Q)
      (fun n => n = 0) := by
  rintro n k b ⟨⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩,y,tracked,my⟩ more go
  obtain ⟨ip,skip,rx⟩ := atCursor proof mt more
  have before : RunControl b := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := SlotModel.Trap.Interruption.enter p
  have leave := SlotModel.Trap.Interruption.leave p
  have fixed : ∀ q, Inputs q → Resume.StableByte w q := fun _ hq => Inputs.stable h.world hq
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      (leave.mxcsr.trans enter.mxcsr).trans mx,x,proof,mt.trans p.matchesView.ordinary⟩,
      y,tracked,my.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨⟨enter.guarded stable,before⟩,enter.mxcsr⟩,skip⟩,rx,.inl enter⟩,
      .inputs (enter.guarded fixed).2.2⟩
  · refine ⟨⟨⟨⟨⟨leave.guarded stable,SlotModel.FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,
      ?_,.inl leave⟩,.inputs (leave.guarded fixed).2.2⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem selected (inp : ∀ p, P p → Inputs p) (h : SlotModel.Trap.Selected w e s b)
    (he : EnvValid c6iMetalLayout e) (journal : OtherCert P n x Q)
    (tracked : Tracked A OtherSite n x Q) (mt : Matches x (view b))
    (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (fun l u v o => TrapTick P w e sig l u v o ∧
      ReleaseStep u.cpu.external v.cpu.external) n k b
      (fun _ c => SlotModel.Trap.Selected w e s c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Matches y (view c)) := by
  have init : Cursor A P w e b Q n k b :=
    ⟨⟨h.ready,h.memory.trap,h.seg,.refl _,.refl _,.refl _,rfl,x,otherSites journal,mt⟩,x,tracked,mt⟩
  have stable := fun p hp => Inputs.stable h.ready.world (inp p hp)
  have run : Resume.PlanCost e sig (Tick P w e sig) n k b
      (fun j c => Cursor A P w e b Q 0 j c) := by
    refine .segment (Inv := Cursor A P w e b Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) init (normal stable)
      (pauses (SlotModel.Trap.handler he) stable) id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl final
    exact final
  apply run.history.weaken
  rintro j c ⟨path,_,⟨hc,back,sc,keep,data,cache,mx,y,fin,mc⟩,_⟩
  have q : Q y := by cases fin with | done ok => exact ok
  have pt := mt.mem.mono (Q := BootPT.area) fun _ hp => Direct.Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.mem p (Direct.Inputs.tables hp)).trans ((tables y q p hp).trans (pt p hp).symm)
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit =>
    hit.1.control.1.1.1.1
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    SlotModel.Trap.Checked.memory steps h.ready hc keep h.memory back,
    by rw [data.debugctl]; exact h.off⟩,keep,data,cache,mx,y,q,mc⟩

end Kernel.Proofs.Direct.ProcessFilePool.TrapProof
