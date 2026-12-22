import Kernel.Proofs.ProcessOutExecRelease
import Kernel.Proofs.ProcessOutReleaseCleanup
import Kernel.Proofs.AssemblyTracePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (Widen)
open SlotModel.FsRecovery.Close (ReleaseP UsedAt Retains)
open SlotModel.ProcessRun (releasedRam AtCleanup)
open RunGuardCold.ScanLog (TrapTick LiveTrapTick)
open Kernel.Spec.Guarantees.Definitions
open Release (Stable Protect)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {m : Ram} {P : Addr → Prop} {k n : Nat} {a b : PlatformState} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem pairNormal {L R : Resume.Assertion Nat} {A B C : Check}
    (left : Resume.Normal e sig A (Resume.Eligible sig) L (fun n m => n = m+1) (fun n => n = 0))
    (right : Resume.Normal e sig B (Resume.Eligible sig) R (fun n m => n = m+1) (fun n => n = 0))
    (pair : ∀ {j x y obs}, A j x y obs → B j x y obs → C j x y obs) :
    Resume.Normal e sig C (Resume.Eligible sig) (fun n j x => L n j x ∧ R n j x)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n j x ⟨l,r⟩ more blocked
  obtain ⟨u,c,o,move,edge,hit,next,carry⟩ := left l more blocked
  obtain ⟨v,d,z,move',edge',hit',next',_⟩ := right r more blocked
  have same : v = u := by omega
  subst v
  unfold Edge at edge edge'
  have eq := edge.symm.trans edge'
  injection eq with state obs
  subst d
  subst z
  exact ⟨u,c,o,move,edge,pair hit hit',⟨next,next'⟩,carry⟩

section
open RunGuardCold.ScanLog
variable {A : Addr → Prop} {x : View} {Q : View → Prop} {s : Fin 16}

private def trapPair (P A : Addr → Prop) (w : InitialWorld) (e : PlatformEnv)
    (a : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n j b => TrapCursor P w e a Q n j b ∧
    ReleaseCursor (fun pc => pc ≠ FsRun.lm.rxCopyEntryPc) A w e a Q n j b

private theorem trapPairPauses (handler : SlotModel.Trap.Handler w e sig)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.Pauses e sig (LiveTrapTick P w e sig) (Resume.Eligible sig)
      (trapPair P A w e a Q) (fun n => n = 0) := by
  rintro n k b ⟨⟨h,back,seg,keep,data,cache,mx,x,proof,mt⟩,_,_,_,_,_,_,_,y,code,my⟩ more go
  obtain ⟨ip,skip,rx⟩ := atCursor proof mt more
  have before : RunControl b := ⟨fun _ => ip,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h seg ip go
  have enter := SlotModel.Trap.Interruption.enter p
  have leave := SlotModel.Trap.Interruption.leave p
  have rows (q : Addr) (row : BootRows q) : Resume.StableByte w q :=
    Inputs.stable h.world (ProcessRings.Release.rowInput q row)
  have mx' := (leave.mxcsr.trans enter.mxcsr).trans mx
  refine ⟨_,c,p.trip.detour ?_ ?_,
    ⟨⟨p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      mx',x,proof,mt.trans p.matchesView.ordinary⟩,
      p.ready,p.backing back,p.segments,keep.trans p.kept,data.trans p.data,cache.trans p.caches,
      mx',y,code,my.trans p.matchesView.ordinary⟩,p.consumes⟩
  · exact ⟨⟨⟨⟨⟨enter.guarded stable,before⟩,enter.mxcsr⟩,skip⟩,rx,.inl enter⟩,
      trapPauseRows enter,fun v _ => enter.stable.mono fun q row => rows q ⟨v,row⟩⟩
  · refine ⟨⟨⟨⟨⟨leave.guarded stable,SlotModel.FaultDispatch.Journal.mid p⟩,leave.mxcsr⟩,?_⟩,
      ?_,.inl leave⟩,trapPauseRows leave,fun v _ => leave.stable.mono fun q row => rows q ⟨v,row⟩⟩
    · unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    · rw [p.trip.delivery.rip]
      decide

theorem selectedPair (inp : ∀ p, P p → Inputs p) (base : ∀ p, A p → Inputs p)
    (h : SlotModel.Trap.Selected w e s b) (he : EnvValid c6iMetalLayout e)
    (proof : Avoid.OtherCert P n x Q) (rows : ProcessRings.Release.OtherCode A n x Q)
    (mt : Matches x (view b)) (tables : ∀ y, Q y → Frame BootPT.area x.ram y.ram) :
    Resume.PlanCost e sig (LiveTrapTick P w e sig) n k b
      (fun _ c => SlotModel.Trap.Selected w e s c ∧ SlotModel.Kept b c ∧
        SlotModel.DataKept b c ∧ SlotModel.Trap.Caches b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
        ∃ y, Q y ∧ Matches y (view c)) := by
  have init : trapPair P A w e b Q n k b :=
    ⟨⟨h.ready,h.memory.trap,h.seg,.refl _,.refl _,.refl _,rfl,x,otherSites proof,mt⟩,
      h.ready,h.memory.trap,h.seg,.refl _,.refl _,.refl _,rfl,x,rows,mt⟩
  have stable := fun p hp => Inputs.stable h.ready.world (inp p hp)
  have run : Resume.PlanCost e sig (LiveTrapTick P w e sig) n k b
      (fun j c => TrapCursor P w e b Q 0 j c) := by
    refine .segment (Inv := trapPair P A w e b Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) init ?_
      (trapPairPauses (SlotModel.Trap.handler he) stable) id (fun step => step) (fun done => done) ?_
    · exact pairNormal (C := LiveTrapTick P w e sig) (L := TrapCursor P w e b Q)
        (R := ReleaseCursor (fun pc => pc ≠ FsRun.lm.rxCopyEntryPc) A w e b Q)
        (trapNormal stable)
        (releaseNormal (A := fun pc => pc ≠ FsRun.lm.rxCopyEntryPc)
          (fun p hp => Inputs.stable h.ready.world (base p hp)) (fun _ ok => ok))
        fun tick live => ⟨tick,live.1.rows,live.1.usedRows⟩
    · rintro _ _ _ rfl final
      exact final.1
  apply run.history.weaken
  rintro j c ⟨path,_,hc,back,sc,keep,data,cache,mx,y,fin,mc⟩
  have q : Q y := by cases fin with | done ok => exact ok
  have pt := mt.mem.mono (Q := BootPT.area) fun _ hp => Inputs.tables hp
  have frames : Frame BootPT.area b.cpu.external c.cpu.external := by
    intro p hp
    exact (mc.mem p (Inputs.tables hp)).trans ((tables y q p hp).trans (pt p hp).symm)
  have steps := path.map (Q := SlotModel.Trap.Checked w e sig) fun _ _ _ _ _ hit =>
    hit.control.1.1.1.1
  exact ⟨⟨hc,sc,h.system.transfer keep.regs,hc.image h.image frames,keep.root.trans h.root,
    SlotModel.Trap.Checked.memory steps h.ready hc keep h.memory back,
    by rw [data.debugctl]; exact h.off⟩,keep,data,cache,mx,y,q,mc⟩

end

omit [Kernel.Proofs.NetworkConfig] in
private theorem protectInput (inp : ∀ q, P q → Inputs q) (p : Addr) (hp : Protect P m p) :
    Inputs p :=
  hp.elim (inp p) Stable.input

theorem dropStable (tick : TrapTick (Protect P m) w e sig k a b o) :
    TrapTick P w e sig k a b o := by
  obtain ⟨⟨⟨⟨⟨step,safe,fr⟩,ctrl⟩,mx⟩,skip⟩,rx,stores⟩ := tick
  exact ⟨⟨⟨⟨⟨step,safe,fr.mono fun _ hp => .inl hp⟩,ctrl⟩,mx⟩,skip⟩,rx,
    stores.imp_right fun h => h.mono fun _ hp => .inl hp⟩

theorem updatePlan {R : Resume.Post} (rt : FsRun.RuntimeTables w b.cpu.external)
    (plan : Resume.PlanCost e sig (LiveTrapTick (Protect P b.cpu.external) w e sig) n k b R) :
    Resume.PlanCost e sig (WithUpdate (LiveTrapTick P w e sig)) n k b R := by
  have lifted := plan.mapState (Q := WithUpdate (LiveTrapTick P w e sig))
    (H := fun _ c => Frame (Stable b.cpu.external) b.cpu.external c.cpu.external)
    (.refl _) (by
      intro j x y obs _ tick pre
      have step : Frame (Stable b.cpu.external) x.cpu.external y.cpu.external :=
        tick.control.1.1.1.2.2.mono fun _ hp => .inr hp
      exact ⟨⟨⟨dropStable tick.toTrapTick,tick.rows,tick.usedRows⟩,Release.step rt pre step⟩,pre.trans step⟩)
  exact lifted.weaken fun h => h.1

theorem ofExitRelease (release : Release.ExitRelease) (put : InodePut) : ProcRelease := by
  intro w e sig k b s i ad ret he sel pc sp arg ha fetch r cur rt
  have cert := release (x := view b) (U := UsedAt (releasedRam (view b) i ad))
    pc sp arg ha fetch r (fun _ h => h) put
  have rows := SlotModel.ProcessRun.Reap.Live.exitReleaseAvoid (x := view b)
    (U := UsedAt (releasedRam (view b) i ad)) pc sp arg ha fetch r (fun _ h => h)
  have plan := selectedPair (k := k) (sig := sig)
    (protectInput (Widen.input fun _ h => ReleaseP.input h))
    (Widen.input fun _ h => ReleaseP.input h) sel he cert rows (.refl _) fun _ done => done.tables ha
  apply (updatePlan rt plan).history.weaken
  rintro _ c ⟨history,lo,sc,keep,data,cache,_,y,hy,mt⟩
  have out := AtCleanup.of_match sc keep data cache ha r.paging hy mt
  have frame : Frame Inputs y.ram c.cpu.external := mt.mem
  refine ⟨⟨history.map (fun _ _ _ _ _ hit => .trap hit.1.toTrapTick.avoid.1.1.1),lo,out,out.current cur⟩,
    (hy.retains ha).trans (Retains.ofFiles
      (frame.mono fun _ hp => Journal.kept_input (.inr hp))),
    history.map (fun _ _ _ _ _ hit => hit.1.toTrapTick.avoid),?_⟩
  intro q used
  rw [← hy.releasedRam]
  exact SlotModel.FsRecovery.Close.NoAllocationOn.ofFrame (U := fun _ => True)
    (frame.mono fun _ hp => SlotModel.FsRecovery.Close.UsedBytes.input hp) q trivial used

end Kernel.Proofs.Direct.ProcessOutside.Exec
