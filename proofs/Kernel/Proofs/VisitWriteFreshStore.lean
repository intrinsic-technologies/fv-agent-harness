import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.AssemblyVisitSeek
import Kernel.Proofs.AssemblyFreeRole
import Kernel.Proofs.FamilyWait4BlockedTail

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (AvoidCert Avoids)
open SlotModel.SysTransition (stateCell raxCell AtPark Reply Testing Unwind BlockedAt)
open Kernel.Proofs.Direct.SlotModel.SysTransition.Driver
open SlotModel.SysTransition.Driver.Framed (Words)
open Blocked (roleInput fileInput)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d a c : PlatformState} {k l : Nat} {i : Fin 16} {o : StepObs}

section
open Kernel.Proofs.Direct.Schedule Kernel.Proofs.KernelObjects.Dispatch
open Kernel.Proofs.Direct.SlotModel.SysTransition (ip200cda state_cell)
open Kernel.Proofs.Direct.SlotModel
variable {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem parkLea (h : Testing i x 0x200cda y) : Framed.Safe.Proof 1 y (AtPark i x.ram) := by
  have site : Direct.NetRun.Pid.Checked 0x200cda _ :=
    Direct.NetRun.Pid.stamp _ _ ip200cda rfl (fun s => SlotModel.record_mxcsr _ _ _ s) rfl
  apply AvoidCert.atPc h.ip
  refine AvoidCert.issue site ?_ ?_ (fun _ => Avoids.nil) (fun _ => ?_)
  case refine_1 => rfl
  all_goals try direct_regs [h.stride,state_cell]
  exact .done ⟨rfl,by simp,
    by simp [h.sp],by simp [h.bx],by simp [h.mem]⟩

end

structure BlockTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  raw : Blocked.Tick w e sig k a c o
  other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  words : Frame Words a.cpu.external c.cpu.external
  rows : SlotModel.SysTransition.NoRowChange a c
  change : Frame ProcessRun.RoleBytes a.cpu.external c.cpu.external ∨
    ∃ i, SlotModel.Schedule.stateWord a.cpu.external i = 1 ∧ ProcessRun.ProcStore a c i 688 2#32

theorem BlockTick.dispatch (step : Framed.Step w e sig k a c o) :
    BlockTick w e sig k a c o :=
  ⟨.inl step.1.1.1,step.1.2,step.2.1,
    .kernel step.1.1.1.request.kernel
      (step.1.1.1.files.mono fun _ hp => NetRun.DenialVisit.rowFileBytes hp)
      (step.2.2.imp_right fun log q v mem row => log.2 q v mem row),
    .inl (step.1.1.1.request.guards.mono fun _ hp => .inr hp)⟩

theorem BlockTick.pause (hw : valid w) (q : SlotModel.KernelInterruption w e sig k a c o)
    (ctl : RunControl a) (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)))
    (sk : Registry.PC.skip a) (other : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc) :
    BlockTick w e sig k a c o := by
  have fr : Frame Inputs a.cpu.external c.cpu.external :=
    q.stable.mono fun _ hp => Direct.Inputs.stable hw hp
  exact ⟨.inr (Blocked.Store.pause hw q ctl safe sk),other,fr.mono Words.input,
    .kernel (.inl q) (fr.mono fun _ hp => fileInput (NetRun.DenialVisit.rowFileBytes hp)) (.inl q),
    .inl (fr.mono fun _ hp => roleInput hp)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem storeWords (i : Fin 16) (m : Ram) :
    Frame Words m (memStore m (stateCell i) 2#32) := by
  have := SlotModel.SysTransition.state_nat i
  have := i.isLt
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp lo hi
  have := hp.bounds
  omega

theorem storeTick {x : View} {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (seg : SlotModel.KernelState b)
    (cert : Registry.PC.Avoid.Cert (fun _ => False) 1 x Q) (mt : Direct.Matches x (view b))
    (other : x.pc ≠ FsRun.lm.rxCopyEntryPc) (noHead : x.pc ≠ 0x20265b)
    (roles : ∀ y, Q y → ∀ a c : PlatformState, Frame Inputs x.ram a.cpu.external →
      Frame Inputs y.ram c.cpu.external → ProcessRun.RoleStep a c ∧
        Frame Registry.fileBytes a.cpu.external c.cpu.external ∧
        Frame Words a.cpu.external c.cpu.external ∧
        ∃ i, SlotModel.Schedule.stateWord a.cpu.external i = 1 ∧ ProcessRun.ProcStore a c i 688 2#32) :
    Resume.PlanCost e sig (BlockTick w e sig) 1 k b (fun _ c =>
      SlotModel.Ready w e c ∧ SlotModel.KernelState c ∧ SlotModel.Kept b c ∧
      SlotModel.DataKept b c ∧ c.cpu.MXCSR = b.cpu.MXCSR ∧
      ∃ y, Q y ∧ Direct.Matches y (view c)) := by
  have hw : valid w := h.world
  cases cert with
  | @issue _ x Q pc op site hpc guard safe cont =>
    have post : ∀ q, Q ((op.eval x q).apply x) := fun q => by
      cases cont q with
      | done hq => exact hq
    have text : inText pc := site.original.site.bytes.1
    refine Live.single (G := Resume.Eligible sig)
      (I := fun _ a => SlotModel.Ready w e a ∧ SlotModel.KernelState a ∧ SlotModel.Kept b a ∧
        SlotModel.DataKept b a ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧ Direct.Matches x (view a))
      ⟨h,seg,.refl _,.refl _,rfl,mt⟩ ?_ ?_
    · rintro j a _ _ ⟨ha,sa,kept,data,mx,ma⟩ blocked
      have raised := ha.raise (sig j)
      have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
        fun q => blocked ⟨q,raised.free,raised.run.movss⟩
      have atSite : a.cpu.RIP = pc := ma.pc.trans hpc
      obtain ⟨guard',eq⟩ := site.original.site.stable ma guard
      obtain ⟨c,o,edge,tracked,ready,res,carry,t,issue,svc⟩ :=
        SlotModel.ordinary (op := op) ha clear (atSite.symm ▸ site.original.site) guard'
      have ret : SlotModel.Retirement w e sig j a c o op :=
        ⟨ha,sa.segments,clear,atSite.symm ▸ site.original.site,guard',tracked,t,issue,svc⟩
      rw [eq] at res
      rw [eq] at issue
      have mc := (ma.apply _).trans res
      obtain ⟨rs,fs,fr,ch⟩ := roles _ (post _) a c ma.mem mc.mem
      have sk : Registry.PC.skip a := fun e2 => site.skip (atSite.symm.trans e2)
      exact ⟨c,o,edge,⟨.inr ⟨.inr ⟨op,ret⟩,⟨fun _ => atSite.symm ▸ text,ha.masked⟩,
        issue.log.symm ▸ (safe _).1,rs,fs,ret.mxcsrOf site.original.stable,sk⟩,
        fun hit => other (ma.pc.symm.trans hit),fr,
        ⟨fs.mono (fun _ hp => NetRun.DenialVisit.rowFileBytes hp),
          fun _ pc _ _ => noHead (ma.pc.symm.trans pc)⟩,.inr ch⟩,
        ⟨ready,ret.kernel sa,kept.trans ret.kept,data.trans ret.data,
          (ret.mxcsrOf site.original.stable).trans mx,_,post _,mc⟩,carry⟩
    · rintro j a _ _ ⟨ha,sa,kept,data,mx,ma⟩ go
      have atSite : a.cpu.RIP = pc := ma.pc.trans hpc
      have sk : Registry.PC.skip a := fun e2 => site.skip (atSite.symm.trans e2)
      obtain ⟨d,c,o,r,p⟩ := SlotModel.kernelHandler he ha sa.segments (atSite.symm ▸ text) go
      obtain ⟨keep,res⟩ := SlotModel.Kept.resume ha p.ready p.trip p.mx
      have leaveSkip : Registry.PC.skip d := by
        unfold Registry.PC.skip
        rw [p.trip.delivery.rip]
        decide
      exact ⟨_,c,p.trip.detour
        (BlockTick.pause hw (.enter p) ⟨fun _ => atSite.symm ▸ text,ha.masked⟩
          (NicExec.SafeJournal.enter p.trip.delivery) sk (fun hit => other (ma.pc.symm.trans hit)))
        (BlockTick.pause hw (.leave p) (Registry.PC.Journal.entered p)
          (NicExec.SafeJournal.leave p.trip.restore) leaveSkip (by rw [p.trip.delivery.rip]; decide)),
        ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,
          (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,ma.trans res⟩,p.consumes⟩

theorem blockPlan (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i d)
    (hr : Reply i (view d)) (ret : memLoad d.cpu.external 0x123ff48 64 = 0x2070b2)
    (run : memLoad d.cpu.external (stateCell i) 32 = 1)
    (block : regRax d.cpu = KernelObjects.Dispatch.kBlock)
    (nr : memLoad d.cpu.external (raxCell i) 64 ≠ 6) :
    Resume.PlanCost e sig (BlockTick w e sig) 16 l d (fun _ c =>
      SlotModel.Selected w e i c ∧ SlotModel.Kept d c ∧ SlotModel.DataKept d c ∧
      BlockedAt i d c) := by
  have run' : memLoad (view d).ram (stateCell i) 32 = 1 := run
  have block' : (view d).regs[0] = KernelObjects.Dispatch.kBlock := block
  have nr' : ¬ memLoad (view d).ram (raxCell i) 64 = 6 := nr
  have a1 := SlotModel.ProcessKill.Framed.Safe.check_runnable hr
  rw [ite_eq_left run'] at a1
  have a2 := Framed.Safe.Cert.bind (m := 3) a1 fun _ post =>
    SlotModel.ProcessKill.Framed.Safe.check_block post
  rw [ite_eq_left block'] at a2
  have a3 := Framed.Safe.Cert.bind (m := 2) a2 fun _ post =>
    Framed.Safe.check_seek post
  rw [ite_eq_right nr'] at a3
  have a4 := Framed.Safe.Cert.bind (m := 1) a3 fun _ post =>
    parkLea post
  have s1 := (Framed.follow (k := l) he sel a4 (.refl _)).map
    (Q := BlockTick w e sig) fun _ _ _ _ _ hit => BlockTick.dispatch hit
  refine s1.bind (m := 8) ?_
  rintro l1 c1 ⟨sel1,kept1,data1,y,park,m1⟩
  have s2 := (storeTick (sig := sig) (k := l1) he sel1.ready sel1.kernel (SlotModel.SysTransition.parkStore park) m1
    (by rw [park.pc]; decide) (by rw [park.pc]; decide) ?roles).history
  case roles =>
    intro u un a c fa fc
    have hz : y.ram = d.cpu.external := park.mem
    have e1 : Frame Inputs (memStore a.cpu.external (stateCell i) 2#32)
        (memStore y.ram (stateCell i) 2#32) := fun p hp => ((fa.storeBoth (stateCell i) 2#32) p hp).symm
    have fc' := fc
    rw [un.mem] at fc'
    rw [hz] at e1
    have fr := e1.trans fc'
    have one : memLoad a.cpu.external (ProcessRun.fieldAddr i 688) 32 = 1 := by
      rw [← SlotModel.SysTransition.state_field]
      have inside : Inside Inputs (stateCell i) (32/8) := (SlotModel.SysTransition.state_inside i).mono
        fun _ hp => hp.input
      rw [← hz] at run
      exact (fa.load inside).trans run
    have liveA : Transport.live ProcessRun.lm a i := .inl (UInt32.toBitVec_inj.mp
      ((ProcessRun.field_load a i (off := 688) (by decide)).symm.trans one))
    have ps : ProcessRun.ProcStore a c i 688 2#32 := by
      have g := fr.mono fun _ hp => roleInput hp
      rw [SlotModel.SysTransition.state_field] at g
      exact g
    exact ⟨ProcessRun.RoleStep.reschedule ps liveA,
      (SlotModel.SysTransition.storeFiles i a.cpu.external).trans (fr.mono fun _ hp => fileInput hp),
      (storeWords i a.cpu.external).trans (fr.mono Words.input),i,one,ps⟩
  refine s2.bind (m := 7) ?_
  rintro l2 c2 ⟨path2,_,r2,k2,kept2,data2,_,u,un,m2⟩
  have pt : Frame BootPT.area c1.cpu.external c2.cpu.external := by
    have f1 : Frame Inputs c1.cpu.external y.ram := fun p hp => (m1.mem p hp).symm
    have f2 := m2.mem
    rw [park.mem] at f1
    rw [un.mem] at f2
    exact (f1.mono fun _ hp => Direct.Inputs.tables hp).trans
      ((SlotModel.SysTransition.storeBoot i _).trans (f2.mono fun _ hp => Direct.Inputs.tables hp))
  have sel2 := Blocked.selectedAfter sel1 (path2.map fun _ _ _ _ _ hit => hit.raw.kernel) r2 k2 kept2 data2 pt
  have top : memLoad (memStore d.cpu.external (stateCell i) 2#32) 0x123ff48 64 = 0x2070b2 := by
    refine (read_past _ _ _ _ _ ?_).trans ret
    have := SlotModel.SysTransition.state_nat i
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  have s3 := (Framed.follow (k := l2) he sel2
    (SlotModel.ProcessKill.Framed.Safe.unwind un top) m2).map
    (Q := BlockTick w e sig) fun _ _ _ _ _ hit => BlockTick.dispatch hit
  apply s3.weaken
  rintro _ c ⟨sel3,kept3,data3,v,⟨atV,ram⟩,mt⟩
  refine ⟨sel3,kept1.trans (kept2.trans kept3),data1.trans (data2.trans data3),
    ⟨mt.pc.trans atV.pc,by rw [mt.regs,atV.sp],by rw [mt.regs,atV.tf],
      (mt.mem.load (by direct_bounds)).trans atV.ret⟩,?_⟩
  have fr := mt.mem
  rw [ram] at fr
  exact fr

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
