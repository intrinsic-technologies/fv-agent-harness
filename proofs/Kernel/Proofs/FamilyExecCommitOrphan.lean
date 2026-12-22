import Kernel.Proofs.FamilyExecCommitEpilogue
import Kernel.Proofs.RunGuardAnswerReclaimTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule stateCell state_field)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch.OrphanScan
open Assembly.Slice (StrongTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {a b c d f u z : PlatformState} {k j n l t s : Nat} {ip : Addr} {o : StepObs}

theorem CommitEntry.replyWords (cut : CommitEntry w e sig b k i ip j a)
    (reply : memLoad a.cpu.external 0x123fee8 64 = Direct.Schedule.stackTF ∧
      memLoad a.cpu.external 0x123ff08 64 = Kernel.Proofs.Direct.SlotModel.Schedule.stride i ∧
      memLoad a.cpu.external 0x123ff48 64 = 0x2070b2) : ExecReplyWords i a.cpu.external := by
  obtain ⟨_,_,h⟩ := cut.ready
  exact ⟨reply.1,reply.2.1,h.ret,reply.2.2⟩

theorem execLeafJournal (h : ExecLeafTick w e sig k c d o) : Journal.Step w e sig k c d o :=
  ⟨⟨h.1.1.kernel,h.1.1.safe,h.1.1.frame.mono (fun _ hp => .inl (.inl hp)),
    h.1.1.frame.mono (fun _ hp => .inl (.inr hp)),h.1.1.mxcsr,h.1.1.control⟩,h.1.2⟩

structure ExecScanned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : PlatformState) (t : Nat) (z : PlatformState)
    (s : Nat) (u : PlatformState) : Prop where
  path : Span e sig (Log.Step w e sig) t z s u
  ready : Ready w e u
  kernel : KernelState u
  kept : Kept z u
  data : DataKept z u
  pc : u.cpu.RIP = 0x201077
  sp : u.cpu.GPR[4] = 0x123fe70
  mem : Frame Inputs (Orphan.result z.cpu.external i (exitStatus (view f))) u.cpu.external

theorem ExecOrphan.scanPlan (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b) :
    Resume.PlanCost e sig (Log.Step w e sig) (2 + (Orphan.scanCost i 16 z.cpu.external + 5))
      t z (ExecScanned w e sig i f t z) := by
  have cert := Log.orphanScan (x := view z) (i := i) (code := exitStatus (view f))
    h.entry.pc h.entry.regs.proc h.entry.regs.statusWord
  have plan := Log.follow (sig := sig) (i := t) (kernelHandler hb.2.1) h.entry.machine.ready
    (h.kernel v) cert (.refl _)
  apply plan.history.weaken
  rintro s u ⟨log,_,ready,seg,keep,data,_,y,⟨pc,regs,same⟩,mt⟩
  have fr := mt.mem
  rw [same] at fr
  have eq : u.cpu.GPR = y.regs := mt.regs
  refine ⟨log,ready,seg,keep,data,mt.pc.trans pc,?_,fr⟩
  rw [eq]
  exact (regs 4 (by decide) (by simp)).trans h.entry.sp

theorem ExecScanned.dead (scan : ExecScanned w e sig i f t z s u)
    (h : ExecOrphan w e sig i l f t z) : memLoad u.cpu.external (stateCell i) 32 ≠ 1 := by
  have notLive : ¬ Transport.live KernelLinkMap.pinned u i :=
    fun hl => ((Orphan.final_live h.entry scan.mem i).mp hl).1 rfl
  have word : memLoad u.cpu.external (stateCell i) 32 =
      (Transport.procField KernelLinkMap.pinned u i 688).toBitVec := by
    rw [state_field]
    exact Direct.ProcessRun.field_load u i (off := 688) (by decide)
  exact fun eq => notLive (.inl (UInt32.toBitVec_inj.mp (word.symm.trans eq : _ = (1 : UInt32).toBitVec)))

theorem ExecScanned.restore (scan : ExecScanned w e sig i f t z s u)
    (h : ExecOrphan w e sig i l f t z) (words : ExecReplyWords i f.cpu.external) :
    PhysicalJournal.Cert 26 (view u) (fun y => AtSchedule y ∧ y.ram = u.cpu.external) := by
  have saved := Orphan.final_saved execExitStack scan.mem h.entry.saved
  have pop := ExecJournal.Checked.SlotModel.ProcessRun.exit_restore (x := view u)
    scan.pc scan.sp execExitStack.area (by decide) saved
  have fr := Orphan.final_outer execExitStack scan.mem h.entry.stack
  have keep : Frame ExecReplyBytes f.cpu.external u.cpu.external := by
    refine fr.mono ?_
    intro p hp
    unfold ExecReplyBytes Window at hp
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  refine PhysicalJournal.Cert.bind (m := 20) pop fun y ret => ?_
  have back : ExecReplyWords i y.ram := by rw [ret.ram]; exact words.keep keep
  have stop : memLoad y.ram (stateCell i) 32 ≠ 1 := by rw [ret.ram]; exact scan.dead h
  have mem : y.ram = u.cpu.external := ret.ram
  rw [← mem]
  exact back.dead ret.pc ret.sp stop

def ExecReturnTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k c d o => Log.Step w e sig k c d o ∨ ExecLeafTick w e sig k c d o

theorem ExecReturnTick.strong (h : ExecReturnTick w e sig k c d o) (b : PlatformState) :
    StrongTick w e sig b k c d o :=
  h.elim (fun hit => RunGuardCold.rejectKernelEdges hit.1.kernel hit.1.control hit.1.safe)
    fun hit => StrongTick.avoid hit.1 Direct.NetRun.DenialVisit.Widen.roles b

structure ExecReturned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : PlatformState) (t : Nat) (z : PlatformState)
    (n : Nat) (d : PlatformState) : Prop where
  route : ∃ s u, ExecScanned w e sig i f t z s u ∧ Span e sig (ExecLeafTick w e sig) s u n d ∧
    s + 26 ≤ n ∧ Frame Inputs u.cpu.external d.cpu.external
  kept : Kept z d
  data : DataKept z d
  ready : Ready w e d
  kernel : KernelState d
  schedule : AtSchedule (view d)

theorem ExecOrphan.returnPlan (h : ExecOrphan w e sig i l f t z)
    (v : ExecFailed w e sig b i j a l f) (hb : Booted pin w e b)
    (words : ExecReplyWords i a.cpu.external) :
    Resume.PlanCost e sig (ExecReturnTick w e sig)
      (2 + (Orphan.scanCost i 16 z.cpu.external + 5) + 26) t z (ExecReturned w e sig i f t z) := by
  refine ((h.scanPlan v hb).map (Q := ExecReturnTick w e sig) fun _ _ _ _ _ hit =>
    .inl hit).bind (m := 26) ?_
  intro s u scan
  have code := scan.restore h (words.keep v.reply)
  have plan := Avoid.followOther (i := s)
    (Direct.NetRun.DenialVisit.Widen.input (fun _ hp => Journal.kept_input hp))
    (kernelHandler (sig := sig) hb.2.1) scan.ready scan.kernel code (.refl _)
  apply (plan.history.map (Q := ExecReturnTick w e sig) fun _ _ _ _ _ hit => .inr hit).weaken
  rintro n d ⟨tail,len,ready,seg,keep,data,_,y,⟨sch,mem⟩,mt⟩
  have fr := mt.mem
  rw [mem] at fr
  refine ⟨⟨s,u,scan,tail,len,fr⟩,scan.kept.trans keep,scan.data.trans data,ready,seg,?_⟩
  exact ⟨mt.pc.trans sch.pc,by rw [mt.regs,sch.sp],by rw [mt.regs,sch.tf],
    (mt.mem.load (by direct_bounds)).trans sch.ret⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
