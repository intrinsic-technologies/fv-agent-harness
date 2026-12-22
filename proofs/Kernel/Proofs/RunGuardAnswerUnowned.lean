import Kernel.Proofs.RunGuardAnswerBranches
import Kernel.Proofs.RunGuardAnswerRestore
import Kernel.Proofs.FlowCertAssemblyResourceVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Commons)
open Assembly.Slice (PeerState UserResources)
open SlotModel (KernelChecked)
open SlotModel.Schedule (owner scan_owner OutsideRestore OutsideScan mode_nat)
open SlotModel.SysTransition (slotNum)
open SlotModel.FaultDispatch (afterOwner)
open Schedule (Logged OutsideTF stackTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z c : PlatformState} {k t l cost total : Nat} {i v : Fin 16} {ret : Addr}

theorem RejectedExit.driver (ex : RejectedExit w e sig b i ret k x l y) :
    Frame RunService.DriverWord x.cpu.external y.cpu.external := by
  obtain ⟨_,bad,mt⟩ := ex.restore
  obtain ⟨_,_,restore,failed,call⟩ := bad.called
  have stack := call.frame
  rw [failed.ram] at stack
  intro p hp
  have range := hp.range
  have away : ¬ Window 0x123ff28 40 p := by unfold Window; omega
  exact (mt.mem p hp.input).trans ((stack p away).trans (restore.frame p (hp.outside i)))

theorem RejectedExit.ownerWord (ex : RejectedExit w e sig b i ret k x l y) :
    owner y.cpu.external = owner x.cpu.external := by
  obtain ⟨_,bad,mt⟩ := ex.restore
  apply (rejectFrame bad mt).load (a := 0x20d1f8) (n := 32)
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  unfold FsRun.Records OutsideRestore OutsideTF stackTF Window
  rw [mode_nat]
  simp only [BitVec.reduceToNat] at *
  omega

theorem RejectedPick.unowned (h : RejectedPick w e sig b i ret k x cost t z)
    (peers : PeerState i x) : owner z.cpu.external = 0xffffffff := by
  obtain ⟨_,_,d,_,_,orphan,_,_,_,_,scan,pop,_⟩ := h.history
  obtain ⟨_,y,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
  obtain ⟨_,release,clean⟩ := entry.cleanup
  have old : memLoad y.cpu.external 0x20d1f8 32 = (slotNum i).setWidth 32 :=
    ex.ownerWord.trans peers.owned
  have eq := (by decide +kernel : ∀ a : Fin 16,
    (slotNum a).setWidth 32 = (bump a.val).setWidth 32) i
  have empty : memLoad d.cpu.external 0x20d1f8 32 = 0xffffffff := by
    rw [clean.fp,afterOwner,SlotModel.ProcessRun.ownsFp,release.owner,old,eq]
    simp
  refine ((scan.trans pop).load (n := 32) (scan_owner.mono fun _ hp => hp.1)).trans
    (Eq.trans ((SlotModel.ProcessRun.Orphan.result_fixed d.cpu.external i 11).load ?_) empty)
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at hi
  unfold SlotModel.ProcessRun.Orphan.fixed Window
  exact ⟨fun _ => by omega,by omega⟩

theorem RejectedDecision.logged (out : RejectedDecision w e sig b i ret k x cost t z total l c) :
    Span e sig (Logged e sig (KernelChecked w e sig)) t z l c := by
  obtain ⟨_,_,_,head,_,_,_,tail,_⟩ := out.history
  exact head.trans tail

theorem Survivor.source (s : Survivor w e sig b i v ret k x cost t z total l c)
    (p : AnswerRestore w e sig b i ret k x)
    (data : SlotModel.DataKept x z) (sys : UserState.System z.cpu)
    (off : z.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (common : Commons w e sig b t z) (res : UserResources w z) :
    RetrySource w e sig b (UserResources w) l c := by
  have out := s.decision
  have h := out.frame
  have path := out.logged
  have time := out.pick.elapsed
  have elapsed := out.elapsed
  obtain ⟨j,le,cpl⟩ := p.seen
  have seen : ∃ j ≤ t, (traceWith e sig b j).cpu.CPL = 3 := ⟨j,by omega,cpl⟩
  obtain ⟨dev,_⟩ := common.device.guarded p.boot out.pick.covered
    (path.map fun _ _ _ _ _ step => .kernel p.boot.1 step.1.1 step.1.2.safe)
    (h.frame.mono fun _ hp => OutsideScan.driver hp) out.pick.registered
  obtain ⟨owners,channels⟩ := common.channels
  have old : Registry.ChannelState (traceWith e sig b) t owners := ⟨seen,common.roles,channels⟩
  have mid := old.framed (P := Schedule.Recorded e sig (KernelChecked w e sig))
    out.pick.actual out.pick.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have fixM := ProcessDescriptors.Fixed.framed common.fixed seen (P := Schedule.Recorded e sig (KernelChecked w e sig))
    out.pick.actual out.pick.covered path (fun step => ⟨step.2.roles,step.2.files⟩)
  have next := res.scan p.boot path h
  have tables := UserRun.TableFrame.block (Logged.span path)
  refine ⟨p.boot,s.edges,⟨j,by omega,cpl⟩,h.ready,h.kernel,sys.transfer h.kept.regs,
    by rw [h.data.debugctl,off],(data.trans h.data).ordinary p.data,h.prior,out.cr3,out.root,
    h.owner_eq.trans (out.pick.unowned p.peers),out.image,?_,
    ⟨mid.roles,⟨owners,mid.channels⟩,next.tables.files,next.tables.balanced,next.tables.ends,
      common.tables.trans tables,out.memory,dev,fixM⟩,
    out.registered,out.covered,out.actual,s.available,next⟩
  exact fun _ live => out.peers p.peers live

end Kernel.Proofs.Direct.RunGuardCold
