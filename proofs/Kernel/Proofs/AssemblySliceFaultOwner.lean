import Kernel.Proofs.AssemblySliceLastExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open SlotModel.Schedule (owner scan_owner ScanReturn RetryAt ScanWords scanBP scanTop stateWord)
open SlotModel.SysTransition (slotNum)
open SlotModel.FaultDispatch (Resources)
open UserFault (Hardware)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c d u z : PlatformState} {k cost j l n t : Nat} {i : Fin 16} {o : StepObs}

namespace SlotModel.FaultDispatch

theorem AtOrphan.releasedOwner {v : Int} {hv : Hardware v}
    (h : AtOrphan w e sig k x y i v hv l c j d)
    (owned : owner x.cpu.external = (slotNum i).setWidth 32) :
    owner d.cpu.external = 0xffffffff := by
  obtain ⟨a,release,clean⟩ := h.out.cleanup
  have entry : memLoad c.cpu.external 0x20d1f8 32 = (slotNum i).setWidth 32 := by
    refine (h.entry.records.load (a := 0x20d1f8) (n := 32) ?_).trans owned
    exact ⟨by decide,by decide,fun _ lo hi =>
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  have eq := (by decide +kernel : ∀ v : Fin 16,
    (slotNum v).setWidth 32 = (bump v.val).setWidth 32) i
  change memLoad d.cpu.external 0x20d1f8 32 = _
  rw [clean.fp,afterOwner,ProcessRun.ownsFp,release.owner,entry,eq]
  simp

theorem AfterScan.ownerWord {code : BitVec 32}
    (out : AfterScan w e sig i code j d n u t z) :
    owner z.cpu.external = owner d.cpu.external := by
  refine (out.recordsFrame.load (a := 0x20d1f8) (n := 32) ?_).trans
    ((ProcessRun.Orphan.result_fixed d.cpu.external i code).load ?_)
  · exact ⟨by decide,by decide,fun _ lo hi =>
      ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩⟩
  · refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at hi
    unfold ProcessRun.Orphan.fixed Window
    exact ⟨fun _ => by omega,by omega⟩

end SlotModel.FaultDispatch

namespace RunGuardCold

theorem FaultPick.unowned (h : FaultPick w e sig b k x y i cost t z)
    (src : LaterUser w e sig b k x i) : owner z.cpu.external = 0xffffffff := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,orphan,_,_,_,out,_⟩ := h.history
  exact out.ownerWord.trans (orphan.releasedOwner src.peers.owned)

theorem FaultDecision.unowned (h : FaultDecision w e sig b k x y i cost t c)
    (src : LaterUser w e sig b k x i) : owner c.cpu.external = 0xffffffff := by
  obtain ⟨_,_,_,_,round,_,_,_,exit⟩ := h.history
  obtain ⟨_,_,_,pick,_,_,_,_,_,_,fr⟩ := round.history
  exact (exit.frame.load (n := 32) (scan_owner.mono fun _ hp => hp.1)).trans
    ((fr.load (n := 32) scan_owner).trans (pick.unowned src))

end RunGuardCold
end Kernel.Proofs.Direct
