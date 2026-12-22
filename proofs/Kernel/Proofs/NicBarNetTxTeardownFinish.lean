import Kernel.Proofs.NicBarNetTxTeardownPost
import Kernel.Proofs.NicBarNetTxTeardownTail
import Kernel.Proofs.VisitTxSendRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c x y d : PlatformState} {j k l fin : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem stackWin {q : Addr} (h : Window 0x123fed8 72 q) : Inputs q :=
  SlotModel.Workspace.input (.inr (.inl (by unfold Window at h; omega)))

theorem cutWords (cut : FailedCut w e sig b j a k c) :
    memLoad c.cpu.external 0x123fed8 64 = 0x209667 ∧
      memLoad c.cpu.external 0x123ff18 64 = 0x200cae := by
  obtain ⟨_,_,_,_,u,last,failed,_⟩ := cut.failed
  refine ⟨failed.ret,?_⟩
  have e1 : (0x123ff18 : Addr).toNat = 0x123ff18 := rfl
  have inF : Inside (fun p => Inputs p ∧ ¬ Window 0x123fec8 24 p) 0x123ff18 8 := by
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    rw [e1] at lo hi
    exact ⟨SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),by unfold Window; omega⟩
  have inS : Inside (fun p => ¬ Window 0x123fee0 56 p) 0x123ff18 8 := by
    refine ⟨by decide,by decide,fun q lo hi => ?_⟩
    rw [e1] at lo hi
    unfold Window
    omega
  exact ((failed.frame.load (n := 64) inF).trans
    ((NetRun.TxComplete.saved_frame u).load (n := 64) inS)).trans last.fetch

omit [Kernel.Proofs.NetworkConfig] in
theorem stackInside {a : Addr} (lo : 0x123fed8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ff20) :
    Inside (Window 0x123fed8 72) a 8 :=
  ⟨by omega,by omega,fun q l h => ⟨by omega,by omega⟩⟩

theorem finish (r : Post w e sig b j a k c l x) (handler : KernelHandler w e sig)
    (cut : FailedCut w e sig b j a k c) (pc : (view x).pc = 0x20a122)
    (sp : (view x).regs[4] = 0x123fe50)
    (stack : Frame (Window 0x123fed8 72) c.cpu.external x.cpu.external) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) ((3+10) + 0) l x
      (fun l' d => Returned w e sig b j a l' d ∧ Tx.nicOffline FsRun.lm d) := by
  obtain ⟨tgtC,retC⟩ := cutWords cut
  have tgt : memLoad (view x).ram 0x123fed8 64 = 0x209667 :=
    (stack.load (n := 64) (stackInside (by decide) (by decide))).trans tgtC
  have ret : memLoad (view x).ram 0x123ff18 64 = 0x200cae :=
    (stack.load (n := 64) (stackInside (by decide) (by decide))).trans retC
  have cert := Kernel.Proofs.Direct.SlotModel.NetRun.StopKept.Leaf.finishEioK (x := view x) pc sp rfl tgt ret
  refine (r.leaf handler cert ?_).weaken ?_
  · rintro z ⟨u,ep,_,yr⟩
    rw [ep.ram,yr]
    exact Frame.refl _
  rintro l' d ⟨p',_,_,z,⟨u,ep,rax,yr⟩,mz⟩
  obtain ⟨dev,reg⟩ := p'.after.device
  have s1 : Frame (Window 0x123fee8 48) c.cpu.external x.cpu.external :=
    stack.mono fun q hq => by unfold Window at *; omega
  have s2 : Frame (Window 0x123fee8 48) (view x).ram z.ram := by
    rw [ep.ram,yr]
    exact Frame.refl _
  have slots : Frame (Window 0x123fee8 48) c.cpu.external d.cpu.external :=
    (s1.trans s2).trans (mz.mem.mono fun q hq => stackWin (by unfold Window at *; omega))
  exact ⟨cut.returned p'.live dev reg p'.off p'.ready.toReady p'.state p'.keptA p'.dataA
    p'.answer p'.reply ep mz rax slots,p'.off⟩

theorem noCq (s : AfterSq w e sig b j a k c l y fin d) (handler : KernelHandler w e sig)
    (cut : FailedCut w e sig b j a k c) (eax : (view d).regs[0].setWidth 32 = 0) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) ((2 + 0) + ((3+10) + 0)) fin d
      (fun l' d' => Returned w e sig b j a l' d' ∧ Tx.nicOffline FsRun.lm d') := by
  have ip : (view d).pc = 0x20a0bd := s.done.ip
  refine ((Post.ofSq s).leaf handler (Kernel.Proofs.Registry.PC.TxStopJournal.sqResultK (x := view d) ip)
    ?_).bind ?_
  · rintro z ⟨_,_,ram⟩
    rw [ram]
    exact Frame.refl _
  rintro l1 x1 ⟨p1,_,_,z1,⟨pc1,regs1,ram1⟩,m1⟩
  rw [ite_eq_left eax] at pc1
  have sp1 : (view x1).regs[4] = 0x123fe50 := by rw [m1.regs,regs1]; exact s.done.sp
  have st1 : Frame (Window 0x123fed8 72) (view d).ram x1.cpu.external := by
    have hm := m1.mem.mono (Q := Window 0x123fed8 72) fun _ hq => stackWin hq
    rw [ram1] at hm
    exact hm
  exact finish p1 handler cut (m1.pc.trans pc1) sp1 (s.stack.trans st1)

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
