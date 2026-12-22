import Kernel.Proofs.RunGuardRecurringSurvivor

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerState PeerImage PeerReply PeerStatus)
open RoleLoader (ContextRegion proc_nat)
open SlotModel.Schedule (OutsideRestore mode_nat modeAddr PeerChanged stateWord)
open SlotModel.SysTransition (SavedFrame savedFrameInside procWord)
open SlotModel.FaultDispatch (ExitStack OffExit)
open SlotModel.ProcessRun (releaseFixed)
open Schedule (OutsideTF stackTF procTF_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x z c : PlatformState} {k t l cost total : Nat} {i v : Fin 16} {ret : Addr}
  {p : Addr} {m r : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem survivorRegion (ne : v ≠ i) (hp : ContextRegion v p) :
    (FsRun.Records p ∧ OutsideRestore i p) ∧ releaseFixed i 0x123ff00 p ∧
      OffExit i 0x123ff00 p ∧ SlotModel.ProcessRun.Orphan.fixed i p := by
  have apart : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  unfold ContextRegion RoleLoader.SavedRegion Window at hp
  rw [proc_nat] at hp
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · unfold FsRun.Records
    omega
  · unfold OutsideRestore OutsideTF stackTF Window
    rw [mode_nat]
    simp only [BitVec.reduceToNat]
    omega
  · unfold releaseFixed SlotModel.FsRecovery.Close.OutsideTable Window
    simp only [BitVec.reduceToNat]
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · apply OffExit.table stack
    · unfold Window
      omega
    · unfold Window
      rw [UserMap.count_nat]
      omega
  · intro u
    unfold Window
    omega
  · unfold Window
    omega

theorem RejectedDecision.context
    (out : RejectedDecision w e sig b i ret k x cost t z total l c)
    (ne : v ≠ i) : Frame (ContextRegion v) x.cpu.external c.cpu.external := by
  obtain ⟨_,_,u,_,_,orphan,_,_,_,_,scan,pop,_⟩ := out.pick.history
  obtain ⟨_,_,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
  obtain ⟨_,bad,hit⟩ := ex.restore
  obtain ⟨_,released,clean⟩ := entry.cleanup
  obtain ⟨_,done,mt⟩ := released.release
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have fr := rejectFrame bad hit
  have saved := done.frame stack
  have fixed := SlotModel.ProcessRun.Orphan.result_fixed u.cpu.external i 11
  intro p hp
  obtain ⟨record,release,off,keep⟩ := survivorRegion ne hp
  have input := record.1.input
  have hi := record.1.2
  have endScan := out.frame.frame p ⟨input,by unfold Window; omega⟩
  exact endScan.trans (((scan.trans pop) p input).trans ((fixed p keep).trans
    ((clean.effect.frame p off).trans ((mt.mem p input).trans ((saved p release).trans (fr p record))))))

omit [Kernel.Proofs.NetworkConfig] in
theorem survivorWords (fr : Frame (ContextRegion v) m r) : Frame (SavedFrame v) m r := by
  apply fr.mono
  intro p hp
  left
  left
  unfold SavedFrame at hp
  rw [procTF_nat] at hp
  rw [proc_nat]
  unfold Window at hp ⊢
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem survivorReply (fr : Frame (ContextRegion v) m r) (reply : PeerReply m v) :
    PeerReply r v := by
  obtain ⟨origin,result,words⟩ := reply.words
  refine ⟨(fr.load (n := 32) ?_).trans reply.mode,origin,result,?_⟩
  · unfold Inside
    rw [mode_nat]
    refine ⟨by omega,by omega,fun p lo hi => .inr (.inr ?_)⟩
    rw [proc_nat]
    unfold Window
    omega
  intro j hj
  apply (words j hj).frame (survivorWords fr)
  exact ((savedFrameInside v).sub (8*j) 8 (by omega)).byte

omit [Kernel.Proofs.NetworkConfig] in
theorem survivorStatus (fr : Frame (ContextRegion v) m r)
    (eq : stateWord r v = stateWord m v) (img : PeerImage m v) (status : PeerStatus m v) :
    PeerImage r v ∧ PeerStatus r v := by
  refine ⟨img.frame (fr.mono ?_),?_⟩
  · rintro p (saved | fx)
    · exact .inl saved
    exact .inr (.inl fx)
  cases status with
  | fresh run ctx lo hi => exact .fresh (eq.trans run) (ctx.frame fr) lo hi
  | saved run reply => exact .saved (eq.trans run) (survivorReply fr reply)
  | blocked wait reply retry =>
    have carried := retry.frame (survivorWords fr)
    exact .blocked (eq.trans wait) (survivorReply fr reply) carried

theorem RejectedDecision.peers
    (out : RejectedDecision w e sig b i ret k x cost t z total l c)
    (peers : PeerState i x) (live : Transport.live ProcessRun.lm c v) :
    PeerImage c.cpu.external v ∧ PeerStatus c.cpu.external v := by
  obtain ⟨ne,old⟩ := (out.live v).mp live
  obtain ⟨img,status⟩ := peers.peer v ne old
  have fr := out.context ne
  have eq := out.peerWord ne old
  exact survivorStatus fr eq img status

end Kernel.Proofs.Direct.RunGuardCold
