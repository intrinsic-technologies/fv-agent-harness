import Kernel.Proofs.ProcessSwitchPeerLanding
import Kernel.Proofs.FamilyWait4BlockedTail
import Kernel.Proofs.RunGuardAnswerUnowned

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (AtBadExit BadStart)
open SlotModel.FaultDispatch (SurvivorBytes exitSurvivorFrame)
open SlotModel.ProcessRun.Orphan (identity_state identity_pid frame_live)
open ProcessRun (field_load lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y g f d : PlatformState} {k l m q j : Nat} {i v : Fin 16}
  {ret ip result : Addr} {status : BitVec 32}

theorem SavedIssue.survivor (s : SavedIssue w e sig b j i ip result status x)
    (fr : Frame (SurvivorBytes i) x.cpu.external y.cpu.external) :
    SavedIssue w e sig b j i ip result status y := by
  have id := fr.mono (Q := SlotModel.ProcessRun.Orphan.identity i) fun _ hp => .inr hp
  have words := survivorWords (fr.mono fun _ hp => .inl hp)
  exact ⟨s.issue,Blocked.answerSaved words s.words,
    Eq.trans (UInt32.toBitVec_inj.mp ((field_load y i (off := 692) (by decide)).symm.trans
      ((identity_pid id).trans (field_load x i (off := 692) (by decide))))) s.pid,
    (identity_state id).trans s.state,
    (fr.load (n := 32) (SlotModel.NetRun.Denial.mode_survivor i)).trans s.mode⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem invalidFrame {z : View} (bad : AtBadExit i ret (view x) z)
    (mt : Matches z (view y)) (exit : BadStart i (view x) (view y)) (ne : v ≠ i) :
    Frame (SurvivorBytes v) x.cpu.external y.cpu.external := by
  rintro p (ctx | identity)
  · exact rejectFrame bad mt p (survivorRegion ne ctx).1
  apply exit.guards p
  exact .inr ⟨v,identity.1,Nat.lt_trans identity.2 (by omega)⟩

theorem rejectedSurvivor (h : RejectedPick w e sig b i ret k x m l y)
    (ne : v ≠ i) (live : Transport.live lm x v) :
    Frame (SurvivorBytes v) x.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,_,u,orphan,_,_,_,_,mem,pop,_⟩ := h.history
  obtain ⟨_,a,_,_,ex,_,_,_,_,entry,_⟩ := orphan.history
  obtain ⟨_,bad,hit⟩ := ex.restore
  have roles : Frame ProcessRun.RoleBytes x.cpu.external a.cpu.external :=
    ex.exit.guards.mono fun _ hp => .inr hp
  have active := (frame_live (c := a) roles v).mpr ((frame_live (c := x) (.refl _) v).mp live)
  exact (invalidFrame bad hit ex.exit ne).trans
    (exitSurvivorFrame (u := u) (f := y) ⟨by decide,by decide⟩ entry mem pop ne active)

theorem trapSurvivor (h : TrapFailure w e sig b x i ret l f m g)
    (s : TrapReaped w e sig i m g q d) (ne : v ≠ i) (live : Transport.live lm f v) :
    Frame (SurvivorBytes v) f.cpu.external d.cpu.external := by
  obtain ⟨_,bad,hit⟩ := h.out
  obtain ⟨_,_,_,u,sweep,_,_,mem,_,_,pop⟩ := s.history
  have roles : Frame ProcessRun.RoleBytes f.cpu.external g.cpu.external :=
    h.exit.guards.mono fun _ hp => .inr hp
  have active := (frame_live (c := g) roles v).mpr ((frame_live (c := f) (.refl _) v).mp live)
  exact (invalidFrame bad hit.ordinary h.exit ne).trans
    (exitSurvivorFrame (u := u) (f := d) ⟨by decide,by decide⟩ sweep.out mem pop ne active)

theorem reclaimedScan (p : AnswerRestore w e sig b i ret k x)
    (h : Reclaimed w e sig b i ret k x m l y) :
    WaitingScan w e sig b l y none 0x2071d0 := by
  have a := h.pick
  have elapsed := a.elapsed
  obtain ⟨t,le,user⟩ := p.seen
  have edges := p.edges.trans (a.checked.map (Q := RunEdge w e sig) fun _ _ _ _ _ hit => hit.1.step)
  refine ⟨p.boot,a.covered,a.actual,edges,⟨t,by omega,user⟩,a.ready,
    .inl ⟨.inr ⟨rfl,rfl⟩,a.kernel⟩,a.root,a.restore,a.unowned p.peers,(fun _ no => nomatch no),
    h.system,a.image,h.off,h.data.ordinary p.data,a.prior,(fun _ no => nomatch no),
    a.registered,h.common,h.resources,?_⟩
  intro v live
  obtain ⟨ne,old⟩ := (a.survivors v).mp live
  obtain ⟨img,status⟩ := p.peers.peer v ne old
  have fr := rejectedSurvivor a ne old
  exact ⟨SurvivorBytes.image fr img,SurvivorBytes.status fr status⟩

end Kernel.Proofs.Direct.ProcessSwitch
