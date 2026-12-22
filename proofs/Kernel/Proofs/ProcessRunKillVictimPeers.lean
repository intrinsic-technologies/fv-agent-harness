import Kernel.Proofs.ProcessRunKillVictimCommons
import Kernel.Proofs.UserFaultExitPeers
import Kernel.Proofs.FlowCertAssemblyPeerState
import Kernel.Proofs.ProcessRunKillVictimLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessKill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (OutsideCall)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (SurvivorBytes)
open Kernel.Proofs.Direct.Assembly.Slice (PeerImage PeerStatus PeerFrame PeerState)
open Direct.Schedule (procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def CallLow (i : Fin 16) (p : Addr) : Prop := OutsideCall i p ∧ Inputs p ∧ p.toNat < 0x1000000

omit [Kernel.Proofs.NetworkConfig] in
theorem fx_call (u i : Fin 16) {p : Addr} (hp : FxState.Save.region u p) : CallLow i p := by
  have rb := FxState.Save.region_bounds u hp
  have tf := procTF_nat i
  have slot := FxState.slot_nat u
  have iu := u.isLt
  have ii := i.isLt
  unfold FxState.Save.region Window at hp
  refine ⟨?_,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),by omega⟩
  unfold OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem control_call (u i : Fin 16) (off : Nat) (word : off = 728 ∨ off = 736) :
    Inside (CallLow i) (Direct.ProcessRun.fieldAddr u off) 8 := by
  have area := Direct.ProcessRun.field_workspace u (off := off) (n := 8) (by omega)
  refine ⟨area.1,area.2.1,fun q lo hi => ?_⟩
  have pt := procTF_nat i
  have iu := u.isLt
  have ii := i.isLt
  rw [Direct.ProcessRun.field_nat u (by omega : off ≤ 912)] at lo hi
  refine ⟨?_,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),by omega⟩
  unfold OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem owner_call (i : Fin 16) : Inside (CallLow i) 0x20d1f8 4 := by
  refine ⟨by decide,by decide,fun q lo hi => ?_⟩
  have pt := procTF_nat i
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨?_,(SlotModel.fpuOwner.2.2 q (by simpa using lo) (by simpa using hi)).input,by omega⟩
  unfold OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem mode_call (i : Fin 16) : Inside (CallLow i) (SlotModel.Schedule.modeAddr i) 4 := by
  have m := SlotModel.Schedule.mode_nat i
  have pt := procTF_nat i
  have ii := i.isLt
  refine ⟨by omega,by omega,fun q lo hi => ?_⟩
  refine ⟨?_,SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),by omega⟩
  unfold OutsideCall OutsideTF Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem imageAt {m n : Ram} {v : Fin 16} (old : PeerImage m v)
    (ctl : ∀ off : Nat, off = 728 ∨ off = 736 →
      memLoad n (Direct.ProcessRun.fieldAddr v off) 64 = memLoad m (Direct.ProcessRun.fieldAddr v off) 64)
    (fx : Frame (FxState.Save.region v) m n) : PeerImage n v := by
  refine ⟨(ctl 728 (.inl rfl)).trans old.root,?_,old.fx.frame fx⟩
  rw [ctl 736 (.inr rfl)]
  exact old.fsLow

omit [Kernel.Proofs.NetworkConfig] in
theorem imageCall {m n : Ram} {i v : Fin 16} (old : PeerImage m v) (fr : Frame (CallLow i) m n) :
    PeerImage n v :=
  imageAt old (fun off word => fr.load (control_call v i off word))
    (fr.mono fun _ hp => fx_call v i hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem peerCall {m n : Ram} {i v : Fin 16} (ne : v ≠ i)
    (fr : Frame (fun p => OutsideCall i p ∧ Inputs p) m n) : PeerFrame v m n :=
  ⟨fr.mono fun _ hp => ⟨(held_outside ne hp).1,hp.input⟩,
    fr.mono fun _ hp => let q := fx_call v i hp; ⟨q.1,q.2.1⟩,
    fun off word => fr.load ((control_call v i off word).mono fun _ hp => ⟨hp.1,hp.2.1⟩)⟩

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j l n q : Nat}
  {b d z u f : PlatformState} {i v : Fin 16} {ip : Addr} {t : Nat}

theorem victimSurvivor (out : Kill.InactiveExit w e sig l d i v q z) (s : Fin 16) :
    Frame (SurvivorBytes s) d.cpu.external z.cpu.external := by
  obtain ⟨_,_,_,atc,orph⟩ := out.splitAt
  obtain ⟨_,run,mt⟩ := atc.release
  refine Frame.trans ((run.frame Kill.stack).mono ?_)
    (Frame.trans (mt.mem.mono fun _ hp => hp.outside.1) ((orph.clean.table Kill.stack).mono ?_))
  all_goals
    intro p hp
    have h' := hp.bounds
    unfold Window at h'
  · have := Kill.stack.lo
    have := Kill.stack.hi
    unfold ProcessRun.releaseFixed FsRecovery.Close.OutsideTable Window
    try simp only [BitVec.reduceToNat]
    refine ⟨?_,?_,?_,?_⟩ <;> omega
  · unfold Window
    rw [UserMap.count_nat]
    omega

theorem victimSurvivorScan (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    {s : Fin 16} (ne : s ≠ v) (live : Transport.live ProcessRun.lm d s) :
    Frame (SurvivorBytes s) d.cpu.external u.cpu.external := by
  have fz := victimSurvivor out s
  have st : ProcessRun.Orphan.state z.cpu.external s ≠ 3 := by
    rw [ProcessRun.Orphan.identity_state (t := s) (fz.mono fun _ hp => .inr hp)]
    rcases (ProcessRun.Orphan.frame_live (c := d) (.refl _) s).mp live with one | two
    · rw [one]; decide
    · rw [two]; decide
  exact fz.trans ((FaultDispatch.SurvivorBytes.orphans 9 ne st).trans
    (mem.mono fun _ hp => hp.outside.1))

namespace AtVictim
variable (h : AtVictim w e sig b j n i ip t l d)
include h

theorem frameLow {P : Addr → Prop} (hP : ∀ p, P p → CallLow i p) :
    Frame P (traceWith e sig b j).cpu.external d.cpu.external := by
  apply h.frame.mono
  intro p hp
  obtain ⟨c,inp,lt⟩ := hP p hp
  refine ⟨⟨⟨c,?_⟩,?_⟩,inp⟩
  all_goals
    unfold Window
    omega

theorem peerFrame (s : Fin 16) (ne : s ≠ i) :
    PeerFrame s (traceWith e sig b j).cpu.external d.cpu.external :=
  ⟨h.frame.mono fun _ hp => let o := held_outside ne hp; ⟨⟨⟨o.1,o.2.1⟩,o.2.2⟩,hp.input⟩,
    h.frameLow fun _ hp => fx_call s i hp,
    fun off word => h.frame.load ((control_call s i off word).mono fun _ hp => by
      obtain ⟨c,inp,lt⟩ := hp
      refine ⟨⟨⟨c,?_⟩,?_⟩,inp⟩
      all_goals
        unfold Window
        omega)⟩

theorem peers (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (out : Kill.InactiveExit w e sig l d i v q z)
    (mem : Frame Inputs (ProcessRun.Orphan.result z.cpu.external v 9) u.cpu.external)
    (tail : Frame (fun p => OutsideCall i p ∧ Inputs p) u.cpu.external f.cpu.external) :
    PeerState i f := by
  have ne : i ≠ v := out.victim.distinct
  have tailLow : Frame (CallLow i) u.cpu.external f.cpu.external :=
    tail.mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have pre : Frame (CallLow i) (traceWith e sig b j).cpu.external d.cpu.external := h.frameLow fun _ hp => hp
  have liveD : Transport.live ProcessRun.lm d i :=
    (ProcessRun.Orphan.frame_live (c := d) (.refl _) i).mpr (.inl (show ProcessRun.Orphan.state
      d.cpu.external i = 1 from (Kill.role_words out.roles i).1.symm.trans out.victim.caller))
  have sfI := victimSurvivorScan out mem ne liveD
  refine ⟨?_,?_,?_,?_⟩
  · have old : SlotModel.Schedule.owner d.cpu.external = i.val.toUInt32.toBitVec := by
      refine (pre.load (owner_call i)).trans ?_
      refine src.peers.owned.trans ?_
      exact ((by decide +kernel : ∀ u : Fin 16,
        u.val.toUInt32.toBitVec = (SysTransition.slotNum u).setWidth 32) i).symm
    have atU := out.scanOwnerAt mem old
    rw [ite_eq_right ne] at atU
    refine (tailLow.load (owner_call i)).trans (atU.trans ?_)
    exact (by decide +kernel : ∀ u : Fin 16,
      u.val.toUInt32.toBitVec = (SysTransition.slotNum u).setWidth 32) i
  · refine (tailLow.load (mode_call i)).trans (out.callerMode mem ?_)
    exact (pre.load (mode_call i)).trans src.peers.mode
  · have atD : PeerImage d.cpu.external i := imageCall src.peers.active pre
    exact imageCall (FaultDispatch.SurvivorBytes.image sfI atD) tailLow
  · intro s other now
    have pfT := peerCall other tail
    have liveU := pfT.live now
    obtain ⟨nv,liveS⟩ := (out.liveAfter mem s).mp liveU
    have pfD := h.peerFrame s other
    obtain ⟨img,status⟩ := src.peers.peer s other (pfD.live liveS)
    have sf := victimSurvivorScan out mem nv liveS
    exact ⟨(FaultDispatch.SurvivorBytes.image sf (img.carry pfD)).carry pfT,
      (FaultDispatch.SurvivorBytes.status sf (status.frame pfD)).frame pfT⟩

end AtVictim

end Kernel.Proofs.Direct.SlotModel.ProcessKill
