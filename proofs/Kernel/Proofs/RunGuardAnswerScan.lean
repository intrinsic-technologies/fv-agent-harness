import Kernel.Proofs.RunGuardAnswerPick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.AnswerReady
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (PeerStatus PeerImage PeerReply PeerState PeerFrame CheckedTick)
open Schedule (Logged ChangeDetail StartDetail)
open SlotModel (KernelChecked)
open SlotModel.Schedule (RunAt roundSlot stateWord skipWord modeAddr scanFirst scanSteps
  SameSlot self_to_restore PeerChanged peer_plan slot_different)
open ProcessRun (field field_load fieldAddr lm)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l d : Nat} {i v : Fin 16} {r addr : Addr}
  {R : PlatformState → Prop} (p : AnswerReady w e sig b R i r k x)
include p

theorem peer (ne : i ≠ v) (run : stateWord x.cpu.external v = 1) :
    PeerImage x.cpu.external v ∧ PeerStatus x.cpu.external v := by
  have live : field x v lm.procStateOff = 1 :=
    UInt32.toBitVec_inj.mp ((field_load x v (off := 688) (by decide)).symm.trans run)
  exact p.peers.peer v (Ne.symm ne) (.inl live)

theorem blocked (ne : i ≠ v) (lt : d < 15) (slot : roundSlot (i.val+1) d = v)
    (skip : ∀ a < d, skipWord x.cpu.external (roundSlot (i.val+1) a))
    (wait : stateWord x.cpu.external v = 2) : BlockedPeer i v d x := by
  have live : field x v lm.procStateOff = 2 :=
    UInt32.toBitVec_inj.mp ((field_load x v (off := 688) (by decide)).symm.trans wait)
  obtain ⟨img,status⟩ := p.peers.peer v (Ne.symm ne) (.inr live)
  cases status with
  | fresh run _ _ _ | saved run _ =>
    have bad : (1 : BitVec 32) = 2 := run.symm.trans wait
    contradiction
  | blocked _ reply retry => exact ⟨ne,lt,slot,skip,wait,img,reply,_,retry.toRetryWords⟩

theorem choice :
    ((∀ v, v ≠ i → skipWord x.cpu.external v) ∧ RunAt (i.val+1) 0 15 i x.cpu.external) ∨
    (∃ v d, BlockedPeer i v d x) ∨
    (∃ v d, i ≠ v ∧ d < 15 ∧ RunAt (i.val+1) 0 d v x.cpu.external) := by
  rcases firstProbe x.cpu.external (i.val+1) 15 with skip | ⟨d,lt,skip,hit⟩
  · have other : ∀ v, v ≠ i → skipWord x.cpu.external v := by
      intro v ne
      obtain ⟨a,lt,rfl⟩ := earlierSlot ne
      exact skip a lt
    exact .inl ⟨other,.self other p.runnable⟩
  have ne : i ≠ roundSlot (i.val+1) d := by
    intro eq
    exact roundSlot.distinct lt (by decide) (i.val+1)
      (eq.symm.trans (roundSlot.last i).symm)
  rcases hit with wait | run
  · exact .inr (.inl ⟨_,d,p.blocked ne lt rfl skip wait⟩)
  · exact .inr (.inr ⟨_,d,ne,lt,Nat.zero_le _,by omega,rfl,fun a _ h => skip a h,run⟩)

theorem sameSlot
    (skip : ∀ v, v ≠ i → skipWord x.cpu.external v) :
    Resume.PlanCost e sig (CheckedTick w e sig b) 228 k x (fun l y =>
      Span e sig (Logged e sig (KernelChecked w e sig)) k x l y ∧ k+228 ≤ l ∧
      SameSlot w e sig i 0x2070b2 l x y) := by
  have plan := self_to_restore (sig := sig) (k := k) p.boot.2.1 p.selected
    (.syscall p.atSchedule) p.active p.peers.owned skip
    p.runnable
  apply plan.history.map
  intro t a c o edge hit
  have start : Logged e sig (StartDetail w e sig) t a c o :=
    ⟨⟨.kernel hit.1.1,hit.1.2⟩,hit.2⟩
  exact ⟨start.startTick b,KeyHandoff.GuardCheck.startup ⟨start.1.1,start.2⟩ edge⟩

theorem change (ne : i ≠ v) (scan : RunAt (i.val+1) 0 d v x.cpu.external) :
    Resume.PlanCost e sig (Logged e sig (ChangeDetail w e sig i)) (scanSteps d + 45) k x
      (fun l y => PeerChanged w e sig i v 0x2070b2 (memLoad x.cpu.external (fieldAddr v 736) 64)
        l x y) := by
  have img := (p.peer ne scan.run).1
  exact peer_plan p.boot.2.1 p.selected (.syscall p.atSchedule)
    (scanFirst.slot p.active) scan p.peers.owned ne
    (by rw [p.active]; exact slot_different ne) p.conditions.mxcsr
    img.fx img.root rfl img.fsLow

theorem changeChecked (ne : i ≠ v) (scan : RunAt (i.val+1) 0 d v x.cpu.external) :
    Resume.PlanCost e sig (CheckedTick w e sig b) (scanSteps d + 45) k x (fun l y =>
      Span e sig (Logged e sig (ChangeDetail w e sig i)) k x l y ∧ k+(scanSteps d+45) ≤ l ∧
      PeerChanged w e sig i v 0x2070b2 (memLoad x.cpu.external (fieldAddr v 736) 64) l x y) :=
  (p.change ne scan).history.map fun _ _ _ _ edge hit =>
    ⟨hit.changeTick b,KeyHandoff.GuardCheck.change hit p.boot.2.1 edge⟩

theorem switched (ne : i ≠ v) (run : stateWord x.cpu.external v = 1)
    (reply : PeerReply x.cpu.external v) (ch : PeerChanged w e sig i v 0x2070b2 addr l x y) :
    PeerState v y := by
  refine ⟨ch.atRestore.owned,(ch.mode v).trans reply.mode,
    (p.peer ne run).1.carry (.change ch (Ne.symm ne)),?_⟩
  intro u _ live
  by_cases other : u = i
  · subst u
    exact ⟨p.peers.active.change ch,.saved ((ch.state i).trans p.runnable) (p.reply.frame (ch.held i))⟩
  have fr := PeerFrame.change ch other
  obtain ⟨img,st⟩ := p.peers.peer u other (fr.live live)
  exact ⟨img.carry fr,st.frame fr⟩

end Kernel.Proofs.Direct.RunGuardCold.AnswerReady
