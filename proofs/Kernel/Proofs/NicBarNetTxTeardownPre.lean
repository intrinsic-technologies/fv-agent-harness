import Kernel.Proofs.NicBarNetTxTeardownFlagTick
import Kernel.Proofs.VisitTxSendFlightLeaf
import Kernel.Proofs.NicBarNetTxStopLeaf

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit (PhysicalTick VisitInvariant Widen PassiveBytes)
open Direct.EgressRun (InFlight)
open Kernel.Proofs.Registry.PC.Avoid.TxFlag (stopped FlagTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c y : PlatformState} {i j k l k0 t p n : Nat} {f : ByteArray} {o : StepObs}
  {x : View} {Q : View → Prop}

def QuietTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => RxLeaf w e sig k a c o ∨ FlagStore w e sig k a c o

theorem QuietTick.kernel (s : QuietTick w e sig k a c o) : SlotModel.KernelChecked w e sig k a c o :=
  s.elim (fun leaf => leaf.1.1.kernel) (fun flag => flag.1)

theorem QuietTick.tick (s : QuietTick w e sig k a c o) : Tick w e sig k a c o :=
  s.elim .inl (fun flag => .inr (.inl flag))

structure Pre (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (j : Nat) (a : PlatformState) (k : Nat) (c : PlatformState) (t p : Nat) (f : ByteArray)
    (l : Nat) (y : PlatformState) : Prop where
  live : LiveCall w e sig b j l y
  flight : InFlight w e sig b t p f l y
  path : Span e sig (QuietTick w e sig) k c l y
  answer : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) l y
  ready : Ready w e y
  state : KernelState y
  keptA : Kept a y
  dataA : DataKept a y
  keptC : Kept c y

theorem Pre.order (r : Pre w e sig b j a k c t p f l y) : k ≤ l :=
  r.path.fold (fun n _ => k ≤ n) (Nat.le_refl k) fun _ _ _ _ prior _ _ => Nat.le.step prior

theorem Pre.leaf (r : Pre w e sig b j a k c t p f l y) (handler : KernelHandler w e sig)
    (cert : Registry.PC.PhysicalJournal.Cert n (view y) Q) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n l y (fun l' y' =>
      Pre w e sig b j a k c t p f l' y' ∧ ∃ z, Q z ∧ Matches z (view y')) := by
  refine (r.live.followFlight r.flight handler r.ready r.state cert).weaken ?_
  rintro l' y' ⟨live,flight,path,ans,rd,kd,kp,dk,z,hz,mz⟩
  exact ⟨⟨live,flight,r.path.trans (path.map fun _ _ _ _ _ s => .inl s),r.answer.trans ans,
    rd,kd,r.keptA.trans kp,r.dataA.trans dk,r.keptC.trans kp⟩,z,hz,mz⟩

theorem Pre.flag (r : Pre w e sig b j a k c t p f l y) (handler : KernelHandler w e sig)
    (pc : x.pc = 0x209426) (mt : Matches x (view y))
    (adopted : EgressRun.Adopted w e sig b k0) (le : k0 ≤ l) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) 1 l y (fun l' y' =>
      Pre w e sig b j a k c t p f l' y' ∧ Tx.nicOffline FsRun.lm y' ∧
        Matches (stopped x) (view y')) := by
  have hw := r.live.cut.boot.1
  have plan := Registry.PC.Avoid.TxFlag.followFlag (i := l) handler r.ready r.state pc mt
  refine (plan.history.mapState
    (H := fun k' c' => LiveCall w e sig b j k' c' ∧ InFlight w e sig b t p f k' c' ∧ k0 ≤ k')
    ⟨r.live,r.flight,le⟩ fun edge s old => ?_).weaken ?_
  · rcases s with leaf | flag
    · obtain ⟨tick,live,post⟩ := old.1.flightLeaf old.2.1 edge leaf
      exact ⟨tick,live,post,Nat.le_succ_of_le old.2.2⟩
    · obtain ⟨tick,live,post⟩ := LiveCall.flightFlag old.1 old.2.1 edge flag adopted old.2.2
      exact ⟨tick,live,post,Nat.le_succ_of_le old.2.2⟩
  rintro l' y' ⟨⟨path,_,rd,kd,kp,dk,_,my⟩,live,post,_⟩
  refine ⟨⟨live,post,r.path.trans (path.map fun _ _ _ _ _ s => ?_),
    r.answer.trans (path.map fun _ _ _ _ edge s => ?_),rd,kd,r.keptA.trans kp,r.dataA.trans dk,
    r.keptC.trans kp⟩,stopped_off my,my⟩
  · exact s.elim (fun leaf => .inl leaf) (fun flag => .inr flag.1)
  · exact s.elim (fun leaf => (RxTrack.ordinary hw edge (rxLeafOrdinary leaf)).answer) flagAnswer

omit [Kernel.Proofs.NetworkConfig] in
theorem runSavedFrame {r : Regs} {m m' : Ram} (h : NetRun.Stop.RunSaved r m)
    (fr : Frame Inputs m m') : NetRun.Stop.RunSaved r m' :=
  ⟨(fr.load (n := 64) ((Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input)).trans h.bx,
    (fr.load (n := 64) ((Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input)).trans h.bp,
    (fr.load (n := 64) ((Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.stack8 (by decide) (by decide)).mono fun _ => Workspace.input)).trans h.ret⟩

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Teardown
