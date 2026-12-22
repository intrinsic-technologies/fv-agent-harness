import Kernel.Proofs.EgressRunFlight
import Kernel.Proofs.HighCertSlotWitness
import Kernel.Proofs.HighCopyTransport
import Kernel.Proofs.RunServiceCpuFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j p l : Nat} {f : ByteArray} {r : StepObs} {K : Check}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem CqCpu.logged (cpu : MacLog.Replays e (raiseSignal (sig k) x))
    (log : HighCopy.Logged J (storesAt e (raiseSignal (sig k) x)))
    (safe : ∀ p v, J p v → ¬ CqBytes p) : CqCpu e sig k x := by
  apply RunService.cpu_frame cpu
  intro q v mem hp
  have high : HighCert.Dma q := by
    unfold CqBytes Window at hp
    unfold HighCert.Dma
    omega
  exact safe q v (log.dma mem high) hp

theorem CqCpu.inputs (step : SlotModel.HighCert.Trace D J w e sig k x y r)
    (input : ∀ p v, J p v → DmaRun.InputByte p) : CqCpu e sig k x := by
  apply CqCpu.logged (J := J) step.replays (fun _ _ => step.journal)
  intro p v store hp
  have area := input p v store
  unfold DmaRun.InputByte at area
  unfold CqBytes Window at hp
  omega

def PollStep (e : PlatformEnv) (sig : SignalSchedule) : Check := fun i a b o =>
  a.cpu.CPL = 0 ∧ o.mmioWrites = [] ∧ RunService.CpuDma e sig i a ∧ RegisterStep e sig i a b o

def Authorized (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k l : Nat) : Prop :=
  ∀ t, k ≤ t → t < l → ∀ covered, Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w
    (traceWith e sig b) (obsWith e sig b) t covered

theorem InFlight.through (a : InFlight w e sig b j p f k x) (hb : Booted pin w e b)
    (path : Span e sig K k x l y)
    (checked : ∀ {i c d obs}, K i c d obs → PollStep e sig i c d obs) :
    InFlight w e sig b j p f l y ∧
      x.nic.dev.ctrl.txCompleted ≤ y.nic.dev.ctrl.txCompleted ∧ Authorized w e sig b k l := by
  apply path.fold (fun n z => InFlight w e sig b j p f n z ∧
    x.nic.dev.ctrl.txCompleted ≤ z.nic.dev.ctrl.txCompleted ∧ Authorized w e sig b k n)
    ⟨a,Nat.le_refl _,by intro t lo hi; omega⟩
  rintro i c d obs ⟨before,earlier,prev⟩ edge check
  obtain ⟨priv,empty,cpu,reg⟩ := checked check
  obtain ⟨after,mono,auth,_⟩ := before.edge hb edge priv empty cpu reg
  refine ⟨after,Nat.le_trans earlier mono,?_⟩
  intro t lo hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
  · exact prev t lo lt
  · exact auth

theorem InFlight.afterSample (a : InFlight w e sig b j p f k x) (hb : Booted pin w e b)
    (hit : memLoad x.cpu.external (cqPtr p + 3) 8 &&& 1 ≠ BitVec.ofNat 8 (p / 256 % 2))
    (path : Span e sig K k x l y)
    (checked : ∀ {i c d obs}, K i c d obs → PollStep e sig i c d obs) :
    IdleRank e sig b (p+1) l y ∧ Authorized w e sig b k l ∧
      memLoad y.cpu.external (cqPtr p) 16 = 0 ∧ memLoad y.cpu.external (cqPtr p+2) 8 = 0 ∧
      memLoad y.cpu.external (cqPtr p+4) 16 = 0 := by
  obtain ⟨post,mono,auth⟩ := a.through hb path checked
  have done := (a.poll hit).slot.completed
  have upper := post.phase.bounds.2
  have count : y.nic.dev.ctrl.txCompleted = p+1 := by omega
  exact ⟨post.done count,auth,post.ring.fields count⟩

end Kernel.Proofs.Direct.EgressRun
