import Kernel.Proofs.EgressRunProgress
import Kernel.Proofs.RunServiceCpuFrameDma
import Kernel.Proofs.DmaRunPollInputs

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Submitted (w : InitialWorld) (s : TraceStates) (o : TraceEvents)
    (j p : Nat) (f : ByteArray) (k : Nat) : Prop where
  pub : Tx.publication KernelLinkMap.pinned pin w s o j p 0 f
  time : j ≤ k
  wire : WireAt (s k).cpu.external p f
  bytes : ∀ t, j ≤ t → t ≤ k → ∀ i : Fin f.size,
    peek (s t).cpu.external (Tx.bufferAddr 0 + bump i.val) = some f[i.val]

def Quarantined (s : TraceStates) (o : TraceEvents) (k : Nat) : Prop :=
  0 < Tx.publishedCount o k → Tx.nicOffline KernelLinkMap.pinned (s k) →
    Tx.nicOffline KernelLinkMap.pinned (s (k+1)) ∧ Tx.txDoorbellWrites (o k) = [] ∧
    Frame (Tx.bufferRange 0).contains (s k).cpu.external (s (k+1)).cpu.external

variable {w : InitialWorld} {s : TraceStates} {o : TraceEvents} {j p k : Nat} {f : ByteArray}
  {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {u : BusCpu} {covered : Nat → Prop}

theorem Submitted.start (pub : Tx.publication KernelLinkMap.pinned pin w s o j p 0 f)
    (back : ∀ i < 16, (peek (s j).cpu.external (Tx.descriptorAtRank p + bump i)).isSome) :
    Submitted w s o j p f j := by
  have wire := WireAt.published pub back
  refine ⟨pub,Nat.le_refl _,wire,?_⟩
  intro t lo hi
  rw [Nat.le_antisymm hi lo]
  exact wire.payload

theorem Submitted.advance (a : Submitted w s o j p f k)
    (next : WireAt (s (k+1)).cpu.external p f) : Submitted w s o j p f (k+1) := by
  refine ⟨a.pub,Nat.le.step a.time,next,?_⟩
  intro t lo hi
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact a.bytes t lo (Nat.le_of_lt_succ lt)
  · exact next.payload

theorem Submitted.cpu (a : Submitted w (traceWith e sig b) (obsWith e sig b) j p f k)
    (step : BusStep e (steppedWith e sig b k) u)
    (keep : RunService.CpuDma e sig k (traceWith e sig b k)) :
    WireAt u.external.ram p f :=
  a.wire.frame ((keep.bus step).mono fun _ hp => DmaRun.input_dma _ (hp.dma a.wire.hi))

theorem Quarantined.step
    (cpu : RunService.CpuDma e sig k (traceWith e sig b k)) (hb : Booted pin w e b)
    (step : BusStep e (steppedWith e sig b k) u)
    (quiet : Tx.txDoorbellWrites (obsWith e sig b k) = [])
    (down : Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b k) →
      Tx.nicOffline KernelLinkMap.pinned (traceWith e sig b (k+1)))
    (targets : let a := steppedWith e sig b k
               DmaRun.ServiceTargets a.nic.cfg a.nic.dev u.external.ram (e.nicInput a.stepNum)) :
    Quarantined (traceWith e sig b) (obsWith e sig b) k := by
  intro _ off
  refine ⟨down off,quiet,?_⟩
  have input : ∀ p, (Tx.bufferRange 0).contains p → DmaRun.InputByte p :=
    fun _ h => DmaRun.buffer_input (id := 0) (by decide) h
  exact ((cpu.bus step).mono fun _ hit => DmaRun.input_dma _ (input _ hit)).trans
    ((DmaRun.inputs_after hb step targets).mono input)

theorem Submitted.authority (a : Submitted w s o j p f k)
    (sent : Emission (Tx.emittedCount o k) p f (o k).txFrames)
    (origin : Tx.txDoorbellWrites (o k) ≠ [] → j = k)
    (held : ∀ t, j ≤ t → covered (t+1) → Quarantined s o t)
    (user : (s k).cpu.CPL = 3 → (o k).txFrames ≠ [] →
      Kernel.Proofs.Checked.Tx.owed KernelLinkMap.pinned s o j k p) :
    Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w s o k covered := by
  constructor
  · intro posted
    obtain rfl := origin posted
    refine ⟨p,0,f,a.pub,?_⟩
    intro t lo cov count off
    exact held t lo cov (by omega) off
  · intro nonempty
    obtain ⟨rank,frames⟩ := sent nonempty
    exact ⟨j,p,0,f,a.time,a.pub,rank.symm,frames,a.bytes,fun h => user h nonempty⟩

theorem Submitted.kernel (a : Submitted w s o j p f k)
    (sent : Emission (Tx.emittedCount o k) p f (o k).txFrames)
    (quiet : Tx.txDoorbellWrites (o k) = []) (priv : (s k).cpu.CPL = 0) :
    Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w s o k covered := by
  refine ⟨fun posted => (posted quiet).elim,?_⟩
  intro nonempty
  obtain ⟨rank,frames⟩ := sent nonempty
  exact ⟨j,p,0,f,a.time,a.pub,rank.symm,frames,a.bytes,
    fun h => absurd (priv.symm.trans h) (by decide)⟩

end Kernel.Proofs.Direct.EgressRun
