import Kernel.Proofs.AssemblyDeferredService
import Kernel.Proofs.NicBarNetTxSentAt
import Kernel.Proofs.RunServiceRetire

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DeferredTx
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open SlotModel.NetRow (SentAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {i : Ena.Input}
  {d : Ena.Device} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {k : Nat} {v : Fin 16}

theorem userOrigin (hb : Booted pin w e b)
    (boundary : RunService.UserBoundary w e sig b k (traceWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (ret : UserRun.Attempt w e sig k (traceWith e sig b k) v) :
    let x := traceWith e sig b k
    Origin x.nic.cfg x.nic.dev x.cpu.external (obsWith e sig b k).txFrames := by
  have sched : RunService.Scheduled e sig b k (traceWith e sig b k) := by
    cases boundary with
    | unused h => exact h.toScheduled
    | between h => exact h.toScheduled
    | teardown h _ => exact h.toScheduled
  obtain ⟨history,debt,hw⟩ := boundary.facts
  let x := traceWith e sig b k
  let u := steppedWith e sig b k
  have nic : u.nic = x.nic := (raised_fields (sig k) x).1
  have ram : u.cpu.external = x.cpu.external := (raised_fields (sig k) x).2.2.2.2.1
  obtain ⟨t,bus,_⟩ := retired_iff.mp edge
  have fr : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) u.cpu.external t.external.ram := by
    rw [ram]
    exact (ret.retired bus).writes.nic
  have eq := ((DmaRun.locality_at hb sig k u.cpu.external).retired fr).symm
  obtain ⟨_,out,_⟩ := next_trace (b₀ := b) (sig := sig) (k := k) bus.retire
  have frames : (obsWith e sig b k).txFrames = (RunSecurity.service e u u.cpu.external).tx := by
    rw [out]
    exact congrArg RunSecurity.ServiceResult.tx eq
  have result := atService e u (DmaRun.config hb sig k).1 sched.raised
    (by rw [nic]; exact history.read) (by rw [nic]; exact history.muted)
    history.admin.origin.waiting (by rw [nic,ram]; exact hw) (debt.raised (sig k)).readsTx
  rw [← frames,nic,ram] at result
  exact result

variable {tr : TraceStates} {ev : TraceEvents}

def Retained (w : InitialWorld) (tr : TraceStates) (ev : TraceEvents) (k : Nat) : Prop :=
  ∀ j p f, j < k → Tx.publication KernelLinkMap.pinned pin w tr ev j p 0 f →
    Tx.publishedCount ev k = p+1 → Tx.emittedCount ev k ≤ p →
    EgressRun.Submitted w tr ev j p f k

theorem Retained.empty (eq : Tx.publishedCount ev k ≤ Tx.emittedCount ev k) :
    Retained w tr ev k := by
  intro j p f _ _ count debt
  omega

theorem Retained.preserve (old : Retained w tr ev k)
    (no : Tx.txDoorbellWrites (ev k) = [])
    (fr : ∀ p n, n ≤ 1514 → Tx.publishedCount ev k = p+1 → Tx.emittedCount ev k ≤ p →
      Frame (EgressRun.Input p n) (tr k).cpu.external (tr (k+1)).cpu.external) :
    Retained w tr ev (k+1) := by
  intro j p f before pub last due
  rw [EgressRun.published_succ,no,List.length_nil,Nat.add_zero] at last
  rw [EgressRun.emitted_succ] at due
  have prev : Tx.emittedCount ev k ≤ p := by omega
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with earlier | rfl
  · have a := old j p f earlier pub last prev
    exact a.advance (a.wire.frame (fr p f.size a.wire.hi last prev))
  · have bell := pub.2.2.2.2.1
    rw [no] at bell
    contradiction

theorem Retained.sent (held : Retained w (traceWith e sig b) (obsWith e sig b) k)
    (hb : Booted pin w e b)
    (boundary : RunService.UserBoundary w e sig b k (traceWith e sig b k))
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (ret : UserRun.Attempt w e sig k (traceWith e sig b k) v) : SentAt w e sig b k := by
  intro nonempty
  rcases userOrigin hb boundary edge ret with no | ⟨p,id,f,origin,frames⟩
  · exact (nonempty no).elim
  obtain ⟨j,owed,pub⟩ := boundary.facts.2.1.unfetched origin
  have zero : id = 0 := pub.2.2.2.2.2.1
  subst id
  have rank := owed.2.2.2.1
  exact ⟨j,p,f,held j p f owed.1 pub owed.2.2.1 (Nat.le_of_eq rank),
    rank.symm,frames,fun _ => owed⟩

end Kernel.Proofs.Direct.NetRun.DeferredTx
