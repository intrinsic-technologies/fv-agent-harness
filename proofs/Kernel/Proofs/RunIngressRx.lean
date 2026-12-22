import Kernel.Proofs.Lockstep
import Kernel.Proofs.Checked.LiveRxByte

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Generation where
  time : Nat
  pos : Nat
  id : Nat
  value : UInt8

def Delivered (accept : ByteArray → Bool) (k : Nat) (o : StepObs) (a : Addr)
    (g : Generation) : Prop :=
  g.time = k ∧ (∃ f ∈ o.rxFrames, accept f = true) ∧
    ⟨.payload g.pos g.id, a, g.value⟩ ∈ o.deviceJournal

structure Live (accept : ByteArray → Bool) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (a : Addr) (g : Generation) : Prop where
  past : g.time < k
  delivery : Delivered accept g.time (obsWith e sig b g.time) a g
  committed : ∀ u, g.time < u → u ≤ k → ¬ RxBufferPosted (traceWith e sig b u).nic g.id
  middle : ∀ j, g.time < j → j < k → ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (steppedWith e sig b j) g.id

variable {accept : ByteArray → Bool} {e : PlatformEnv} {sig : SignalSchedule}
variable {b x y : PlatformState} {k j : Nat} {o : StepObs} {a : Addr} {g : Generation}

theorem live_iff : Kernel.Proofs.Checked.LiveAcceptedRxByte accept e sig b k a ↔ ∃ g, Live accept e sig b k a g := by
  constructor
  · rintro ⟨t,ht,acc,pos,id,v,mem,ends,mids⟩
    refine ⟨⟨t,pos,id,v⟩,ht,⟨rfl,acc,mem⟩,ends,?_⟩
    rintro j hj hj' ⟨nic,eq,posted⟩
    exact mids j hj hj' nic eq posted
  · rintro ⟨g,h⟩
    exact ⟨g.time,h.past,h.delivery.2.1,g.pos,g.id,g.value,h.delivery.2.2,h.committed,
      fun j hj hj' nic eq posted => h.middle j hj hj' ⟨nic,eq,posted⟩⟩

theorem Live.cut (h : Live accept e sig b k a g) (lo : g.time < j) (hi : j ≤ k) :
    Live accept e sig b j a g :=
  ⟨lo,h.delivery,fun u hu hu' => h.committed u hu (Nat.le_trans hu' hi),
    fun i hi' hi'' => h.middle i hi' (Nat.lt_of_lt_of_le hi'' hi)⟩

theorem live_edge (cov : CoveredPrefix e sig b k) (atK : traceWith e sig b k = x)
    (step : Edge e sig k x y o) :
    Live accept e sig b (k+1) a g ↔
      ¬ RxBufferPosted y.nic g.id ∧
      (Delivered accept k o a g ∨
        (Live accept e sig b k a g ∧ ¬ Kernel.Proofs.Checked.RxBufferPostedMidStep e (raiseSignal (sig k) x) g.id)) := by
  subst x
  obtain ⟨_,next,obs⟩ := step.actual rfl cov
  constructor
  · intro h
    have endFree := h.committed (k+1) h.past (Nat.le_refl _)
    rw [next] at endFree
    refine ⟨endFree,?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h.past) with before | now
    · exact .inr ⟨h.cut before (Nat.le_succ k),h.middle k before (Nat.lt_succ_self _)⟩
    · have hd := h.delivery
      rw [now,obs] at hd
      exact .inl hd
  · rintro ⟨endFree,fresh | ⟨prev,midFree⟩⟩
    · have now := fresh.1
      refine ⟨by omega,?_,?_,?_⟩
      · rw [now,obs]
        exact fresh
      · intro u lo hi
        rw [show u = k+1 by omega,next]
        exact endFree
      · intro i lo hi
        omega
    · refine ⟨Nat.lt_succ_of_lt prev.past,prev.delivery,?_,?_⟩
      · intro u lo hi
        rcases Nat.lt_or_eq_of_le hi with h | rfl
        · exact prev.committed u lo (Nat.le_of_lt_succ h)
        · rw [next]
          exact endFree
      · intro j lo hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact prev.middle j lo h
        · exact midFree

theorem posted_iff {t : BusCpu} (h : BusStep e x t) (id : Nat) :
    Kernel.Proofs.Checked.RxBufferPostedMidStep e x id ↔
      RxBufferPosted (x.nic.checkedAfterInstruction t.external.ram (e.nicInput x.stepNum)).nic id := by
  unfold Kernel.Proofs.Checked.RxBufferPostedMidStep Kernel.Proofs.Checked.postIoNic
  rw [h.ram]
  constructor
  · rintro ⟨n,eq,hp⟩
    have he : (x.nic.checkedAfterInstruction t.external.ram (e.nicInput x.stepNum)).nic = n :=
      Option.some.inj eq
    rw [he]
    exact hp
  · exact fun hp => ⟨_,rfl,hp⟩

def Written (o : StepObs) (a : Addr) : Prop :=
  ∃ d ∈ o.deviceJournal, d.addr = a

end Kernel.Proofs.Direct.RunIngress
