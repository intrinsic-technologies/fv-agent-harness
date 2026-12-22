import Kernel.Proofs.NicBarAckResult

namespace Kernel.Proofs.Direct.NicBar.Ack
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement
open Drain (Saved word)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def Confirmed (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start h i : Nat) : Prop :=
  ∃ u c a p, u < c ∧ c < a ∧ a < i ∧
    LinkThrough (traceWith e sig b) (obsWith e sig b) start u p h ∧
    Consumed (traceWith e sig b) c p ∧ Acknowledged (traceWith e sig b) (obsWith e sig b) a h

structure Settled (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start h : Nat) (up : Bool) (i : Nat) (x : PlatformState)
    : Prop extends Saved e sig b start h up i x where
  paid : x.nic.dev.ctrl.credits = h+16
  confirmed : word x = 1 → Confirmed e sig b start h i

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {exit : Addr} {head : Fin 32} {dst : BitVec 3} {start h q i j k d : Nat}
  {up level : Bool} {b x y z : PlatformState}

theorem Confirmed.later (h₀ : Confirmed e sig b start h i) (le : i ≤ j) :
    Confirmed e sig b start h j := by
  obtain ⟨u,c,a,p,uc,ca,ai,link,store,ack⟩ := h₀
  exact ⟨u,c,a,p,uc,ca,Nat.lt_of_lt_of_le ai le,link,store,ack⟩

theorem Settled.zero (base : Saved e sig b start 0 false i x)
    (paid : x.nic.dev.ctrl.credits = 16) : Settled e sig b start 0 false i x := by
  refine ⟨base,paid,?_⟩
  intro hit
  obtain ⟨_,_,_,_,_,link,_⟩ := base.seen hit
  exact (Nat.not_lt_zero _ link.consumed).elim

theorem Settled.transfer (a : Settled e sig b start h up i x)
    (next : Saved e sig b start h up j y) (le : i ≤ j)
    (paid : y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) : Settled e sig b start h up j y :=
  ⟨next,paid.trans a.paid,fun hit =>
    (a.confirmed ((a.toSaved.sameWord next).symm.trans hit)).later le⟩

variable [Kernel.Proofs.NetworkConfig]

theorem Settled.quiet (a : Settled e sig b start h up i x) (run : GroupSpan w e sig i x j y) :
    Settled e sig b start h up j y :=
  a.transfer (a.toSaved.quiet run) (run.path.fold (fun t _ => i ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)) (a.state.throughQuiet run.path).2

theorem Complete.settled (out : Complete w e sig b start exit head dst h q level k z j y)
    (prev : Settled e sig b start h up i x)
    (scan : Saved e sig b start q level k z) (le : i ≤ k)
    (same : h = q → word z = word x) (ok : z.cpu.GPR[2] = 2) :
    Settled e sig b start q level j y := by
  refine ⟨out.saved,out.credits ok,?_⟩
  intro hit
  have one : word z = 1 := (outside_word out.ready.cpu.world out.frame).symm.trans hit
  by_cases idle : h = q
  · have old := prev.confirmed ((same idle).symm.trans one)
    rw [idle] at old
    exact old.later (out.writes.fold (fun t _ => i ≤ t) le
      (fun _ _ _ _ before _ _ => Nat.le_succ_of_le before))
  obtain ⟨a,ka,rfl,ack⟩ := out.ack ok idle
  obtain ⟨u,c,p,uc,ck,link,consume⟩ := scan.seen one
  exact ⟨u,c,a,p,uc,Nat.lt_of_lt_of_le ck ka,Nat.lt_succ_self _,link,consume,ack⟩

end Kernel.Proofs.Direct.NicBar.Ack
