import Harness.Proofs.CopySite
import Harness.Proofs.PipeTransferOccurrence

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}
variable {len : Nat}
open Low (High Cell callee Called AtCall readTarget writeTarget)
variable {proc src dst ret sp high : Word}

structure ReadCall (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends ReadEntry r k n root d len where
  room : Cell (r.state (k+n)).cpu.external (reg (stage r (k+n)) 4 - 8)

structure ReadCallOK (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe)
    (high : Word) (len : Nat) : Prop where
  event : Consumed r k n t root d len
  frame : Kept r (k+n) (k+(t+1))
  occurred : Occurs r k n t (.take d ((current r k n d).peek len))
  copied : HoldsBytes (r.state (k+(t+1))).cpu.external high ((current r k n d).peek len)

structure CopyFault (r : KernelRun) (k n t : Nat) (root q : Word) (d : Pipe) : Prop where
  strict : n < t
  wait : Waits r k n t
  next : Window r k t d
  dest : Reached r (k+t) root q
  frame : Kept r (k+n) (k+t)
  status : reg (stage r (k+t)) 0 = 0xfffffffffffffff2

theorem Staged.readCall (a : Staged r k n t root d len) (s : ReadCall r k n root d len)
    (o : Ordinary r)
    (copy : AtCall r (k+t+5) root 0x205b90 0x202643 (reg (stage r (k+n)) 4 - 8)
      (reg (stage r (k+n)) 15) (reg (stage r (k+n)) 14) 0x629980 (num len) →
      ToReturn r (k+t+5) (k+u) root (reg (stage r (k+n)) 4 - 8) high len) :
    (reg (stage r (k+u)) 0 = 0 → ReadCallOK r k n (u+3+4) root d high len) ∧
    (reg (stage r (k+u)) 0 ≠ 0 → CopyFault r k n (u+3) root 0x202686 d) := by
  have sp := a.fixed 4 (by decide) (by decide) (by decide) (by decide)
  have cap := Nat.le_trans s.ready s.bound
  have room := a.frame.cell s.room
  rw [←sp] at room
  have run := copyToSite (l := k+u) (high := high) o a.dest room cap (by
    rw [sp,a.count,a.fixed 14 (by decide) (by decide) (by decide) (by decide),
      a.fixed 15 (by decide) (by decide) (by decide) (by decide)]
    exact copy)
  obtain ⟨back,gap,le,moved⟩ := run
  have window := a.toWindow.over (t := u+3) gap
  have kept : Kept r (k+n) (k+(u+3)) :=
    (Kept.ofIntact ⟨a.frame,sp⟩ (roomBound s.room)).trans back.toKept
  have wait := a.prior.trans (Over.wait (t := u+3) gap a.frames)
  constructor
  · intro ok
    obtain ⟨copyGap,mem⟩ := moved ok
    obtain ⟨event,_⟩ := a.join (u := u+3) s.toReadEntry o copyGap
    have op : ReadCopied r k (u+3) root d len :=
      ⟨window,Nat.le_trans s.ready (Nat.le_of_eq ((gap.frame.used d).trans a.used).symm),
        copyGap.dest,copyGap.count.trans a.count,copyGap.addr.trans a.addr⟩
    have intact := op.intact o
    rw [a.bytes] at mem
    refine ⟨event,kept.trans (.ofIntact intact ?_),
      .ofEnd event.prior event.loss.frames event.loss.incoming event.quiet,mem.move intact.high.ram⟩
    rw [kept.ptr]
    exact roomBound s.room
  · intro fail
    have h := back.dest
    rw [readTarget,decide_eq_true fail,ite_eq_left rfl] at h
    have := a.prior.order
    exact ⟨by omega,wait,window,h,kept,back.fault⟩

theorem ReadCall.execute (s : ReadCall r k n root d len) (o : Ordinary r)
    (copy : Staged r k n (n+4+7*len) root d len →
      AtCall r (k+(n+4+7*len)+5) root 0x205b90 0x202643 (reg (stage r (k+n)) 4 - 8)
        (reg (stage r (k+n)) 15) (reg (stage r (k+n)) 14) 0x629980 (num len) →
      ToReturn r (k+(n+4+7*len)+5) (k+u) root (reg (stage r (k+n)) 4 - 8) high len) :
    (reg (stage r (k+u)) 0 = 0 → ReadCallOK r k n (u+7) root d high len) ∧
    (reg (stage r (k+u)) 0 ≠ 0 → CopyFault r k n (u+3) root 0x202686 d) :=
  let ready := s.staged o
  ready.readCall s o (copy ready)

end JobChannel.HTTPS.Agent.Pipes
