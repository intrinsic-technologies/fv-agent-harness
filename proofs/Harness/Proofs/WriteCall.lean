import Harness.Proofs.ReadCall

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

theorem FromReturn.window (h : FromReturn r (k+n) (k+t) root sp high len)
    (a : Window r k n d) :
    Waits r k n t ∧ Window r k t d ∧
    (slot r k t d).buffer.used = (slot r k n d).buffer.used := by
  have le : n ≤ t := Nat.le_of_add_le_add_left h.order
  have walk (i : Nat) (lo : n ≤ i) (hi : i ≤ t) :
      Waits r k n i ∧
      (slot r k i d).buffer.head = (slot r k n d).buffer.head ∧
      (slot r k i d).buffer.used = (slot r k n d).buffer.used := by
    induction lo with
    | refl => exact ⟨.refl a.frames,rfl,rfl⟩
    | @step j lj ih =>
      obtain ⟨prev,head,used⟩ := ih (by omega)
      have stay := h.stable (k+j) (Nat.add_le_add_left prev.order k) (by omega)
      have bd := baseLow d
      have p := headVal d
      exact ⟨prev.add (.of_all prev.frames stay.all) (h.quiet _ (Nat.add_le_add_left prev.order k) (by omega)),
        (congrArg UInt32.toNat (stay.word (p := base d+12) (by omega))).trans head,
        (stay.all d).used.trans used⟩
  obtain ⟨wait,head,used⟩ := walk t le (Nat.le_refl _)
  refine ⟨wait,⟨wait.frames,wait.live a.live,a.sync.move wait head,?_⟩,used⟩
  intro x hx
  have bd := baseLow d
  apply h.present x _ (a.area x hx)
  unfold Region chunkMax at hx
  omega

structure WriteCall (r : KernelRun) (k n : Nat) (root : Word) (d : Pipe) (len : Nat) : Prop
    extends Window r k n d where
  space : (slot r k n d).buffer.used + len ≤ chunkMax
  pos : 0 < len
  dest : Reached r (k+n) root 0x202856
  count : reg (stage r (k+n)) 3 = num len
  ring : reg (stage r (k+n)) 14 = stride d
  room : Cell (r.state (k+n)).cpu.external (reg (stage r (k+n)) 4 - 8)

structure WriteCallOK (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe)
    (high : Word) (len : Nat) : Prop where
  dest : Reached r (k+(t+1)) root 0x2028b6
  count : reg (stage r (k+(t+1))) 3 = num len
  frame : Kept r (k+n) (k+(t+1))
  next : Window r k (t+1) d
  used : (slot r k (t+1) d).buffer.used = (slot r k n d).buffer.used + len
  preserved : Upper r (k+n) (k+(t+1))
  source : HoldsBytes (r.state (k+n)).cpu.external high (written r k t d)
  size : (written r k t d).length = len
  occurred : Occurs r k n t (.send d (written r k t d))

theorem WriteCallOK.same (h : WriteCallOK r k n t root d high len)
    (src : HoldsBytes (r.state (k+n)).cpu.external high data) (size : data.length = len) :
    written r k t d = data := h.source.unique src (h.size.trans size.symm)

structure WriteFault (r : KernelRun) (k n t : Nat) (root : Word) (d : Pipe) : Prop
    extends CopyFault r k n t root 0x2028b9 d where
  preserved : Upper r (k+n) (k+t)

theorem WriteCall.execute (s : WriteCall r k n root d len) (o : Ordinary r)
    (copy : AtCall r (k+n+3) root 0x205970 0x202863 (reg (stage r (k+n)) 4 - 8)
        (reg (stage r (k+n)) 7) 0x629980 (reg (stage r (k+n)) 2) (num len) →
      FromReturn r (k+n+3) (k+u) root (reg (stage r (k+n)) 4 - 8) high len) :
    (reg (stage r (k+u)) 0 = 0 →
      WriteCallOK r k n (u+4+6+7*len+1) root d high len) ∧
    (reg (stage r (k+u)) 0 ≠ 0 → WriteFault r k n (u+4) root d) := by
  have a := Low.fromCall o s.dest s.room
  have cap := Nat.le_trans (Nat.le_add_left _ _) s.space
  obtain ⟨back,body,st,bytes⟩ :=
    copyFromSite (l := k+u) (high := high) o s.dest s.room cap (by rw [s.count]; exact copy)
  have preserved : Upper r (k+n) (k+(u+4)) := fun j hj =>
    back.saved j ((by decide +kernel : ∀ j : BitVec 5, upper j → callee j) j hj)
  have first := a.over.wait (t := n+3) s.frames
  obtain ⟨middle,b,used⟩ := FromReturn.window (n := n+3) body (s.toWindow.over a.over)
  have tail := Over.plain st
  have ready := b.over (t := u+4) tail
  have wait := (first.trans middle).trans (tail.wait (t := u+4) b.frames)
  have count : (slot r k (u+4) d).buffer.used = (slot r k n d).buffer.used :=
    (tail.frame.used d).trans (used.trans (a.over.frame.used d))
  constructor
  · intro ok
    have dest := back.dest
    rw [ok,show writeTarget 0 = 0x202872 by decide] at dest
    have input : WriteReady r k (u+4) root d len :=
      ⟨ready,by rw [count]; exact s.space,s.pos,dest,
       (back.saved 3 (by decide)).trans s.count,(back.saved 14 (by decide)).trans s.ring⟩
    have pub := input.complete o
    have event := Occurs.ofEnd (wait.trans pub.prior) pub.gain.frames pub.gain.outgoing pub.quiet
    refine ⟨pub.dest,pub.count,back.toKept.trans (.ofIntact pub.frame ?_),pub.next ready.sync,
      pub.used.trans (congrArg (·+len) count),preserved.trans pub.preserved,?_,?_,?_⟩
    · rw [back.ptr]
      exact roomBound s.room
    · rw [pub.gain.write_eq]; exact bytes ok
    · rw [pub.gain.write_eq,block_size]
    · rw [pub.gain.write_eq]; exact event
  · intro fail
    have dest := back.dest
    rw [writeTarget,decide_eq_true fail,ite_eq_left rfl] at dest
    have := body.order
    exact ⟨⟨by omega,wait,ready,dest,back.toKept,back.fault⟩,preserved⟩

end JobChannel.HTTPS.Agent.Pipes
