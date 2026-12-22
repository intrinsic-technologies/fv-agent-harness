import Harness.Proofs.ForkBorn

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open _root_.JobChannel.HTTPS.Agent.Low.Dispatch (procAddr_val)
open _root_.JobChannel.HTTPS.Agent.Pipes (small_add Stationary)
variable {root ret sp : Word} {r : KernelRun} {k l : Nat} {P : Word → Prop}
variable {m m' : Ram} {slot : Fin 16}
open ForkBytes Dispatch
open Sched (M R)
variable {a b p q x y : Word} {i j n u : Nat} {src dst : Fin 16}

structure ForkFacts (r : KernelRun) (k : Nat) (root : Word) (src : Fin 16) : Prop where
  live : LiveTables (M r k)
  bank : Sched.Bank r k
  hardware : Sched.Hardware r
  valid : FdValidTable (M r k) src
  inode : InodeCell (M r k) (refsAddr (M r k) src)
  ready : ∀ dst, FirstFree (M r k) dst → CopyReady r k root dst src

def ForkWrites (m : Ram) (sp : Word) (src : Fin 16) (z : Word) :=
  SaveMask sp src z ∨ ∃ dst : Fin 16, 3 ≤ dst.val ∧ dst ≠ src ∧
    (CopyWrites sp dst z ∨ NewMask sp dst (refsAddr m src) z)

def ForkError (m : Ram) (src : Fin 16) (v : Word) : Prop :=
  (canFork m src = 0 ∧ v = 0xffffffffffffffff) ∨
  (canFork m src ≠ 0 ∧
    ((0x7ffffffe < (nextPid m).toNat ∧ v = 0xfffffffffffffff5) ∨
     ((nextPid m).toNat ≤ 0x7ffffffe ∧
       ((BusyUntil m 16 ∧ v = 0xfffffffffffffff5) ∨
        (∃ dst, FirstFree m dst ∧ ImageTooLarge m dst src ∧ v = 0xfffffffffffffff4)))))

def ForkOutcome (m m' : Ram) (src : Fin 16) (v : Word) : Prop :=
  (ForkError m src v ∧ SameFds m m' ∧ SameAuthority m m') ∨
    (∃ dst, ForkChild m m' dst src ∧ v = (nextPid m).setWidth 64)

theorem ForkOutcome.confined (h : ForkOutcome m m' src x) (conf : ConfinedFds m) : ConfinedFds m' := by
  rcases h with ⟨_,fd,_⟩|⟨_,child,_⟩
  · exact fd.preserve conf
  · exact (child.record.fds.clean conf).2

theorem ForkOutcome.authority (h : ForkOutcome m m' src x) (auth : AuthorityConfined m) : AuthorityConfined m' := by
  rcases h with ⟨_,_,same⟩|⟨_,child,_⟩
  · exact same.preserve auth
  · exact child.authority auth

theorem forkFailed (res : SyscallResult r k l root ret sp x (SaveMask sp src))
    (err : ForkError (M r k) src x) :
    SyscallResult r k l root ret sp x (ForkWrites (M r k) sp src) ∧ ForkOutcome (M r k) (M r l) src x := by
  refine ⟨⟨res.dest,res.rsp,res.rax,res.callee,res.flow.allow fun _ => Or.inl⟩,
    .inl ⟨err,sameFds_of_flow res.flow ?_,sameAuthority_of_flow res.flow ?_⟩⟩
  all_goals intro s z hz; unfold SaveMask StackPart ProcRange at *; omega

theorem stackFailed (res : SyscallResult r k l root ret sp x (StackPart sp))
    (err : ForkError (M r k) src x) :
    SyscallResult r k l root ret sp x (ForkWrites (M r k) sp src) ∧ ForkOutcome (M r k) (M r l) src x :=
  forkFailed ⟨res.dest,res.rsp,res.rax,res.callee,res.flow.allow fun _ => Or.inl⟩ err

structure ForkStack (r : KernelRun) (k l : Nat) (sp ret : Word) : Prop where
  words : Words (M r l) (forkBase sp) (forkWords r k ret)
  le : (forkBase sp).toNat ≤ sp.toNat
  hi : sp.toNat ≤ 0x1600000
  low : ret.toNat < 2^32

theorem ForkStack.move (s : ForkStack r k l sp ret) (fl : Flow r l u P)
    (off : ∀ z, P z → 0x1200000 ≤ z.toNat → z.toNat < 0x1600000 → z.toNat < (forkSP sp).toNat) :
    ForkStack r k u sp ret := by
  refine ⟨s.words.above (eqTop fl ?_),s.le,s.hi,s.low⟩
  intro z lo hi hit
  exact Nat.not_lt.mpr lo (off z hit (Nat.le_trans s.words.first.lo lo) hi)

theorem ForkStack.finish (s : ForkStack r k l sp ret) (o : Ordinary r) (h : Reached r l root 0x2015cb)
    (ptr : reg (stage r l) 4 = forkSP sp) (r13 : reg (stage r l) 13 = reg (stage r k) 13)
    (ax : reg (stage r l) 0 = a) (fl : Flow r k l P) :
    SyscallResult r k (l+6) root ret sp a P ∧ Still r l (l+6) := by
  obtain ⟨d,p,v,regs,st⟩ := forkLeave o h ptr s.words s.low r13
  exact ⟨⟨d,p,v.trans ax,regs,fl.trans (.plain st)⟩,st⟩

theorem ForkStack.save (s : ForkStack r k l sp ret) (fl : Flow r l u (SaveMask (forkSP sp) src)) :
    ForkStack r k u sp ret :=
  s.move fl (by intro z hz lo hi; unfold SaveMask StackPart ProcRange at hz; omega)

theorem ForkStack.copy (s : ForkStack r k l sp ret) (fl : Flow r l u (CopyWrites (forkSP sp) dst)) :
    ForkStack r k u sp ret := s.move fl (by
  intro z hz lo hi; rcases hz with hit|hit
  · have := scratchRange hit; omega
  · unfold ProcRange at hit; omega)

theorem ForkStack.new (s : ForkStack r k l sp ret) (fl : Flow r l u (NewMask (forkSP sp) dst a))
    (hi : a.toNat + 4 ≤ 0x1200000) : ForkStack r k u sp ret :=
  s.move fl (by intro z hz lo _; have := newRange hi hz; omega)

theorem stackSmall (s : ForkStack r k l sp ret) : (forkSP sp).toNat ≤ sp.toNat := s.le

theorem forkEmpty (o : Ordinary r) (h : Reached r l root 0x2015cb) (s : ForkStack r k l sp ret)
    (ptr : reg (stage r l) 4 = forkSP sp) (r13 : reg (stage r l) 13 = reg (stage r k) 13)
    (ax : reg (stage r l) 0 = 0xfffffffffffffff5) (fl : Flow r k l (StackPart sp))
    (ok : canFork (M r k) src ≠ 0) (pid : (nextPid (M r k)).toNat ≤ 0x7ffffffe)
    (full : BusyUntil (M r k) 16) :
    SyscallResult r k (l+6) root ret sp 0xfffffffffffffff5 (ForkWrites (M r k) sp src) ∧
    ForkOutcome (M r k) (M r (l+6)) src 0xfffffffffffffff5 :=
  stackFailed (s.finish o h ptr r13 ax fl).1 (.inr ⟨ok,.inr ⟨pid,.inl ⟨full,rfl⟩⟩⟩)

end Channel
end JobChannel.HTTPS.Agent.Low
