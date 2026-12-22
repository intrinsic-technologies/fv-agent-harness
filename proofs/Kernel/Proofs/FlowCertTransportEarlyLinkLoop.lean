import Kernel.Proofs.FlowCertTransportEarlyEmpty
import Kernel.Proofs.NicBarLinkLoop

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar NicBar.LinkPoll
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {up level : Bool} {start q : Nat}

theorem linkCopyHead (copy : y.cpu.GPR[0] = (z.cpu.GPR[3].setWidth 32).setWidth 64)
    (head : z.cpu.GPR[3].toNat = q) (bound : q ≤ 16*limit) : y.cpu.GPR[0].toNat = q := by
  unfold limit at bound
  refine (congrArg BitVec.toNat copy).trans
    ((loadedNat (z.cpu.GPR[3].setWidth 32) (by decide)).trans ?_)
  rw [BitVec.toNat_setWidth,head,Nat.mod_eq_of_lt (by omega)]

variable [Kernel.Proofs.NetworkConfig]

theorem linkAfterRetry (pre : LinkPoll.Top w e sig b start n h up i x)
    (scan : Scanned w e sig b i x k z) (bound : q ≤ 16*(n+1)) (head : z.cpu.GPR[3].toNat = q)
    (paid : Ack.Settled e sig b start q level k z) (ret : Retried w e sig n k z j y) :
    Scanned w e sig b i x j y ∧
      (LinkPoll.Outcome e sig b start j y ∨ ∃ r v, LinkPoll.Top w e sig b start (n+1) r v j y) := by
  have path := scan.trans (.retry ret paid.state)
  have bx := (congrArg BitVec.toNat (ret.keep 3 (by decide) (by decide))).trans head
  have now := ret.settled paid
  have high : q ≤ 16*limit := by have := pre.before; omega
  refine ⟨path,?_⟩
  rcases ret.result with done|⟨before,rip,budget,copy,count⟩
  · exact .inl (.inr ⟨done,q,level,high,bx,now⟩)
  refine .inr ⟨q,level,⟨path.ready,rip,(path.keep 5 (by decide) (by decide)).trans pre.bp,
    (path.keep 15 (by decide) (by decide)).trans pre.base,
    (path.keep 14 (by decide) (by decide)).trans pre.bar,linkCopyHead copy head high,bx,count,
    (congrArg Ena.Device.resetting path.same).trans pre.active,
    groupsAfter path.same pre.groups,now⟩,(path.keep 4 (by decide) (by decide)).trans pre.sp,
    ?_,budget,before,bound⟩
  rw [path.frequency]
  exact pre.nz

theorem linkIterationKept (he : EnvValid c6iMetalLayout e) (pre : LinkPoll.Top w e sig b start n h up i x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Scanned w e sig b i x j y ∧
        (LinkPoll.Outcome e sig b start j y ∨ ∃ q level, LinkPoll.Top w e sig b start (n+1) q level j y)) := by
  have before := pre.before
  have room := pre.room
  have fits : h+32 < 0xffffffff := by unfold limit at before; omega
  apply (drainRoundKept Drain.poll Ack.first firstAckCheck he pre.toStart fits).bind
  intro k z out
  have scan := Scanned.round out
  rcases out.result with fail|⟨q,level,_,hi,head,paid,pc⟩
  · exact .here ⟨scan,.inl (.inl fail)⟩
  change z.cpu.GPR[3].toNat = q at head
  by_cases down : Drain.word z = 0
  · have nz : NanoTime.mhz z.cpu.external ≠ 0 := by rw [scan.frequency]; exact pre.nz
    have call := linkRetryKept (sig := sig) (i := k) he scan.ready (pc.trans (ite_eq_left down))
      ((scan.keep 4 (by decide) (by decide)).trans pre.sp)
      ((scan.keep 5 (by decide) (by decide)).trans pre.bp) nz
      ((out.keep 12 (by decide) (by decide)).trans pre.rounds) before
    exact call.weaken (fun ret => linkAfterRetry pre scan (by omega) head paid ret)
  exact .here ⟨scan,.inl (.inr ⟨pc.trans (ite_eq_right down),q,level,by omega,head,paid⟩)⟩

theorem linkLoopKept (he : EnvValid c6iMetalLayout e) (left : Nat) (rank : n+left = limit)
    (pre : LinkPoll.Top w e sig b start n h up i x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Scanned w e sig b i x j y ∧ LinkPoll.Outcome e sig b start j y) := by
  induction left generalizing n i x h up with
  | zero => have := pre.before; omega
  | succ left ih =>
    apply (linkIterationKept he pre).bind
    rintro k z ⟨step,done|⟨q,level,next⟩⟩
    · exact .here ⟨step,done⟩
    exact (ih (n := n+1) (by omega) next).weaken fun result =>
      ⟨step.trans result.1,result.2⟩

theorem linkPlanKept (he : EnvValid c6iMetalLayout e) (pre : LinkPoll.Initial w e sig b start i x) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i x
      (LinkPoll.Exit w e sig b start i x) := by
  apply (linkEntryKept he pre).plan.bind
  intro k z entry
  apply (linkLoopKept he limit rfl entry.top).weaken
  rintro j y ⟨scan,done⟩
  refine ⟨(Pass.part entry.part pre.state).trans scan.toPass,?_,
    (scan.keep 13 (by decide) (by decide)).trans entry.mask,done⟩
  exact (entry.keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
    (scan.keep.mono (by intro t ht; simp at ht ⊢; omega))

end Kernel.Proofs.Direct.NetRun.Early
