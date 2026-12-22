import Kernel.Proofs.NicBarLinkPass

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def Outcome (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start j : Nat) (y : PlatformState) : Prop :=
  y.cpu.RIP = 0x208ed0 ∨ (y.cpu.RIP = 0x2092b0 ∧
    ∃ q level, q ≤ 16*limit ∧ y.cpu.GPR[3].toNat = q ∧ Ack.Settled e sig b start q level j y)

structure Scanned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop
    extends Pass w e sig b i x j y where
  keep : KeepsRegs [0,1,2,3,6,7,8,9,12] x.cpu.GPR y.cpu.GPR

structure Exit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop
    extends Pass w e sig b i x j y where
  keep : KeepsRegs [0,1,2,3,6,7,8,9,12,13] x.cpu.GPR y.cpu.GPR
  mask : y.cpu.GPR[13] = (memLoad x.cpu.external 0x62a9ec 32).setWidth 64
  result : Outcome e sig b start j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z y : PlatformState} {start n h q i j k : Nat} {up level : Bool}

theorem Scanned.trans (left : Scanned w e sig b i x k z) (right : Scanned w e sig b k z j y) :
    Scanned w e sig b i x j y :=
  ⟨left.toPass.trans right.toPass,left.keep.trans right.keep⟩

theorem Scanned.round (scan : Drain.Round w e sig b start 0x20928d 0x2092b0 0xc3 h i x j y) :
    Scanned w e sig b i x j y :=
  ⟨.round scan,scan.keep.mono (by intro t ht; simp at ht ⊢; omega)⟩

theorem Scanned.retry (ret : Retried w e sig n i x j y) (state : EventState h up x) :
    Scanned w e sig b i x j y :=
  ⟨.retry ret state,ret.keep.mono (by intro t ht; simp at ht ⊢; omega)⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem copyHead (copy : y.cpu.GPR[0] = (z.cpu.GPR[3].setWidth 32).setWidth 64)
    (head : z.cpu.GPR[3].toNat = q) (bound : q ≤ 16*limit) : y.cpu.GPR[0].toNat = q := by
  unfold limit at bound
  refine (congrArg BitVec.toNat copy).trans
    ((loadedNat (z.cpu.GPR[3].setWidth 32) (by decide)).trans ?_)
  rw [BitVec.toNat_setWidth,head,Nat.mod_eq_of_lt (by omega)]

private theorem afterRetry (pre : Top w e sig b start n h up i x)
    (scan : Scanned w e sig b i x k z) (bound : q ≤ 16*(n+1)) (head : z.cpu.GPR[3].toNat = q)
    (paid : Ack.Settled e sig b start q level k z) (ret : Retried w e sig n k z j y) :
    Scanned w e sig b i x j y ∧
      (Outcome e sig b start j y ∨ ∃ r v, Top w e sig b start (n+1) r v j y) := by
  have path := scan.trans (.retry ret paid.state)
  have bx := (congrArg BitVec.toNat (ret.keep 3 (by decide) (by decide))).trans head
  have now := ret.settled paid
  have high : q ≤ 16*limit := by have := pre.before; omega
  refine ⟨path,?_⟩
  rcases ret.result with done|⟨before,rip,budget,copy,count⟩
  · exact .inl (.inr ⟨done,q,level,high,bx,now⟩)
  refine .inr ⟨q,level,⟨path.ready,rip,(path.keep 5 (by decide) (by decide)).trans pre.bp,
    (path.keep 15 (by decide) (by decide)).trans pre.base,
    (path.keep 14 (by decide) (by decide)).trans pre.bar,copyHead copy head high,bx,count,
    (congrArg Ena.Device.resetting path.same).trans pre.active,
    groupsAfter path.same pre.groups,now⟩,(path.keep 4 (by decide) (by decide)).trans pre.sp,
    ?_,budget,before,bound⟩
  rw [path.frequency]
  exact pre.nz

theorem iteration (he : EnvValid c6iMetalLayout e) (pre : Top w e sig b start n h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Scanned w e sig b i x j y ∧
        (Outcome e sig b start j y ∨ ∃ q level, Top w e sig b start (n+1) q level j y)) := by
  have before := pre.before
  have room := pre.room
  have fits : h+32 < 0xffffffff := by unfold limit at before; omega
  apply (Drain.poll.plan he pre.toStart fits).bind
  intro k z out
  have scan := Scanned.round out
  rcases out.result with fail|⟨q,level,_,hi,head,paid,pc⟩
  · exact .here ⟨scan,.inl (.inl fail)⟩
  change z.cpu.GPR[3].toNat = q at head
  by_cases down : Drain.word z = 0
  · have nz : NanoTime.mhz z.cpu.external ≠ 0 := by rw [scan.frequency]; exact pre.nz
    have call := retryPlan (sig := sig) (i := k) he scan.ready (pc.trans (ite_eq_left down))
      ((scan.keep 4 (by decide) (by decide)).trans pre.sp)
      ((scan.keep 5 (by decide) (by decide)).trans pre.bp) nz
      ((out.keep 12 (by decide) (by decide)).trans pre.rounds) before
    exact call.weaken (fun ret => afterRetry pre scan (by omega) head paid ret)
  exact .here ⟨scan,.inl (.inr ⟨pc.trans (ite_eq_right down),q,level,by omega,head,paid⟩)⟩

theorem loop (he : EnvValid c6iMetalLayout e) (left : Nat) (rank : n+left = limit)
    (pre : Top w e sig b start n h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Scanned w e sig b i x j y ∧ Outcome e sig b start j y) := by
  induction left generalizing n i x h up with
  | zero => have := pre.before; omega
  | succ left ih =>
    apply (iteration he pre).bind
    rintro k z ⟨step,done|⟨q,level,next⟩⟩
    · exact .here ⟨step,done⟩
    exact (ih (n := n+1) (by omega) next).weaken fun result =>
      ⟨step.trans result.1,result.2⟩

theorem plan (he : EnvValid c6iMetalLayout e) (pre : Initial w e sig b start i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Exit w e sig b start i x) := by
  apply (entryPlan he pre).plan.bind
  intro k z entry
  apply (loop he limit rfl entry.top).weaken
  rintro j y ⟨scan,done⟩
  refine ⟨(Pass.part entry.part pre.state).trans scan.toPass,?_,
    (scan.keep 13 (by decide) (by decide)).trans entry.mask,done⟩
  exact (entry.keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
    (scan.keep.mono (by intro t ht; simp at ht ⊢; omega))

end Kernel.Proofs.Direct.NicBar.LinkPoll
