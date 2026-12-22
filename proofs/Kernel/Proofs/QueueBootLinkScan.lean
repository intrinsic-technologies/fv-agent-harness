import Kernel.Proofs.QueueBootLinkScanDrain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicExec.Queue (PostedRss)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

abbrev QueueSpanFrom (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (i : Nat)
    (x : PlatformState) (j : Nat) (y : PlatformState) : Prop :=
  RunService.BootRx e sig b i x → Span e sig (RunService.LinkScanCheck e sig) i x j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z y : PlatformState} {start n h q i j k : Nat} {up level : Bool} {r : Regs}

theorem afterRetryQ (pre : Top w e sig b start n h up i x)
    (scan : Scanned w e sig b i x k z) (scanQ : QueueSpanFrom e sig b i x k z)
    (bound : q ≤ 16*(n+1)) (head : z.cpu.GPR[3].toNat = q)
    (paid : Ack.Settled e sig b start q level k z) (ret : Retried w e sig n k z j y) :
    (Scanned w e sig b i x j y ∧ QueueSpanFrom e sig b i x j y) ∧
      (Outcome e sig b start j y ∨ ∃ r v, Top w e sig b start (n+1) r v j y) := by
  have path := scan.trans (.retry ret paid.state)
  have bx := (congrArg BitVec.toNat (ret.keep 3 (by decide) (by decide))).trans head
  have now := ret.settled paid
  have high : q ≤ 16*limit := by have := pre.before; omega
  refine ⟨⟨path,fun rx => (scanQ rx).trans (ret.queueSpan (scan.rx rx))⟩,?_⟩
  rcases ret.result with done|⟨before,rip,budget,copy,count⟩
  · exact .inl (.inr ⟨done,q,level,high,bx,now⟩)
  refine .inr ⟨q,level,⟨path.ready,rip,(path.keep 5 (by decide) (by decide)).trans pre.bp,
    (path.keep 15 (by decide) (by decide)).trans pre.base,
    (path.keep 14 (by decide) (by decide)).trans pre.bar,?_,bx,count,
    (congrArg Ena.Device.resetting path.same).trans pre.active,
    groupsAfter path.same pre.groups,now⟩,(path.keep 4 (by decide) (by decide)).trans pre.sp,
    ?_,budget,before,bound⟩
  · unfold limit at high
    refine (congrArg BitVec.toNat copy).trans
      ((loadedNat (z.cpu.GPR[3].setWidth 32) (by decide)).trans ?_)
    rw [BitVec.toNat_setWidth,head,Nat.mod_eq_of_lt (by omega)]
  rw [path.frequency]
  exact pre.nz

theorem iterationQ (he : EnvValid c6iMetalLayout e) (pre : Top w e sig b start n h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => (Scanned w e sig b i x j y ∧ QueueSpanFrom e sig b i x j y) ∧
        (Outcome e sig b start j y ∨ ∃ q level, Top w e sig b start (n+1) q level j y)) := by
  have before := pre.before
  have room := pre.room
  have fits : h+32 < 0xffffffff := by unfold limit at before; omega
  apply (Drain.poll.planQ he pre.toStart fits).bind
  rintro k z ⟨out,outQ⟩
  have scan := Scanned.round out
  have scanQ : QueueSpanFrom e sig b i x k z := fun rx => outQ rx
  rcases out.result with fail|⟨q,level,_,hi,head,paid,pc⟩
  · exact .here ⟨⟨scan,scanQ⟩,.inl (.inl fail)⟩
  change z.cpu.GPR[3].toNat = q at head
  by_cases down : Drain.word z = 0
  · have nz : NanoTime.mhz z.cpu.external ≠ 0 := by rw [scan.frequency]; exact pre.nz
    have call := retryPlan (sig := sig) (i := k) he scan.ready (pc.trans (ite_eq_left down))
      ((scan.keep 4 (by decide) (by decide)).trans pre.sp)
      ((scan.keep 5 (by decide) (by decide)).trans pre.bp) nz
      ((out.keep 12 (by decide) (by decide)).trans pre.rounds) before
    exact call.weaken (fun ret => afterRetryQ pre scan scanQ (by omega) head paid ret)
  exact .here ⟨⟨scan,scanQ⟩,.inl (.inr ⟨pc.trans (ite_eq_right down),q,level,by omega,head,paid⟩)⟩

theorem loopQ (he : EnvValid c6iMetalLayout e) (left : Nat) (rank : n+left = limit)
    (pre : Top w e sig b start n h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => (Scanned w e sig b i x j y ∧ QueueSpanFrom e sig b i x j y) ∧
        Outcome e sig b start j y) := by
  induction left generalizing n i x h up with
  | zero => have := pre.before; omega
  | succ left ih =>
    apply (iterationQ he pre).bind
    rintro k z ⟨⟨step,stepQ⟩,done|⟨q,level,next⟩⟩
    · exact .here ⟨⟨step,stepQ⟩,done⟩
    exact (ih (n := n+1) (by omega) next).weaken fun result =>
      ⟨⟨step.trans result.1.1,fun rx => (stepQ rx).trans (result.1.2 (step.rx rx))⟩,result.2⟩

theorem planQ (he : EnvValid c6iMetalLayout e) (pre : Initial w e sig b start i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Exit w e sig b start i x j y ∧ QueueSpanFrom e sig b i x j y) := by
  apply (entryPlan he pre).plan.bind
  intro k z entry
  apply (loopQ he limit rfl entry.top).weaken
  rintro j y ⟨⟨scan,scanQ⟩,done⟩
  refine ⟨⟨(Pass.part entry.part pre.state).trans scan.toPass,?_,
    (scan.keep 13 (by decide) (by decide)).trans entry.mask,done⟩,
    fun rx => (entry.part.queueSpan rx).trans (scanQ (entry.part.rx rx))⟩
  exact (entry.keep.mono (by intro t ht; simp at ht ⊢; omega)).trans
    (scan.keep.mono (by intro t ht; simp at ht ⊢; omega))

theorem afterRssQ (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (post : PostedRss w e sig b r i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (groups : x.nic.dev.ctrl.groups ≠ 0) (paid : x.nic.dev.ctrl.credits = 16)
    (tx : EgressRun.BeforeTx e sig b i x)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k z
      (fun j y => AfterRss w e sig b start x k z j y ∧
        Span e sig (RunService.LinkScanCheck e sig) k z j y) := by
  have pre := Initial.ofRss post bp nz groups paid tx history
  apply (LinkPoll.planQ he pre).weaken
  rintro j y ⟨out,outQ⟩
  obtain ⟨_,_,_,_,link⟩ := post.cut
  exact ⟨⟨out,post.fields.trans out.string,(out.keep 4 (by decide) (by decide)).trans pre.sp,
    (out.keep 5 (by decide) (by decide)).trans pre.bp,
    (out.keep 15 (by decide) (by decide)).trans link.ring,
    (out.keep 14 (by decide) (by decide)).trans pre.bar,out.rx link.rx,out.tx hb post.history.tx⟩,
    outQ link.rx⟩

end Kernel.Proofs.Direct.NicBar.LinkPoll

namespace Kernel.Proofs.Direct.NicBar.LinkDrain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open LinkPoll (Pass)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start d h i : Nat} {up : Bool}

theorem planQ (he : EnvValid c6iMetalLayout e) (pre : Begin w e sig b start d h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => Checked w e sig b start d i x j y ∧
        Span e sig (RunService.LinkScanCheck e sig) i x j y) := by
  have bound := pre.bound
  unfold LinkPoll.limit at bound
  apply (Drain.drain.planQ he pre.entry (by omega)).bind
  rintro k z ⟨scan,scanQ⟩
  have first := Pass.round scan
  have spanK := scanQ pre.rx
  rcases scan.last pre.entry with failure|⟨q,_,_,atTest,now,confirmed⟩
  · exact .here ⟨⟨first,scan.keep,.inl failure⟩,spanK⟩
  apply (Empty.plan (sig := sig) (i := k) he scan.ready atTest).plan.weaken
  intro j y test
  refine ⟨⟨first.trans (emptyPass test now.state),
    scan.keep.trans (test.keep.mono (by intro t ht; simp at ht ⊢; omega)),?_⟩,
    spanK.trans (test.queueSpan (scan.rx pre.rx))⟩
  rcases test.pc with failed|ok
  · exact .inl failed
  exact .inr ⟨ok,k,z,q,first,now,confirmed,scan.disabled pre.entry pre.disabled,test⟩

end Kernel.Proofs.Direct.NicBar.LinkDrain
