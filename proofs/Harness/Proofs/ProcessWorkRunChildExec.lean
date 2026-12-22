import Harness.Proofs.ProcessWorkRunChildWire
import Harness.Proofs.ProcessWorkRunInherited
import Harness.Proofs.ProcessDisclosureBorn
import Harness.Proofs.ChildBirthOrigins

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Harness.Proofs.ProcessWorkRun
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.HTTPS.Agent JobChannel.Harness
open Harness.Spec.Runtime Harness.Spec.Headline ToolsShared
open Harness.Proofs.ProcessDisclosure
open Kernel.Spec.Guarantees
open ProcessView (Call User Next pid)
open Kernel.Proofs.Direct.ProcessFiles (unique)
open Kernel.Proofs.Direct.ProcessSwitch (ChoiceVisits)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

variable {r : KernelRun} {q p : Fin 16} {s : CPU} {a : Tools.Action}
  {k n b j l h birth i m : Nat} {d : Word} {f : Frame}

theorem ExecAt.only (cov : r.Covered h) (parent : ForkAt r k j f a i)
    (one : ExecAt r k i h p a) (two : ExecAt r k i l q a) : h = l := by
  obtain ⟨t,ap,_,id,lo,_⟩ := one.birth
  obtain ⟨u,pub,_,id',lo',_⟩ := two.birth
  have eq := unique ap pub
  subst u
  obtain ⟨live,first⟩ := one.first t ap
  obtain ⟨live',second⟩ := two.first t pub
  have slot := Capture.sameLiveSlot (cov.mono (Nat.le_of_lt lo)) (Nat.le_of_lt ap.order)
    parent.call.1 live live' (id.symm.trans id')
  subst q
  rcases Nat.lt_trichotomy h l with lt | same | gt
  · exact (second h lo lt one.call (BitVec.eq_of_toNat_eq one.args.1)).elim
  · exact same
  exact (first l lo' gt two.call (BitVec.eq_of_toNat_eq two.args.1)).elim

namespace Child

private def Before (r : KernelRun) (q : Fin 16) (j l : Nat) : Prop :=
  j < l ∧ ∀ u, j ≤ u → u < l → Call large r.state q u → (r.state u).cpu.GPR[0] ≠ 23

private theorem beforeBetween (next : Next r.state q j m) (quiet : Quiet r q m l)
    (miss : (r.state j).cpu.GPR[0] ≠ 23) : Before r q j l := by
  refine ⟨Nat.lt_of_lt_of_le next.order quiet.le,?_⟩
  intro u lo hi call
  rcases Nat.eq_or_lt_of_le lo with eq | lt
  · subst u
    exact miss
  rcases Nat.lt_or_ge u m with early | late
  · exact (next.away u lt early ⟨call.1,call.2.1⟩).elim
  exact (quiet.silent u late hi call).elim

private theorem Before.join (left : Before r q j m) (right : Before r q m l) :
    Before r q j l := by
  refine ⟨Nat.lt_trans left.1 right.1,?_⟩
  intro u lo hi call
  rcases Nat.lt_or_ge u m with lt | ge
  · exact left.2 u lo lt call
  exact right.2 u ge hi call

private theorem Closed.before (close : Closed r q j l d) : Before r q j l := by
  obtain ⟨shut,m,next,quiet⟩ := close
  exact beforeBetween next quiet (by rw [shut.number]; decide)

private theorem Duplicated.before (dup : Duplicated r q j l d) : Before r q j l := by
  obtain ⟨copy,m,next,_,quiet⟩ := dup
  exact beforeBetween next quiet (by rw [copy.number]; decide)

theorem Wired.first (wired : Wired r q b h) (initial : Capture.InitialCall r birth q b) :
    ∀ u, birth < u → u < h → Call large r.state q u → (r.state u).cpu.GPR[0] ≠ 23 := by
  obtain ⟨_,⟨_,⟨_,read,out⟩,err⟩,shut⟩ := wired
  have range := ((read.before.join out.before).join err.before).join shut.before
  intro u lo hi call
  rcases Nat.lt_or_ge u b with lt | ge
  · exact (initial.2.2.2 u lo lt call).elim
  exact range.2 u ge hi call

theorem Wired.execAt (wired : Wired r q b h) (initial : Capture.InitialCall r birth q b)
    (origin : Capture.ChildOrigin r k h q 1 i birth) (sample : ProcessTools.Sample r h q s)
    (image : ToolIO.ToolsImage r k h q) (big : 3 ≤ q.val) (hi : h < k+n)
    (same : Pipes.taken r k (h-k) .command = Pipes.taken r k (i-k) .command)
    (paths : ProcessWorkspace.CompilerPath r k n) (under : Tools.UnderWork a.tool a.first)
    (issue : ProcessTools.Issued r q h s) (number : gpr s 0 = 23)
    (file : gpr s 7 = 0x10000317f) (vectors : Vectors s a) : ExecAt r k i h q a := by
  obtain ⟨lo,lt,_,_,ap,pos,id,_,held⟩ := origin
  have low := Nat.le_trans lo (Nat.le_of_lt (Nat.lt_trans ap.order lt))
  have state := held birth (Nat.le_refl _) (Nat.le_of_lt lt)
  refine ⟨issue.call,image,same,⟨birth,ap,pos,id,lt,state.2⟩,
    vectors.arguments sample under big number file paths low hi issue.call,?_⟩
  intro t hit
  have eq := unique ap hit
  subst t
  exact ⟨state.1,wired.first initial⟩

theorem stageAt (choose : ChoiceVisits) (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (follow : ProcessTools.Follows r k n q)
    (proof : ProcessTools.RunProof Observed r k n)
    (origin : Capture.ChildOrigin r k h q 1 i birth)
    (big : 3 ≤ q.val) (high : h < k+n) (call : Call large r.state q h) :
    ∃ idx f a b, ForkAt r k idx f a i ∧ Capture.InitialCall r birth q b ∧
      Trace r q k n b h ∧ Stage r q b h a := by
  have pub := origin.2.2.2.2.1
  have lo := origin.1
  have earlier := Nat.lt_trans pub.order (Nat.lt_trans origin.2.1 high)
  obtain ⟨idx,f,a,s,fork,parent,saved⟩ :=
    forkImage proof lo earlier origin.2.2.1 (congrArg BitVec.toNat origin.2.2.2.1)
  obtain ⟨b,m,u,le,first,_,_,_,_,shut,held⟩ :=
    origin.closeUsing choose kernel cov pv follow parent big high call
  have w : Trace r q k n b h :=
    ⟨kernel,cov,pv,follow,Nat.le_trans lo (Nat.le_of_lt (Nat.lt_trans pub.order first.1)),
      high,call,held⟩
  exact ⟨idx,f,a,b,fork,first,w,w.stage fork.accepted.2.2.1.first.2
    (saved.copied shut) shut.here le shut.ip ⟨first.2.2.1,shut.number,shut.argument⟩⟩

end Child
end Harness.Proofs.ProcessWorkRun
