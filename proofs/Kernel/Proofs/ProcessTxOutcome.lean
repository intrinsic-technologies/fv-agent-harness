import Kernel.Proofs.VisitTxSendRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c root first : PlatformState} {i j k n l p h : Nat} {ip : Addr} {f : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
theorem Quiet.count {o : TraceEvents} (q : Quiet o j k) (le : j ≤ k) :
    Tx.publishedCount o k = Tx.publishedCount o j := by
  induction le with
  | refl => rfl
  | @step m lo ih =>
    rw [Direct.EgressRun.published_succ,q m lo (Nat.lt_succ_self _),List.length_nil,Nat.add_zero]
    exact ih (fun t a b => q t a (Nat.lt_succ_of_lt b))

theorem Quiet.leaves (q : Quiet (obsWith e sig b) j i)
    (cut : AtCut VisitInvariant w e sig b j i a)
    (path : Span e sig (RxLeaf w e sig) i a k c) :
    Quiet (obsWith e sig b) j k := by
  intro t lo hi
  by_cases prior : t < i
  · exact q t lo prior
  have leaf := (path.traced cut.actual cut.covered).2.2 t (by omega) hi
  unfold Tx.txDoorbellWrites
  rw [(rxLeafProgress cut.boot.1 leaf).guarded.empty]
  rfl

theorem Quiet.paid (q : Quiet (obsWith e sig b) j i)
    (start : Started w e sig b j a p h i root)
    (dec : Budget.Decided w e sig b j p h a i root f l first k c) :
    Quiet (obsWith e sig b) j k := by
  intro t lo hi
  by_cases prior : t < i
  · exact q t lo prior
  have init := start.idle.live.cut
  exact ((dec.held.traced init.actual init.covered).2.2 t (by omega) hi).2.1

def OnePost (o : TraceEvents) (j k : Nat) : Prop :=
  Tx.publishedCount o k = Tx.publishedCount o j + 1

def SendEnd (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (a : PlatformState) : Resume.Post :=
  fun k c =>
    (Returned w e sig b j a k c ∧
      ((Quiet (obsWith e sig b) j k ∧ 1514 < (view c).regs[0].toNat) ∨
       (OnePost (obsWith e sig b) j k ∧ (view c).regs[0] = (view a).regs[2]))) ∨
    (FailedCut w e sig b j a k c ∧ OnePost (obsWith e sig b) j k)

theorem Finished.sendEnd (out : Finished w e sig b j p h a f k c)
    (up : ¬ Tx.nicOffline FsRun.lm a) (start : Started w e sig b j a p h i root)
    (quiet : Quiet (obsWith e sig b) j i) : SendEnd w e sig b j a k c := by
  have before : Tx.publishedCount (obsWith e sig b) j = p :=
    (quiet.count start.idle.live.cut.order).symm.trans start.idle.rank.posted
  rcases out.outcome with ⟨rd,kd,ret,idle⟩ | ⟨m,u,call,fail,fly⟩
  · refine .inl ⟨⟨idle.calling out.answer,rd.toReady,kd,out.kept,out.data,out.frame,
      ⟨_,ret,?_⟩,fun off => (up off).elim⟩,.inr ⟨?_,ret.value⟩⟩
    · intro eq
      have hi := start.fit.2
      rw [eq] at hi
      exact (by decide : ¬ KernelObjects.Dispatch.kBlock.toNat ≤ 1514) hi
    · unfold OnePost
      rw [before]
      exact idle.rank.posted
  · refine .inr ⟨⟨out.kept,out.data,out.answer,out.frame,up,m,p,h,f,u,call,fail,fly⟩,?_⟩
    unfold OnePost
    rw [before]
    exact fly.flight.posted

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
