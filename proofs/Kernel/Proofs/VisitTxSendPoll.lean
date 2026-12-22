import Kernel.Proofs.VisitTxSendObserve
import Kernel.Proofs.VisitTxSendMoving

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.TxComplete (At Failed Done atPoll)
open Direct.SlotModel.NetRun.TxComplete.Leaf
open Direct.NicAdmin.Probe (count)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k i j t p : Nat} {z : View} {f : ByteArray}

def Outcome (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (z : View)
    (p k : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop :=
  Failed w e z c ∨ Done w e z c ∧ Seen w e sig p k b j c

theorem Outcome.before (out : Outcome w e sig z p i a j c)
    (pre : Span e sig (Cq.TxTick w e sig) k b i a) : Outcome w e sig z p k b j c :=
  out.imp_right fun h => ⟨h.1,h.2.before pre⟩

theorem loop (handler : KernelHandler w e sig) (nz : Direct.NanoTime.mhz z.ram ≠ 0)
    (ret : memLoad z.ram 0x123ff18 64 = 0x200cae) (head : Head p z.ram) :
    ∀ (N k : Nat) (a : PlatformState), count (view a).regs[13] < N → At w e z 0x209610 a →
      ∃ n, Resume.PlanCost e sig (Cq.TxTick w e sig) n k a (Outcome w e sig z p k a)
  | 0, _, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | N+1, k, a, lt, inv => by
    obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable (branch (k := k) handler inv head).history
      (S := Outcome w e sig z p k a) (by
      rintro i d ⟨pre,_,miss | ⟨found,seen⟩,r13⟩
      · obtain ⟨_,retry⟩ := Cq.missPlan (k := i) handler nz miss
        obtain ⟨_,tail⟩ := RunGuardCold.Cost.bindVariable retry.history
          (S := Outcome w e sig z p k a) (by
          rintro l u ⟨more,_,fail | ⟨again,smaller⟩⟩
          · exact ⟨0,.here (.inl fail)⟩
          · rw [r13] at smaller
            obtain ⟨n,rest⟩ := loop handler nz ret head N l u (by omega) again
            exact ⟨n,rest.weaken fun out => out.before (pre.trans more)⟩)
        exact ⟨_,tail⟩
      · obtain ⟨_,checks⟩ := Cq.hitFront (k := i) handler found
        obtain ⟨_,tail⟩ := RunGuardCold.Cost.bindVariable checks.history
          (S := Outcome w e sig z p k a) (by
          rintro l u ⟨more,_,fail | done⟩
          · exact ⟨0,.here (.inl fail)⟩
          · refine ⟨11,(Cq.successPlan handler ret done).history.weaken ?_⟩
            rintro j c ⟨last,_,ok⟩
            exact .inr ⟨ok,seen.extend (more.trans last)⟩)
        exact ⟨_,tail⟩)
    exact ⟨_,plan⟩

theorem complete (handler : KernelHandler w e sig) (ready : HighCert.Ready w e a)
    (state : KernelState a) (pc : (view a).pc = 0x2095e0) (sp : (view a).regs[4] = 0x123ff18)
    (nz : Direct.NanoTime.mhz (view a).ram ≠ 0)
    (ret : memLoad (view a).ram 0x123ff18 64 = 0x200cae) (head : Head p (view a).ram) :
    ∃ n, Resume.PlanCost e sig (Cq.TxTick w e sig) n k a (Outcome w e sig (view a) p k a) := by
  obtain ⟨_,plan⟩ := RunGuardCold.Cost.bindVariable
    (Cq.seg (k := k) handler ready state (entryAvoid txp_scratch pc sp nz)).history
    (S := Outcome w e sig (view a) p k a) (by
      rintro i d ⟨pre,_,rd,st,_,_,y,first,mt⟩
      obtain ⟨n,rest⟩ := loop handler nz ret head _ i d (Nat.lt_succ_self _) (atPoll rd st first mt)
      exact ⟨n,rest.weaken fun out => out.before pre⟩)
  exact ⟨_,plan⟩

theorem Seen.idle (seen : Seen w e sig p k a j c)
    (hb : Booted pin w e b) (flight : Direct.EgressRun.InFlight w e sig b t p f k a) :
    Direct.EgressRun.IdleRank e sig b (p+1) j c := by
  obtain ⟨i,d,pre,hit,last⟩ := seen
  have left := pre.map (Q := Probe.Step w e sig b)
    fun _ _ _ _ edge s => Probe.Step.ofTick hb.1 edge s
  have right := last.map (Q := Probe.Step w e sig b)
    fun _ _ _ _ edge s => Probe.Step.ofTick hb.1 edge s
  have cur := (flight.through hb left fun s => s.poll).1
  exact (cur.afterSample hb hit right fun s => s.poll).1

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Phase
