import Kernel.Proofs.VisitTxSendQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition
open Direct.SlotModel.StackOnly.HighCert
open Direct.SlotModel.NetRun.Send (Fits)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i j k n h p : Nat} {ip : Addr}

def Quiet (ev : TraceEvents) (j k : Nat) : Prop :=
  ∀ t, j ≤ t → t < k → Tx.txDoorbellWrites (ev t) = []

theorem Dispatch.quiet (d : Dispatch w e sig b j ip i a)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0) :
    Quiet (obsWith e sig b) j i := by
  intro t lo hi
  rcases Nat.eq_or_lt_of_le lo with rfl | later
  · apply Classical.byContradiction
    intro bell
    obtain ⟨_,_,_,pub,_⟩ := (ent.balance.prior _ (Nat.lt_succ_self _)).1 bell
    have bad := ent.src.user.cpu.ready.slot.user.cpl.symm.trans pub.1.1
    contradiction
  · have path := rxPrefixGuarded b ent.here.boot.1 d.path
    have step := (path.traced (b₀ := b) rfl ent.here.covered).2.2 t later hi
    unfold Tx.txDoorbellWrites
    rw [step.empty]
    rfl

theorem posted {t l : Nat} {root first d u : PlatformState} {o : StepObs} {f : ByteArray}
    (start : Started w e sig b j a p h i root)
    (src : Source (traceWith e sig b) j a root f)
    (quiet : Quiet (obsWith e sig b) j i)
    (dec : Budget.Decided w e sig b j p h a i root f l first k c)
    (pc : c.cpu.RIP = 0x209534) (nz : regRax c.cpu ≠ 0)
    (bell : NetRun.Send.BellAt w e sig b h p [] (view a) k c t d u o)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j t 34) :
    Direct.NetRun.Posted w (traceWith e sig b) (obsWith e sig b) t p j f := by
  obtain ⟨y,point,filter,caller,decision⟩ := dec.out
  have init := start.idle.live.cut
  have cut := dec.idle.live.cut
  have valid := bell.ofDecision src.call init.actual init.covered dec.held dec.order point
    filter caller decision pc nz (Nat.le_refl _) (by rw [cut.actual]; exact .refl _)
    dec.idle.up dec.idle.rank.posted.symm
  refine ⟨valid,req,src.size,?_,src.mapped⟩
  intro q lo hi
  by_cases early : q < i
  · exact quiet q lo early
  by_cases middle : q < k
  · exact ((dec.held.traced init.actual init.covered).2.2 q (by omega) middle).2.1
  exact bell.silent cut.actual cut.covered q (by omega) hi

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
