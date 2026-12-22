import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.VisitTxSendPaid
import Kernel.Proofs.NetRunTxProgress
import Kernel.Proofs.NetRunTxPublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.NetRun.Send
open Direct.NetRun.DenialVisit (PassiveBytes)
open Direct.RunIngress (CopyRead)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {s : TraceStates} {p j k : Nat} {o : StepObs}

theorem inputPublic : CopyRead w e sig b k DmaRun.InputByte := by
  intro q _ hit
  unfold DmaRun.InputByte at hit
  rintro (⟨_,lo,hi⟩ | ⟨stack,_⟩ | ⟨lo,hi,_⟩)
  · change 0x1610000 ≤ q.toNat at lo
    change q.toNat < 0x1620000 at hi
    omega
  · change _ ∧ q.toNat < 0x1209000 at stack
    omega
  · change 0x1605000 ≤ q.toNat at lo
    change q.toNat < 0x1606000 at hi
    omega

theorem before (t : HighCert.Trace DmaRun.InputByte (Log p) w e sig k a c o)
    (avoid : ∀ q v, (q,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ Untouched q) :
    RunMac.BeforeStore e (raiseSignal (sig k) a) := by
  refine ⟨t.replays,?_,RunMac.Skip.ofWindows ?_⟩
  · intro i v hit
    have low := MacLog.cfg_imm i
    have out := Workspace.code low
    unfold imm inText inRO at low
    have wr := t.logged _ _ hit out (by rw [InterruptFrame.inside]; omega)
    have := (inputDma (DescriptorByte.input wr)).bounds
    omega
  · intro q v hit
    constructor <;> intro bad <;> apply avoid q v hit <;>
      unfold Window at bad <;> exact ⟨Workspace.input (.inl (by omega)),by unfold Window; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem passive {q : Addr} (h : PassiveBytes q) : Untouched q := by
  have := h.bounds
  exact ⟨h.input,by unfold Window; omega⟩

theorem words (t : NetRun.Send.Checked.Step p w e sig k a c o) : RxWords a c :=
  ⟨t.secure.kernel.priv,t.secure.kernel.root,t.frame.mono fun _ hp => passive hp⟩

abbrev Charged (s : TraceStates) (j k : Nat) :=
  EgressRun.Paid s j k (regRsi (s j).cpu).toNat

theorem stores (t : StoreStep p w e sig k (traceWith e sig b k) c o)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (paid : Charged (traceWith e sig b) j k) :
    Transport.ioStores FsRun.lm pin (traceWith e sig b) k (storesAt e (steppedWith e sig b k)) := by
  obtain ⟨fs,bs,charge,_⟩ := paid
  intro q v hit
  refine ⟨fun _ _ => ⟨j,req,fs,bs,charge⟩,fun _ _ => ⟨j,req⟩,?_⟩
  change 0x1606000 ≤ q.toNat → q.toNat < 0x1607000 → _
  intro lo hi
  have wr := t.kernel.trace.logged.dma hit (by unfold Direct.HighCert.Dma; omega)
  change (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat ≤ q.toNat ∧
    q.toNat < (BitVec.ofNat 64 (0x1604000 + 16 * (p % 256))).toNat + 16 at wr
  rw [addr_nat (by omega)] at wr
  exfalso
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem rowUntouched {q : Addr} (row : BootRows q) : Untouched q := by
  have := row.bounds
  exact ⟨SysTransition.rowInput row,by unfold Window; omega⟩

theorem guard (t : NetRun.Send.Checked.Step p w e sig k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k))
    (ledger : Direct.NetRun.Ledger w e sig b k)
    (req : Transport.request FsRun.lm pin (traceWith e sig b) j k 34)
    (paid : Charged (traceWith e sig b) j k)
    (up : ¬ Tx.nicOffline FsRun.lm (traceWith e sig b k))
    (sent : SentAt w e sig b k)
    (serviceAt : RunIngress.ServiceAt e (steppedWith e sig b k))
    (rows : SysTransition.NoRowChange (traceWith e sig b k) (traceWith e sig b (k+1))) :
    Direct.NetRun.GuardStep w e sig b k := by
  have fr := (words t).admin
  have budget := counts t.frame
  have area : Inside (Window 0x62a9e0 2) 0x62a9e0 2 := ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have count := (fr.mono fun _ h => .inr h).load (a := 0x62a9e0) (n := 16) (area.sub 0 2 (by decide))
  have flag := flag_eq t.frame
  exact guardTxIo ledger t.secure.kernel.priv.1 t.other req t.secure.live.quiet.2.2
    budget.1 budget.2 ⟨fun off => flag.symm.trans off,fun off => flag.trans off⟩ count
    (fun off => (up off).elim) (stores t.secure req paid) sent serviceAt rows.actual

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
