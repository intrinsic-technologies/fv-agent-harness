import Kernel.Proofs.ProcessRingsNetwork
import Kernel.Proofs.HighCopyIngressNetRxSites

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NetRun (Ledger GuardStep)
open Direct.NetRun.DeferredTx (Retained)
open Direct.NetRun.DenialVisit (VisitInvariant PassiveSite guardPassive)
open Direct.RunService (GuardedCpu)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k h : Nat} {o : StepObs} {x : View}
  {pkt : RxCompletion} {live : List RxCompletion}

def RxSite (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) : Check :=
  fun k u v obs =>
    Prefix w e sig k u v obs ∨ RxLeaf w e sig k u v obs ∨ RxLoadTick w e sig b k u v obs ∨
    (∃ i d h pkt live f, RxFilterTick w e sig b i d h pkt live f k u v obs) ∨
    (∃ h pkt live va cap m, RxPayloadTick w e sig b j h pkt live va cap m k u v obs) ∨
    RxSqTick w e sig k u v obs ∨ (∃ h pkt live, RxBellTick w e sig b h pkt live k u v obs)

theorem RxSite.leaf (s : RxLeaf w e sig k a c o) : RxSite w e sig b j k a c o :=
  .inr (.inl s)

theorem RxSite.probe (s : RxProbeTick w e sig b k a c o) : RxSite w e sig b j k a c o :=
  s.elim RxSite.leaf (fun load => .inr (.inr (.inl load)))

theorem RxHitTick.site (tick : RxHitTick w e sig b j h pkt live x k a c o) :
    RxSite w e sig b j k a c o := by
  rcases tick with probe | ⟨i,start,f,filter|leaf⟩ | ⟨m,(leaf|copy)|((leaf|sq)|bell)⟩
  · exact .probe probe
  · exact .inr (.inr (.inr (.inl ⟨i,start,h,pkt,live,f,filter⟩)))
  · exact .leaf leaf
  · exact .leaf leaf
  · exact .inr (.inr (.inr (.inr (.inl ⟨h,pkt,live,_,_,m,copy⟩))))
  · exact .leaf leaf
  · exact .inr (.inr (.inr (.inr (.inr (.inl sq)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h,pkt,live,bell⟩)))))

theorem RxCallTick.site (tick : RxCallTick w e sig b j k a c o) : RxSite w e sig b j k a c o := by
  rcases tick with ⟨pre,_⟩|⟨leaf,_⟩|⟨_,⟨probe,_⟩|⟨_,leaf|⟨_,_,hit⟩⟩⟩
  · exact .inl pre
  · exact .leaf leaf
  · exact .probe probe
  · exact .leaf leaf
  · exact RxHitTick.site hit

theorem RxSite.events (hw : valid w) (s : RxSite w e sig b j k a c o) : RxEvents a o := by
  rcases s with pre|leaf|load|⟨_,_,_,_,_,_,filter⟩|⟨_,_,_,_,_,_,copy⟩|sq|⟨_,_,_,bell⟩
  · exact .empty (Prefix.passive (b := b) hw pre).1.empty
  · exact .empty (rxLeafProgress hw leaf).guarded.empty
  · exact .empty load.passive.guarded.empty
  · exact .empty filter.checked.live.quiet.2.2
  · exact .empty copy.secure.1.live.quiet.2.2
  · exact .empty sq.secure.live.quiet.2.2
  · exact bell.events

open Kernel.Proofs.Direct.SlotModel.SysTransition (NoRowChange rowInput rowFiles)
open Kernel.Spec.PageTable

theorem RxLoadTick.rows (hw : valid w) (s : RxLoadTick w e sig b k a c o) :
    NoRowChange a c := by
  rcases s.site with irq | ⟨_,_,sample⟩
  · exact .pause hw irq.slot
  exact .sample hw sample

theorem RxFilterTick.rows {i : Nat} {d : PlatformState} {f : ByteArray} (hw : valid w)
    (s : RxFilterTick w e sig b i d h pkt live f k a c o) : NoRowChange a c := by
  have fr : Frame BootRows a.cpu.external c.cpu.external :=
    s.stable.mono fun _ row => Inputs.stable hw (rowInput row)
  cases s with
  | issue _ issued _ =>
    obtain ⟨_,_,wit,_,none⟩ := issued.site
    obtain ⟨_,bus,_⟩ := wit.bus
    refine .issue wit.ready.toReady wit.clear fr ?_
    intro q v mem
    rw [bus.log,none] at mem
    contradiction
  | enter _ p _ => exact .pause hw (.enter p)
  | leave _ p _ => exact .pause hw (.leave p)

theorem RxPayloadTick.rows {va cap : Addr} {m : Ram}
    (s : RxPayloadTick w e sig b j h pkt live va cap m k a c o) : NoRowChange a c := by
  have step := s.visit.1
  have miss : SysTransition.StoresAvoid BootRows e sig k a := by
    intro q v mem row
    have := row.bounds
    obtain ⟨_,_,access,_⟩ := step.trace.journal mem (by unfold StackOnly.Workspace; omega)
      (by rw [InterruptFrame.inside]; omega)
    have := UserState.slot_high (userByteAddress_in_slot access)
    omega
  refine .high step.kernel.kernel ?_ (.inr miss)
  obtain ⟨hw,dma,bar⟩ := step.trace.config
  intro q row
  have := row.bounds
  apply step.trace.trace.replays.unchangedRead step.trace.trace.edge dma bar
  · intro hit
    exact SlotModel.Workspace.device hw hit (.inl (by omega))
  exact MacLog.select.empty.mpr fun v mem => miss q v mem row

theorem RxSqTick.rows (hw : valid w) (s : RxSqTick w e sig k a c o) : NoRowChange a c := by
  have fr : Frame BootRows a.cpu.external c.cpu.external := s.frame.mono fun _ row => rowInput row
  cases s.site with
  | issue wit _ safe =>
    obtain ⟨_,bus,_⟩ := wit.bus
    refine .issue wit.ready.toReady wit.clear fr ?_
    intro q v mem row
    rw [bus.log] at mem
    have ring : NicBar.RxRing q := Classical.byContradiction ((safe _).2 q v mem)
    change 0x1606000 ≤ q.toNat ∧ q.toNat < 0x1607000 at ring
    have := row.bounds
    omega
  | enter _ p => exact .pause hw (.enter p)
  | leave _ p => exact .pause hw (.leave p)

theorem RxBellTick.rows (hw : valid w) (s : RxBellTick w e sig b h pkt live k a c o) :
    NoRowChange a c := by
  refine ⟨(s.frame hw).mono fun _ row => rowInput row,?_⟩
  intro _ pc _ _
  cases s with
  | issue ip _ _ _ _ | enter ip _ => rw [ip] at pc; exact absurd pc (by decide)
  | leave _ p => rw [p.trip.delivery.rip] at pc; exact absurd pc (by decide)

theorem RxCallTick.guard (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (tick : RxCallTick w e sig b j k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k))
    (state : RxCallState w e sig b j k (traceWith e sig b k))
    (ledger : Ledger w e sig b k) (sent : SentAt w e sig b k)
    (service : RunIngress.ServiceAt e (steppedWith e sig b k))
    (old : Retained w (traceWith e sig b) (obsWith e sig b) k) :
    GuardStep w e sig b k ∧ Retained w (traceWith e sig b) (obsWith e sig b) (k+1) := by
  have site := RxCallTick.site tick
  have events := RxSite.events hb.1 site
  have no := EgressRun.Passive.noTx (o := obsWith e sig b k) events.passive
  have fr := (RxCallTick.words hb.1 tick).admin
  have req := state.request
  have passive (cpu : GuardedCpu w e sig k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) (access : PassiveSite e sig b k) :
      GuardStep w e sig b k ∧ Retained w (traceWith e sig b) (obsWith e sig b) (k+1) :=
    ⟨guardPassive hb ledger cpu edge access sent service,old.nic hb edge cpu.nic no service⟩
  have other (pc : (traceWith e sig b k).cpu.RIP ≠ FsRun.lm.rxCopyEntryPc)
      (miss : RxMiss e sig k (traceWith e sig b k))
      (rows : NoRowChange (traceWith e sig b k) (traceWith e sig b (k+1))) :
      GuardStep w e sig b k ∧ Retained w (traceWith e sig b) (obsWith e sig b) (k+1) :=
    guardRx hb ledger edge req (rxNoCopy b pc rfl) (RxCallTick.before hb.1 tick).cpu miss
      (fun off => (RxCallTick.flag hb edge tick).trans off) no
      (fun ev mem _ => (events ev mem).2) sent service old rows.actual
  rcases site with pre|leaf|load|⟨_,_,_,_,_,_,filter⟩|⟨_,_,_,_,_,_,copy⟩|sq|⟨_,_,_,bell⟩
  · exact passive (Prefix.passive (b := b) hb.1 pre).1
      (Prefix.effects (H := VisitInvariant) hb edge pre (.request req)
        (RxCallTick.preserve hb edge tick state.run)).site
  · exact passive (rxLeafProgress hb.1 leaf).guarded
      (.kernel hb edge leaf.1.1.kernel leaf.2 (.request req) fr
        (SysTransition.RowsAt.ofLogged leaf.1.1 fun _ row => .inl (.inr (rowFiles row))))
  · exact other load.other load.passive.stores (load.rows hb.1)
  · exact other filter.other filter.miss (filter.rows hb.1)
  · exact passive (copy.guarded hb.1) ⟨copy.copy,.request req,copy.stores,fr,copy.rows.actual⟩
  · exact other sq.other sq.miss (sq.rows hb.1)
  · exact other bell.other bell.miss (bell.rows hb.1)

end Kernel.Proofs.Direct.SlotModel.NetRow
