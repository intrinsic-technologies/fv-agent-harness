import Kernel.Proofs.HighCopyIngressNetRxTxVisit
import Kernel.Proofs.VisitTxSendIdle
import Kernel.Proofs.VisitTxSendFilterPlan
import Kernel.Proofs.HighCopyIngressNetRxAnswerTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.SlotModel.StackOnly.HighCert (NoRxBooked TxPost)
open Direct.SlotModel.NetRun.Send (Fits Caller ToCopy CopyResult)
open Direct.SlotModel.EgressRun (Payload Holds)
open Direct.NetRun.DenialVisit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h p n : Nat} {o : StepObs} {x y z : View}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {R : Resume.Post} {f : ByteArray}

theorem Pool.answer (pool : Pool D J) (tick : NoRxBooked D J w e sig k a c o) :
    RxAnswerTick sig k a c o := by
  have s := tick.1
  refine ⟨⟨.inl (pool.words s).roles,tick.2.1,(pool.frame s).mono ?_⟩,
    s.1.kernel.kernel.descriptors,tick.2.2,fun _ => s.1.kernel.prior⟩
  intro q hp
  have := Registry.file_bounds hp
  exact ⟨by omega,by omega⟩

theorem Pool.answers (pool : Pool D J) (span : Span e sig (NoRxBooked D J w e sig) i a k c) :
    Span e sig (RxAnswerTick sig) i a k c :=
  span.map fun _ _ _ _ _ step => pool.answer step

theorem Idle.booked (cur : Idle w e sig b j p h i a) (pool : Pool D J)
    (path : Resume.PlanCost e sig (NoRxBooked D J w e sig) n i a R) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n i a
      (fun k c => (Span e sig (NoRxBooked D J w e sig) i a k c ∧ i+n ≤ k ∧ R k c) ∧
        Idle w e sig b j p h k c) :=
  path.history.mapState cur fun _ step old => old.stage pool step.1

def CopyKeep (q : Addr) : Prop := Direct.Inputs q ∧ ¬ Window 0x123fea0 120 q

omit [Kernel.Proofs.NetworkConfig] in
theorem copyKept (fit : Fits x.regs[2]) (start : ToCopy x y) (post : CopyResult x y z) :
    Frame CopyKeep x.ram z.ram := by
  refine (start.frame.mono ?_).trans (post.frame.mono ?_)
  · rintro q ⟨_,outside⟩
    unfold Window at outside ⊢
    omega
  · rintro q ⟨low,outside⟩
    change ¬ Window 0x123fea0 88 q ∧ ¬ Window 0x1620000 x.regs[2].toNat q
    have hi := fit.2
    unfold Direct.Inputs InitialArg Direct.Workspace inData BootPT.area inBSS ModuleInput at low
    unfold Window at outside ⊢
    omega

theorem copyFrame (fit : Fits (view a).regs[2]) (post : TxPost w e sig b h [] a (view a) k c) :
    Frame CopyKeep a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,_,t,stop,mt,_⟩ := post.result
  have last : Frame CopyKeep t.ram (view c).ram := mt.direct.mem.mono fun _ hp => hp.1
  refine Frame.trans ?_ last
  cases stop with
  | failed start out _ _ ram => rw [ram]; exact copyKept fit start out
  | copied start out _ arg _ _ _ => rw [arg.ram]; exact copyKept fit start out

theorem copySettings (fit : Fits (view a).regs[2])
    (post : TxPost w e sig b h [] a (view a) k c)
    (cfg : EgressRun.Filter.Settings a.cpu.external (effectiveCfg pin w.deviceMac)) :
    EgressRun.Filter.Settings c.cpu.external (effectiveCfg pin w.deviceMac) := by
  apply cfg.frame
  refine (copyFrame fit post).mono ?_
  intro q hp
  unfold Window at hp
  exact ⟨Workspace.input (.inl (by omega)),by unfold Window; omega⟩

structure Verdict (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Nat) (a : PlatformState) (x : View) (f : ByteArray) (k : Nat) (c : PlatformState) : Prop where
  before : i < k
  held : Span e sig (Holds f) i a k c
  answer : Span e sig (RxAnswerTick sig) i a k c
  frame : Frame CopyKeep a.cpu.external c.cpu.external
  ready : HighCert.Ready w e c
  kernel : KernelState c
  data : DataKept a c
  out : ∃ y, EgressRun.Point w e sig b a y k c ∧
    EgressRun.Filtered (effectiveCfg pin w.deviceMac) f y ∧ Caller x y

theorem Idle.filterHolds (cur : Idle w e sig b j p h i a)
    (span : Span e sig (FilterTick w e sig) i a k c) (bound : f.size ≤ 1514) :
    Span e sig (Holds f) i a k c :=
  filterHoldsFrom (cur.marked.online cur.up).2 span bound

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
