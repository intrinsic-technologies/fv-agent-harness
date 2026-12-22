import Kernel.Proofs.NicBarRxPlan
import Kernel.Proofs.FamilyVmRxCopySpan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped Service
open RunIngress.RxCopy (RingFrom RingFromJ RingTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
openEnaInternals

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {t : BusCpu} {i j k : Nat} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Preparing.firstOwned (a : Preparing e sig b k x)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb 32)
    (entries : NicBar.RxEntries x.cpu.external 32) :
    Owned (Origin e sig b k) 0 [] (produced e sig b k)
      (handled x.nic.cfg x.nic.dev t.external.ram) := by
  have posted : NicBar.RxEntries t.external.ram 32 := by
    rw [store]
    exact entries.frame (NicBar.rx_bar _ _)
  have ids : ((NicBar.firstPool t.external.ram).map poolId).Nodup := by
    have eq : (NicBar.firstPool t.external.ram).map poolId = List.range 32 := posted.ids
    rw [eq]
    decide
  let init := beginStep x.nic.cfg x.nic.dev t.external.ram
  let ack := setReg init Reg.rxSqDb sentinel.toNat
  have same : ack.nic = x.nic.dev :=
    (Service.Shadow.write init (off := Reg.rxSqDb) (by decide) sentinel.toNat).1
  have blank : ClearCq ack.ram := by
    unfold ack init
    rw [store]
    exact a.zero.doorbell _ _
  have events : barEvents x.nic.cfg t.external.ram = [⟨Reg.rxSqDb,32⟩] := by
    rw [store]
    exact rx_events a.armed.events (by decide)
  have installed := NicBar.rx_handle init a.dma a.empty a.enabled.1 a.enabled.2 posted
  rw [handled,events,List.foldl_cons,List.foldl_nil]
  change Owned _ _ _ _ (handle init ⟨Reg.rxSqDb,32⟩)
  rw [installed]
  refine ⟨Ring.initial _ rfl a.empty.pending a.empty.backlog ids posted.wires blank.words,?_,?_⟩
  · exact ⟨(congrArg Ena.Device.resetting same).trans a.enabled.1,a.enabled.2⟩
  · have zero : frontier x.nic.dev = 0 := by
      rw [frontier,a.empty.queue,a.empty.pending,a.empty.backlog]
      rfl
    rw [← a.count,zero]
    change 0 + x.nic.dev.ctrl.pendingRx.toList.length + x.nic.dev.ctrl.rxBacklog.length = 0
    rw [a.empty.pending,a.empty.backlog]
    rfl

def PostedRing (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  ∃ l z t, Scheduled e sig b l z ∧ BusStep e (raiseSignal (sig l) z) t ∧
    produced e sig b l = 0 ∧
    Owned (Origin e sig b l) 0 [] (produced e sig b l)
      (handled z.nic.cfg z.nic.dev t.external.ram) ∧
    Programmed z.nic.cfg (handled z.nic.cfg z.nic.dev t.external.ram).nic
      (handled z.nic.cfg z.nic.dev t.external.ram).ram ∧
    Span e sig (RingTick e sig b) (l+1) (complete e (raiseSignal (sig l) z) t).1 k x

theorem PostedRing.start (post : NicBar.Posted w e sig b i x j y) :
    PostedRing e sig b j y := by
  obtain ⟨_,v,before,_,result⟩ := post.doorbell
  obtain ⟨l,z,_,rfl,path,mt,_,_,ret⟩ := result.last
  obtain ⟨pre,kept⟩ := before.prep.through (w := w) (path.map fun _ _ _ _ _ irq => irq.quiet)
  obtain ⟨t,issue,rfl,_⟩ := ret.bus
  have store : t.external.ram = NicBar.store z.cpu.external Reg.rxSqDb 32 := by
    rw [issue.ram,view_raise,(raised_fields (sig l) z).2.2.2.2.1]
    change NicBar.store z.cpu.external Reg.rxSqDb (((view z).reg 0).setWidth 32) = _
    have val : ((view z).reg 0).setWidth 32 = 32 := by
      rw [View.reg,mt.regs]
      change v.cpu.GPR[0].setWidth 32 = _
      rw [before.word]
      rfl
    rw [val]
  refine ⟨l,z,t,pre.toScheduled,issue.step,?_,pre.firstOwned store (before.entries.frame kept),
    pre.firstProgrammed store,.zero _ _⟩
  rw [← pre.count,frontier,pre.empty.queue,pre.empty.pending,pre.empty.backlog]
  rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem PostedRing.through (h : PostedRing e sig b i x)
    (more : Span e sig (RingTick e sig b) i x j y) : PostedRing e sig b j y := by
  obtain ⟨l,z,t,a,step,zero,ready,programmed,path⟩ := h
  exact ⟨l,z,t,a,step,zero,ready,programmed,path.trans more⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PostedRing.next (h : PostedRing e sig b k x)
    (edge : RingTick e sig b k x y o) : PostedRing e sig b (k+1) y := by
  obtain ⟨l,z,t,a,step,zero,ready,programmed,path⟩ := h
  exact ⟨l,z,t,a,step,zero,ready,programmed,path.snoc edge.1 edge⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PostedRing.ringFrom (h : PostedRing e sig b k x) : RingFrom e sig b k x := by
  obtain ⟨l,z,t,a,step,zero,ready,programmed,path⟩ := h
  obtain ⟨tail,run⟩ := a.tick step ready programmed
  exact ⟨l+1,_,0,[] ++ tail,run,zero,path⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem PostedRing.ringFromJ (r : PostedRing e sig b k x) : RingFromJ e sig b k x := by
  obtain ⟨l,z,t,a,step,zero,ready,programmed,path⟩ := r
  have tk := a.tickJ (S := []) step ready ⟨_,rfl⟩ programmed
  obtain ⟨tail,run,_,writes⟩ := tk.2
  refine ⟨l+1,_,0,[] ++ tail,run,zero,?_,path⟩
  intro c mem
  refine ⟨z,t,a.actual,a.index,step,?_,written_async a (writes c mem ?_)⟩
  · have here := a.actual
    subst z
    exact (next_trace (b₀ := b) (sig := sig) (k := l) step.retire).2.1
  · rw [zero]
    exact Nat.zero_le _

end Kernel.Proofs.Direct.RunService
