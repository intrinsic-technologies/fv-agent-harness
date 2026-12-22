import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.AssemblyDriverFramedPrefix
import Kernel.Proofs.ScheduleRunParkSwitchGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.TrapLanding.Debug
open SlotModel.SysTransition.Driver.Framed (Prefix)
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.Schedule.SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k j n : Nat} {o : StepObs} {v : Fin 16}
  {V : Resume.Post} {T : Check}

theorem debugStubProtected (hb : Booted pin w e b) (actual : traceWith e sig b k = a)
    (edge : Edge e sig k a c o) (s : Preserving w e sig k a c o) :
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a) := by
  rcases s.step with trap | ⟨sp,fl,r⟩
  · exact (RunGuardCold.parkTrapGuard hb actual edge trap).1
  refine ⟨?_,?_,?_⟩
  · intro p val hit
    rw [r.iret.bus.stores] at hit
    cases hit
  · intro d obs step
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (step.symm.trans edge)
    rw [(raised_fields (sig k) a).2.2.2.2.1]
    exact fun p hp => s.step.memory p (.inr ⟨0,hp⟩)
  intro m _ eq
  let x := raiseSignal (sig k) a
  have same := RunSecurity.replacement eq
  have sep : ∀ p, ReadArea p → ¬ (c6iMetalLayout.slotRange 0).contains p := by
    intro p low hit
    have := UserState.slot_high (s := 0) hit
    rcases low with low | ist
    · have bound := low.low
      omega
    · unfold Window at ist
      omega
  obtain ⟨u,next,rel⟩ := r.iret.replay (e.uartStatus x.stepNum) sep eq
  have step : BusStep e (RunSecurity.replaceRam x m) u := next
  have loc : RunSecurity.LocalService w e x (result e x sp (maskedFlags fl)).external.ram := by
    unfold x
    rw [← actual]
    exact DmaRun.locality_at hb sig k _
  obtain ⟨obs,agree⟩ := RunSecurity.complete_local same rel.agree
    (fun _ hp nic => RunSecurity.nic_outside_slot hb.1 nic 0 hp) loc
  refine ⟨?_,_,_,r.iret.bus.ram,step.ram,rel.agree.ram⟩
  change StepResultAgreesOutside _ (Kernel.Proofs.Checked.Platform.step e x) (Kernel.Proofs.Checked.Platform.step e (RunSecurity.replaceRam x m))
  rw [r.iret.bus.retire,step.retire]
  exact ⟨obs,agree⟩

def DebugProtection (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop :=
  ∀ {k a i}, traceWith e sig b k = a → UserRun.SysDebug i a →
    UserRun.DebugEntry w e sig k i a → Service.Precise w a →
    Kernel.Proofs.Checked.Transport.protectedStep e (raiseSignal (sig k) a)

theorem prefixVisitEffects (hb : Booted pin w e b) (db : DebugProtection w e sig b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (s : Prefix w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  obtain ⟨cpu,strong,_,_,guard,_,priv⟩ := Prefix.passive (b := b) hb.1 s
  have fr := s.frame
  refine Prefix.effects hb edge s (.inr (.inr ⟨kernel_gap cpu.priv,fun _ => ?_⟩))
    (VisitInvariant.ordinary hb edge cpu strong.1.2 priv (guard.mono fun _ hp => .inr hp)
      (fr.mono fun _ hp => .inl hp) (fr.mono fun _ hp => .inr (.inl hp)))
  rcases s with pre | dispatch
  · have h : SlotModel.TrapLanding.Debug.Physical w e sig k (traceWith e sig b k)
        (traceWith e sig b (k+1)) (obsWith e sig b k) := pre.1.1.1.1.1
    rcases h with stub | ⟨_,atDb,entry,precise,_⟩
    · exact debugStubProtected hb rfl edge stub
    · exact db rfl atDb entry precise
  exact (kernel_guard hb rfl edge dispatch.1.1.1.request.kernel).1

def RowLeaf (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => ∃ P, Leaf P w e sig k x y o ∧
    (∀ b, traceWith e sig b k = x → traceWith e sig b (k+1) = y →
      SlotModel.SysTransition.RowsAt e sig b k) ∧
    ∀ p, SlotModel.FsRecovery.Close.UsedAt x.cpu.external p →
      Frame (BootRow p) x.cpu.external y.cpu.external

theorem RowLeaf.fixed {P : Addr → Prop} [ProtectsRows P] (h : Leaf P w e sig k a c o) :
    RowLeaf w e sig k a c o := by
  refine ⟨P,h,?_,fun p _ => h.1.1.frame.mono fun q row =>
    ProtectsRows.keep (P := Widen P) q ⟨p,row⟩⟩
  rintro b rfl rfl
  exact SlotModel.SysTransition.RowsAt.ofLogged h.1.1 (ProtectsRows.keep (P := Widen P))

theorem RowLeaf.usedRows (h : RowLeaf w e sig k a c o) (p : Fin 4)
    (used : SlotModel.FsRecovery.Close.UsedAt a.cpu.external p) :
    Frame (BootRow p) a.cpu.external c.cpu.external := by
  obtain ⟨_,_,_,rows⟩ := h
  exact rows p used

theorem RowLeaf.keepsCount
    (h : RowLeaf w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) o) :
    ∀ j n, j+n = k → (traceWith e sig b j).cpu.CPL = 3 → ∀ p,
      ProcessView.Rings.live (traceWith e sig b) j p (n+1) →
      ProcessView.Rings.count (traceWith e sig b) (k+1) p =
        ProcessView.Rings.count (traceWith e sig b) k p := by
  intro j n eq user p live
  have lt : j < k := by
    apply Nat.lt_of_not_ge
    intro bad
    obtain ⟨_,leaf,_⟩ := h
    rw [show j = k by omega,leaf.1.1.kernel.priv.1] at user
    exact absurd user (by decide)
  have used := SlotModel.SysTransition.used_of_live live lt (by omega)
  exact (SlotModel.SysTransition.quiet_of_row (s := traceWith e sig b) (t := k)
    (p := p) (h.usedRows p used)).cnt

theorem RowLeaf.checked (hw : valid w) (h : RowLeaf w e sig k a c o) :
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o := by
  obtain ⟨_,leaf,_⟩ := h
  exact Leaf.checked hw leaf

theorem RowLeaf.visitEffects (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (h : RowLeaf w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    PassiveEffects VisitInvariant w e sig b k := by
  obtain ⟨_,leaf,rows,_⟩ := h
  exact Leaf.effectsRows (rows b rfl rfl) hb edge leaf (Leaf.preserve hb edge leaf)

def OrdinaryCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y o => Prefix w e sig k x y o ∨ RowLeaf w e sig k x y o

theorem ordinaryCallPlan (entry : PhysicalEntry VisitInvariant w e sig b j v)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig T n (j+1) (traceWith e sig b (j+1)) V)
    (proj : ∀ {k a c o}, T k a c o → OrdinaryCall w e sig k a c o) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n (j+1)
      (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  refine passivePlan hb entry.here.covered dev reg entry.balance entry.calibrated
    entry.current.1 path ?_ ?_
  · intro k a c o hit
    rcases proj hit with pre | leaf
    · have p := Prefix.passive (b := b) hb.1 pre
      exact ⟨p.2.1,p.1⟩
    exact RowLeaf.checked hb.1 leaf
  intro k _ _ edge hit
  rcases proj hit with pre | leaf
  · exact prefixVisitEffects hb db edge pre
  exact RowLeaf.visitEffects hb edge leaf

end Kernel.Proofs.Direct.NetRun.DenialVisit
