import Kernel.Proofs.IngressRunBacking
import Kernel.Proofs.PagingInit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress.Cold
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x d y : PlatformState} {i j k n : Nat} {o r : StepObs}

abbrev Kept (x y : PlatformState) :=
  Frame c6iMetalLayout.nicDma.contains x.cpu.external y.cpu.external

theorem ordinary (h : Ordinary w e sig i x y o) : Kept x y := by
  obtain ⟨_,_,_,rt,_⟩ := h
  unfold Kept
  rw [← (raised_fields (sig i) x).2.2.2.2.1]
  exact rt.frame.mono fun _ hp => Workspace.device rt.pre.world (.inl hp)

theorem interrupt (he : EnvValid c6iMetalLayout e) (ready : Boundary w e x)
    (ctx : Nmi.ContextAt e x) (ip : inText x.cpu.RIP) (go : Resume.Eligible sig i x)
    (trip : Resume.RoundTrip w e sig i x d y o r) : Kept x d ∧ Kept d y := by
  let a := raiseSignal (sig i) x
  have ha : Boundary w e a := ready.raise _
  have xa : Nmi.ContextAt e a := Nmi.Context.raise ctx _
  have ip' : inText a.cpu.RIP := by
    unfold a
    rw [(raised_fields (sig i) x).2.2.2.2.2.1]
    exact ip
  have en : Nmi.Serviced w e a (Nmi.deliveryCpu e sig i x) d := by
    have step := Nmi.entered ha xa go.1
    have eq := (PlatformStepResult.next.inj (trip.enter.symm.trans step.exactStep)).1
    rw [eq]
    exact step
  have pa : Nmi.Paused e x.cpu (input e d) :=
    Nmi.Paused.beforeRaise (sig i) (Nmi.paused ha xa ip' en)
  let z := raiseSignal (sig (i+1)) d
  have py : Nmi.Paused e x.cpu (input e z) := pa.raise _
  have lv : Nmi.Serviced w e z (Nmi.restoreCpu e sig i x d) y := by
    have step := Nmi.left ready.world py he (en.cold.raise _)
    have eq := (PlatformStepResult.next.inj (trip.leave.symm.trans step.exactStep)).1
    rw [eq]
    exact step
  have before : a.cpu.external = x.cpu.external := (raised_fields (sig i) x).2.2.2.2.1
  have after : y.cpu.external = d.cpu.external := by
    rw [lv.cpu]
    exact (raised_fields (sig (i+1)) d).2.2.2.2.1
  unfold Kept
  rw [after]
  refine ⟨?_,Frame.refl _⟩
  rw [en.cpu,← before]
  exact (Nmi.enter_frame e a).mono fun _ hp h =>
    InterruptFrame.off_nic ready.world h (.inl hp)

def InPhase (e : PlatformEnv) (b x : PlatformState) :=
  Nmi.ContextAt e x ∧ Kept b x

theorem rules (hb : Booted pin w e b) :
    Rules w e sig b (Nmi.Tracked w e sig) (InPhase e b) := by
  have old := Nmi.trackedRules (sig := sig) hb
  constructor
  · rintro k x y o ⟨ctx,mem⟩ edge ord
    have result := old.step ctx edge ord
    exact ⟨result.1,result.2,Frame.trans mem (ordinary ord)⟩
  · rintro k x reach ⟨ctx,mem⟩ ip go
    obtain ⟨d,y,o,r,trip,hb',ctx',enter,leave,consume⟩ := old.handle reach ctx ip go
    obtain ⟨en,lv⟩ := interrupt hb.2.1 reach.hb ctx ip go trip
    exact ⟨d,y,o,r,trip,hb',⟨ctx',Frame.trans (Frame.trans mem en) lv⟩,enter,leave,consume⟩

structure At (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) : Prop extends ColdPhase.At w e sig b i x where
  dma : Kept b x

theorem start (hb : Booted pin w e b) : At w e sig b 0 b :=
  ⟨ColdPhase.beginAt hb,Frame.refl _⟩

theorem At.backing (a : At w e sig b i x) (hb : Booted pin w e b)
    (p : Addr) (hp : c6iMetalLayout.nicDma.contains p) : (peek x.cpu.external p).isSome := by
  rw [a.dma p hp]
  exact dma_present hb hp

abbrev Plan (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (n i : Nat) (x : PlatformState) (Z : Resume.Post) :=
  Resume.PlanCost e sig (Nmi.Tracked w e sig) n i x (fun j y => At w e sig b j y ∧ Z j y)

theorem At.follow (a : At w e sig b i x) (hb : Booted pin w e b)
    {v : View} {Q : View → Prop} (hx : Matches v (view x)) (proof : Cert n v Q) :
    Plan w e sig b n i x (fun j y => i+n ≤ j ∧ ∃ z, Q z ∧ Matches z (view y)) := by
  apply (proof.cost a.reached hx ⟨a.context,a.dma⟩ (rules hb)).history.weaken
  rintro j y ⟨seg,lo,reach,⟨ctx,mem⟩,rest⟩
  exact ⟨⟨⟨reach,ctx,a.path.trans seg⟩,mem⟩,lo,rest⟩

theorem At.measure (a : At w e sig b i x) (hb : Booted pin w e b)
    {v : View} {pc : Addr} {op : Form} (hx : Matches v (view x)) (site : Site pc op)
    (ip : v.pc = pc) (guard : op.guard v) :
    Plan w e sig b 1 i x (fun j y => ∃ k, i ≤ k ∧ j = k+1 ∧
      (traceWith e sig b k).cpu.RIP = pc ∧
      ¬ Resume.Pending (raiseSignal (sig k) (traceWith e sig b k)) ∧
      Edge e sig k (traceWith e sig b k) y {} ∧
      ∃ oracle, Matches ((op.eval v ⟨oracle,e.clock.sample k⟩).apply v) (view y)) := by
  apply (site.cost ip guard a.reached hx ⟨a.context,a.dma⟩ (rules hb)).history.weaken
  rintro j y ⟨seg,_,reach,⟨ctx,mem⟩,k,lo,rfl,mt,clear,edge,out⟩
  have finish : At w e sig b (k+1) y := ⟨⟨reach,ctx,a.path.trans seg⟩,mem⟩
  refine ⟨finish,k,lo,rfl,mt.pc.trans ip,clear,edge,?_⟩
  rw [← finish.toAt.timed hb (Nat.le_succ k)]
  exact ⟨_,out⟩

end Kernel.Proofs.Direct.RunIngress.Cold
