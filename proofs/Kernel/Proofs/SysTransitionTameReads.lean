import Kernel.Proofs.SysTransitionTameTrap
import Kernel.Proofs.SysTransitionReadsMemory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
open Kernel.Proofs.Direct.RunSecurity (BusAgree replaceRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n k : Nat} {b c : PlatformState} {o : StepObs} {C : Prop} {K D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {Q : View → Prop} {x z : View} {R : Resume.Post}
  {pc : Addr} {op : Form}

theorem trap_readsMemory (wit : HighCert.TrapWitness D J w e sig k b c o x pc op)
    (site : HighCert.Site D pc op)
    (loc : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) b).cpu.CR3 = some v →
      v ≠ 0 → PrivateLocal op (view b)) : ReadsAt e sig k b := by
  intro v act ne t step m same
  have ha := wit.ready.raise (sig k)
  letI : Bindings := bindAt e (raiseSignal (sig k) b)
  have cpu := ha.cpuInput wit.clear
  have rel := wit.same
  rw [← view_raise (sig k) b] at rel
  have loc' : PrivateLocal op (view (raiseSignal (sig k) b)) := by
    rw [view_raise]
    exact loc v act ne
  obtain ⟨g0,_⟩ := site.stable rel wit.guard
  have fr : Frame (fun p => ¬ Kernel.Spec.PageTable.privatePage.contains p)
      (raiseSignal (sig k) b).cpu.external m := fun p hp => same p hp
  obtain ⟨g1,e1⟩ := loc' m fr g0
  let s0 := input e (raiseSignal (sig k) b)
  let alt : Uart.Bus := ⟨m,e.uartStatus (raiseSignal (sig k) b).stepNum,[],[]⟩
  let s := {s0 with external := alt}
  have cpu' := HighCert.Input.alternate cpu alt (fr.mono fun _ hp => low_private hp.low)
  have pc0 : s0.RIP = pc := rel.pc.trans wit.ip
  have code0 : Encoded s0.RIP op.bytes := by
    rw [pc0]
    exact site.bytes
  obtain ⟨allowed,t1,step1,book1,raw1⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s0 cpu ha.vmx code0 g0
  obtain ⟨_,u,step',book',raw'⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s cpu' ha.vmx code0 g1
  have e1' : ∀ smp, op.eval (project s) smp = op.eval (project s0) smp := e1
  rw [e1'] at raw'
  have ht : t = t1 := by
    have h1 := step.symm.trans step1
    injection h1 with h2
    injection h2
  subst ht
  exact ⟨u,step',realizes_agree raw1 raw' (book1.trans book'.symm) allowed same rfl⟩

def TameKcR (C : Prop) (K : Addr → Prop) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => TameKc K e sig k a c o ∧ (C → ReadsAt e sig k a)

theorem TameKcR.pause {a : PlatformState} (p : Trap.Interruption w e sig k a c o)
    (nmi : ∀ p, K p → ¬ NmiFrameBytes awsInterruptProfile p) : TameKcR C K e sig k a c o :=
  ⟨TameKc.pause p nmi,fun _ => trap_pause_reads p⟩

theorem ATrackT.trapCodeR (h : HighCert.ATrackT C K D J n z Q) (sh : Direct.HighCert.Shadow w z x)
    (hw : valid w) (safe : Direct.HighCert.Protects w J) :
    TrapCode D J w e sig (TameKcR C K e sig) n x
      (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) := by
  induction h generalizing x with
  | done p => exact .done ⟨_,p,sh⟩
  | @issue n z _ pc op site ip g st t _ ih =>
    have o : HighCert.Origin D J z pc op := .direct site
    obtain ⟨gx,eq⟩ := o.shadow sh hw g
    have pub := o.publicAt sh g
    refine .step (o.change eq) pub t.1
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log,eq] at mem
          exact st _ p v mem,step.mxKeeps t.2⟩,fun _ => trap_readsDirect step site⟩)
      (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))
  | @memory n z _ pc op site priv ip g logz st t _ ih =>
    have o : HighCert.Origin D J z pc op := .memory site logz
    obtain ⟨gx,eq⟩ := o.shadow sh hw g
    have pub := o.publicAt sh g
    refine .step (o.change eq) pub t.1
      (fun step => ⟨⟨fun p v mem => by
          obtain ⟨_,issued,_⟩ := step.bus
          rw [issued.log,eq] at mem
          exact st _ p v mem,step.mxKeeps t.2⟩,
        fun c => trap_readsMemory step site fun _ _ _ => priv c _⟩)
      (sh.pc.trans ip) gx ?_
    intro sample log
    rw [eq] at log ⊢
    exact ih sample (sh.apply _ ((log.frame hw safe _).mono fun _ hp => .inr (.inl hp)))

end Kernel.Proofs.Direct.SlotModel.SysTransition
