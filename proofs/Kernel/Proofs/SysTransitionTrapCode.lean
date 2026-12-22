import Kernel.Proofs.HighCertTrapPlan
import Kernel.Proofs.NanoTimeAssemblyTicks
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.UserFaultGuardControl

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.NanoTime.Sys (WithControl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {n i : Nat} {b : PlatformState} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {Kc : Check} {I : Resume.Post} {Q : View → Prop} {x : View}

inductive TrapCode (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) : Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → TrapCode D J w e sig Kc 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      HighCert.Origin D J x pc op → HighCert.PublicAt w D x op →
      pc ≠ KernelLinkMap.pinned.execCloexecPc →
      (∀ {k a c o}, HighCert.TrapWitness D J w e sig k a c o x pc op → Kc k a c o) →
      x.pc = pc → op.guard x →
      (∀ sample, HighCert.Journal J (op.eval x sample).write →
        TrapCode D J w e sig Kc n ((op.eval x sample).apply x) Q) →
      TrapCode D J w e sig Kc (n+1) x Q

def CodeCheck (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (Kc : Check) : Check :=
  Registry.PC.protect fun k a c o =>
    WithControl (HighCert.TrapSecure D J w e sig) k a c o ∧ Kc k a c o

def CodeCursor (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (Kc : Check) (start : PlatformState)
    (I : Resume.Post) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => HighCert.Ready w e b ∧ Trap.Segments b ∧ Kept start b ∧ DataKept start b ∧
    Trap.Caches start b ∧ Direct.HighCert.Backing start.cpu.external b.cpu.external ∧ I i b ∧
    ∃ x, TrapCode D J w e sig Kc n x Q ∧ HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem codeNormal {start : PlatformState} (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) :
    Resume.Normal e sig (CodeCheck D J w e sig Kc) (Resume.Eligible sig)
      (CodeCursor D J w e sig Kc start I Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub skip kc ip guard cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ := HighCert.trapOrdinary h clear site ip hx guard
    have live := step.live safe pub
    obtain ⟨inv',rel,frame⟩ := step.result live policy inv fr
    have trace : HighCert.TrapSecure D J w e sig i b c o := .issue step live
    have atSite : b.cpu.RIP = pc := hx.pc.trans ip
    have control : RunControl b := ⟨fun _ => by rw [atSite]; exact site.bytes.1,h.masked⟩
    exact ⟨n,c,o,rfl,trace.edge,⟨⟨⟨trace,control⟩,kc step⟩,fun hit => skip (atSite.symm.trans hit)⟩,
      ⟨post,step.segments seg,prior.trans step.kept,data.trans step.data,
        cache.trans step.caches,fun p hp => trace.present p (back p hp),inv',_,
        cont (reading e sig op i b) step.recorded,rel,frame⟩,carry⟩

theorem codePauses {start : PlatformState} (handler : Trap.Handler w e sig)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o) :
    Resume.Pauses e sig (CodeCheck D J w e sig Kc) (Resume.Eligible sig)
      (CodeCursor D J w e sig Kc start I Q) (fun n => n = 0) := by
  rintro n i b ⟨h,seg,prior,data,cache,back,inv,x,proof,hx,fr⟩ more go
  have ip : inText b.cpu.RIP ∧ Registry.PC.skip b := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ skip _ hpc _ _ =>
      have eq : b.cpu.RIP = pc := hx.pc.trans hpc
      refine ⟨?_,fun hit => skip (eq.symm.trans hit)⟩
      rw [eq]
      exact site.bytes.1
  have before : RunControl b := ⟨fun _ => ip.1,h.masked⟩
  obtain ⟨_,d,c,o,r,p⟩ := handler h.toReady seg ip.1 go
  obtain ⟨post,keep,inv',res⟩ := HighCert.Guarded.trapResume p h policy inv
  exact ⟨_,c,Registry.PC.detour p.trip ip.2
      ⟨⟨.pause (.enter p),before⟩,pause (.enter p)⟩
      ⟨⟨.pause (.leave p),FaultDispatch.Journal.mid p⟩,pause (.leave p)⟩,
    ⟨post,p.segments,prior.trans p.kept,data.trans p.data,cache.trans p.caches,
      fun q hq => keep _ (back q hq),inv',x,proof,hx.trans res,fr.trans p.trip.restore.frame⟩,
    p.consumes⟩

theorem followCode (proof : TrapCode D J w e sig Kc n x Q)
    (handler : Trap.Handler w e sig) (ready : HighCert.Ready w e b) (seg : Trap.Segments b)
    (same : HighCert.Matches D x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Direct.HighCert.Protects w J)
    (policy : HighCert.Policy e sig (HighCert.TrapSecure D J w e sig) D I) (inv : I i b)
    (pause : ∀ {k a c o}, Trap.Interruption w e sig k a c o → Kc k a c o) :
    Resume.PlanCost e sig (CodeCheck D J w e sig Kc) n i b
      (fun j c => I j c ∧ HighCert.TrapResult D w e b Q c) := by
  have start : CodeCursor D J w e sig Kc b I Q n i b :=
    ⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,inv,x,proof,same,fr⟩
  refine .segment (Inv := CodeCursor D J w e sig Kc b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (codeNormal safe policy)
    (codePauses handler policy pause) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,cache,back,inv',y,fin,rel,frame⟩
  cases fin with
  | done result => exact ⟨inv',post,sc,kept,data,cache,back,y,result,rel,frame⟩

theorem CodeCheck.control {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : CodeCheck D J w e sig Kc k a c o) : WithControl (HighCert.TrapSecure D J w e sig) k a c o :=
  h.1.1

theorem CodeCheck.check {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : CodeCheck D J w e sig Kc k a c o) : Kc k a c o :=
  h.1.2

theorem CodeCheck.skip {k : Nat} {a c : PlatformState} {o : StepObs}
    (h : CodeCheck D J w e sig Kc k a c o) : Registry.PC.skip a :=
  h.2

end Kernel.Proofs.Direct.SlotModel.SysTransition
