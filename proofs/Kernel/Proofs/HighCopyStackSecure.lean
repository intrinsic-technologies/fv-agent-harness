import Kernel.Proofs.HighCopyStackShadow
import Kernel.Proofs.HighCopyStackTrace
import Kernel.Proofs.RunServiceSlot
import Kernel.Proofs.HighCertPrivate
import Kernel.Proofs.HighCertSlotSecure

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Direct.HighCert (Policy Backing Protects)
open Direct.HighCopy (RxLog TxLog)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {x : View}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop} {Q : View → Prop} {I : Resume.Post}

structure Secure (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (sig : SignalSchedule) (i : Nat) (b c : PlatformState) (o : StepObs) : Prop where
  trace : Trace D J w e sig i b c o
  live : Live.Tracked w e sig i b c o

namespace Guarded
def Cursor (D : Addr → Prop) (J : Addr → UInt8 → Prop) (w : InitialWorld)
    (e : PlatformEnv) (start : PlatformState) (I : Resume.Post) (Q : View → Prop) :
    Resume.Assertion Nat :=
  fun n i b => SlotModel.HighCert.Ready w e b ∧ KernelState b ∧ Kept start b ∧
    DataKept start b ∧ I i b ∧ ∃ x, Guarded w D J n x Q ∧ Direct.HighCert.Matches D x (view b) ∧
      Frame (Resume.StableByte w) x.ram b.cpu.external

theorem normal (safe : Protects w J) (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I) :
    Resume.Normal e sig (Secure D J w e sig) (Resume.Eligible sig) (Cursor D J w e a I Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n i b ⟨h,state,prior,data,inv,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub ip guard recorded cont =>
    have raised := h.raise (sig i)
    have clear : ¬ Resume.Pending (raiseSignal (sig i) b) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    obtain ⟨c,o,step,post,_,kept,carry⟩ :=
      SlotModel.HighCert.ordinary h state.segments clear site ip hx guard
    obtain ⟨inv',rel,frame⟩ := step.result policy inv fr
    have trace : Trace D J w e sig i b c o := .issue step recorded
    obtain ⟨_,issue,svc⟩ := step.bus
    have fixed := issue.fixed svc
    exact ⟨n,c,o,rfl,trace.trace.edge,⟨trace,step.live safe pub⟩,⟨post,(state.raise _).fixed fixed,
      prior.trans kept,(data.trans (.raise _ _)).trans (.fixed fixed),inv',_,
      cont (reading e sig op i b),rel,frame⟩,carry⟩

theorem pauses (handler : KernelHandler w e sig)
    (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I) :
    Resume.Pauses e sig (Secure D J w e sig) (Resume.Eligible sig) (Cursor D J w e a I Q)
      (fun n => n = 0) := by
  rintro n i b ⟨h,state,prior,data,inv,x,proof,hx,fr⟩ more go
  have ip : inText b.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ hpc _ _ _ =>
      have atSite : b.cpu.RIP = pc := hx.pc.trans hpc
      rw [atSite]
      exact site.bytes.1
  obtain ⟨d,c,o,r,p⟩ := handler h.toReady state.segments ip go
  have en : Trace D J w e sig i b d o := .enter h p
  have lv : Trace D J w e sig (i+1) d c r := .leave h p
  obtain ⟨mid,first⟩ := policy inv en.trace
  obtain ⟨last,second⟩ := policy mid lv.trace
  let trip := highPause p
  have entry : SlotModel.HighCert.Interruption w e sig i b d o := .enter h p.start trip
  have exit : SlotModel.HighCert.Interruption w e sig (i+1) d c r := .leave h p.start trip
  obtain ⟨_,ret₁,pre₁⟩ := entry.retired (D := D)
  obtain ⟨_,ret₂,pre₂⟩ := exit.retired (D := D)
  have held := (pre₁.trans (first ret₁)).trans (pre₂.trans (second ret₂))
  obtain ⟨ready,kept,resumed⟩ := trip.resume h p.start
  have frame := p.trip.restore.frame
  have same : Direct.HighCert.Matches D (view b) (view c) :=
    ⟨resumed.pc,resumed.regs,resumed.flags,Direct.HighCert.Support.frame h.world frame held⟩
  exact ⟨_,c,p.trip.detour ⟨en,p.enter⟩ ⟨lv,p.leave⟩,⟨ready,p.kernel state,prior.trans kept,data.trans p.data,
    last,x,proof,hx.trans same,fr.trans frame⟩,p.consumes⟩

theorem followWith (proof : Guarded w D J n x Q) (handler : KernelHandler w e sig)
    (ready : SlotModel.HighCert.Ready w e b) (state : KernelState b)
    (same : Direct.HighCert.Matches D x (view b))
    (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : Protects w J) (policy : Policy e sig (SlotModel.HighCert.Trace D J w e sig) D I)
    (inv : I i b) :
    Resume.PlanCost e sig (Secure D J w e sig) n i b
      (fun j c => I j c ∧ KernelState c ∧ DataKept b c ∧ SlotModel.HighCert.Result D w e b Q c) := by
  have start : Cursor D J w e b I Q n i b := ⟨ready,state,.refl _,.refl _,inv,x,proof,same,fr⟩
  refine .segment (Inv := Cursor D J w e b I Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normal safe policy)
    (pauses handler policy) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,sc,kept,data,inv',y,fin,rel,frame⟩
  cases fin with
  | done result => exact ⟨inv',sc,data,post,sc.segments,kept,y,result,rel,frame⟩

end Guarded

end Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
